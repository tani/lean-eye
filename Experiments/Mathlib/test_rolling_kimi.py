"""Offline rolling scheduler tests against the existing loopback fixture."""
import io
import os
import threading
import time
from concurrent.futures import TimeoutError
from unittest.mock import patch

import kimi
import test_kimi

setUpModule = test_kimi.setUpModule
tearDownModule = test_kimi.tearDownModule


class GatedHandler(test_kimi.Handler):
    def respond(self, kind, *args):
        if kind == "gate":
            entered, release, action = args
            entered.set()
            if not release.wait(10):
                return
            return super().respond(*action)
        return super().respond(kind, *args)


class RollingTest(test_kimi.Fixture):
    def setUp(self):
        super().setUp()
        self.upstream.RequestHandlerClass = GatedHandler

    def gate(self, prompt, action=None):
        entered, release = threading.Event(), threading.Event()
        self.addCleanup(release.set)
        self.upstream.script[prompt] = [("gate", entered, release,
                                         action or test_kimi.answer('{"ok":true}'))]
        return entered, release

    def test_refills_while_another_send_is_slow(self):
        timings = kimi.Timings(connect=5, idle=15, process=20, backoff_base=0.02,
                               backoff_cap=0.1, jitter=0, cooldown=0.4)
        client = self.client(timings=timings)
        client.wave(["warm"])
        entered, release = self.gate("slow")
        with client.rolling() as pool:
            slow = pool.submit("slow")
            self.assertTrue(entered.wait(5))
            first = pool.submit("fast")
            self.assertEqual(first.result(timeout=8)["answer"], {"ok": True})
            next_job = pool.submit("refill")
            self.assertEqual(next_job.result(timeout=8)["answer"], {"ok": True})
            self.assertFalse(slow.done())
            self.assertEqual(pool.active, 1)
            release.set()
            self.assertEqual(slow.result(timeout=8)["answer"], {"ok": True})

    def test_ramp_and_peak_cap(self):
        self.upstream.delay = 0.05
        client = self.client()
        with client.rolling() as pool:
            futures = [pool.submit(str(i)) for i in range(50)]
            results = [future.result(timeout=20) for future in futures]
        self.assertTrue(all(r["answer"] == {"ok": True} for r in results))
        self.assertEqual(len({r["stats"]["request_id"] for r in results}), 50)
        self.assertEqual(client.width, 10)
        self.assertLessEqual(self.upstream.peak, 10)
        self.assertEqual(client.history, [])

    def test_opt_in_ramps_to_twenty(self):
        self.upstream.delay = 0.05
        with patch.dict(os.environ, {"EYE_KIMI_MAX_WIDTH": "20"}):
            client = self.client()
        with client.rolling() as pool:
            futures = [pool.submit(str(i)) for i in range(100)]
            self.assertTrue(all(f.result(timeout=30)["answer"] == {"ok": True}
                                for f in futures))
        self.assertEqual(client.width, 20)
        self.assertLessEqual(self.upstream.peak, 20)

    def test_widths_cap_is_respected_without_opt_in(self):
        with patch.dict(os.environ, {}, clear=True), patch.object(kimi, "WIDTHS", (1, 2)):
            client = self.client()
            with client.rolling() as pool:
                futures = [pool.submit(str(i)) for i in range(8)]
                for future in futures:
                    future.result(timeout=10)
            self.assertEqual(client.width, 2)
            self.assertLessEqual(pool.peak, 2)

    def test_backoff_delays_all_sends_and_retries(self):
        client = self.client()
        client.wave(["warm1", "warm2", "warm3"])
        self.upstream.script["limited"] = [test_kimi.status(429, Retry_After="1")]
        diagnostics = io.StringIO()
        with patch("sys.stderr", diagnostics), client.rolling() as pool:
            start = time.monotonic()
            limited = pool.submit("limited")
            result = limited.result(timeout=10)
            self.assertGreaterEqual(time.monotonic() - start, 1)
            self.assertEqual(result["stats"]["transport_errors"], ["http_429"])
            self.assertEqual(result["stats"]["sends"], 2)
            self.assertEqual(client.width, 2)
        self.assertRegex(diagnostics.getvalue(),
                         r"kimi rolling backoff time=\S+ error=http_429 retry_after=1 width=4->2")
        self.assertNotIn("limited", diagnostics.getvalue())

    def test_retry_after_applies_to_other_pending_jobs(self):
        client = self.client()
        self.upstream.script["limited"] = [test_kimi.status(429, Retry_After="1")]
        backed_off = threading.Event()
        original = client._back_off

        def observe(width, retry_after):
            original(width, retry_after)
            backed_off.set()

        with patch.object(client, "_back_off", side_effect=observe):
            with client.rolling() as pool:
                limited = pool.submit("limited")
                self.assertTrue(backed_off.wait(8))
                other = pool.submit("other")
                with self.assertRaises(TimeoutError):
                    other.result(timeout=0.2)
                self.assertNotIn("other", self.upstream.prompts())
                self.assertEqual(limited.result(timeout=8)["answer"], {"ok": True})
                self.assertEqual(other.result(timeout=8)["answer"], {"ok": True})

    def test_cancelled_queued_job_is_not_sent(self):
        client = self.client()
        entered, release = self.gate("slow")
        with client.rolling() as pool:
            slow = pool.submit("slow")
            self.assertTrue(entered.wait(5))
            queued = pool.submit("cancelled")
            self.assertTrue(queued.cancel())
            release.set()
            self.assertEqual(slow.result(timeout=8)["answer"], {"ok": True})
        self.assertNotIn("cancelled", self.upstream.prompts())
        with self.assertRaises(kimi.Paused):
            pool.submit("closed").result(timeout=1)

    def test_fatal_keeps_inflight_success_and_rejects_queued(self):
        timings = kimi.Timings(connect=5, idle=15, process=20, backoff_base=0.02,
                               backoff_cap=0.1, jitter=0, cooldown=0.4)
        client = self.client(timings=timings)
        client.wave(["warm"])
        entered, release = self.gate("slow")
        fatal_entered, fatal_release = self.gate("fatal", test_kimi.status(401))
        with client.rolling() as pool:
            slow = pool.submit("slow")
            self.assertTrue(entered.wait(5))
            fatal = pool.submit("fatal")
            self.assertTrue(fatal_entered.wait(5))
            queued = pool.submit("queued")
            fatal_release.set()
            with self.assertRaises(kimi.Paused) as raised:
                fatal.result(timeout=8)
            self.assertEqual(raised.exception.reason, "http_401")
            with self.assertRaises(kimi.Paused):
                queued.result(timeout=8)
            with self.assertRaises(kimi.Paused):
                pool.submit("later").result(timeout=1)
            release.set()
            self.assertEqual(slow.result(timeout=8)["answer"], {"ok": True})
        self.assertNotIn("queued", self.upstream.prompts())
        self.assertNotIn("later", self.upstream.prompts())
        with self.assertRaises(kimi.Paused):
            client.wave(["after"])

    def test_retry_exhaustion_pauses(self):
        self.upstream.script["bad"] = [test_kimi.status(502)] * 10
        client = self.client()
        with client.rolling() as pool:
            good = pool.submit("good")
            self.assertEqual(good.result(timeout=8)["answer"], {"ok": True})
            started = time.monotonic()
            bad = pool.submit("bad")
            with self.assertRaises(kimi.Paused) as raised:
                bad.result(timeout=10)
            self.assertGreaterEqual(time.monotonic() - started, test_kimi.TIMINGS.cooldown)
            self.assertEqual(raised.exception.reason, "transport retries exhausted: http_502")
            with self.assertRaises(kimi.Paused):
                pool.submit("later").result(timeout=1)
        self.assertEqual(self.upstream.prompts().count("bad"), 1 + kimi.MAX_RETRIES)
        self.assertNotIn("later", self.upstream.prompts())

    def test_interrupt_aborts_children_and_pending_jobs(self):
        client = self.client()
        entered, release = self.gate("slow")
        with self.assertRaises(KeyboardInterrupt):
            with client.rolling() as pool:
                running = pool.submit("slow")
                self.assertTrue(entered.wait(5))
                queued = pool.submit("queued")
                raise KeyboardInterrupt
        release.set()
        for future in (running, queued):
            with self.assertRaises(kimi.Paused):
                future.result(timeout=5)
        self.assertNotIn("queued", self.upstream.prompts())
        with self.assertRaises(kimi.Paused):
            client.wave(["after"])
