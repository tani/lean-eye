"""Compatibility entry point for the Mathlib experiment."""
from pathlib import Path
import runpy

if __name__ == "__main__":
    runpy.run_path(str(Path(__file__).resolve().parent / "Experiments/Mathlib/pilot.py"),
                   run_name="__main__")
