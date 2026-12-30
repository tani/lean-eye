import Tests
import Bench

/-! Reproducible transitive axiom audit of the actual declarations. -/
open Lean

private def suite : List Name := [
  ``EyeBench.CONJ_ASSOC, ``EyeBench.IMP_CONJ,
  ``EyeBench.SWAP_EXISTS_THM, ``EyeBench.SWAP_FORALL_THM,
  ``EyeBench.FORALL_AND_THM, ``EyeBench.EXISTS_OR_THM,
  ``EyeBench.LEFT_EXISTS_AND_THM, ``EyeBench.EXISTS_REFL,
  ``EyeBench.UNWIND_THM1, ``EyeBench.MONO_EXISTS,
  ``EyeBench.SELECT_UNIQUE, ``EyeBench.COND_SWAP,
  ``EyeBench.ADD_SUC, ``EyeBench.ADD_EQ_0,
  ``EyeBench.EQ_ADD_LCANCEL, ``EyeBench.EQ_ADD_RCANCEL,
  ``EyeBench.MULT_0, ``EyeBench.MULT_SUC,
  ``EyeBench.MULT_SYM, ``EyeBench.LEFT_ADD_DISTRIB,
  ``EyeBench.MULT_ASSOC, ``EyeBench.EXP_ADD,
  ``EyeBench.SUB_REFL, ``EyeBench.EVEN_ADD,
  ``EyeBench.MAP_APPEND, ``EyeBench.LENGTH_MAP,
  ``EyeBench.ITLIST_APPEND, ``EyeBench.MAP_REVERSE,
  ``EyeBench.REVERSE_EQ_EMPTY, ``EyeBench.APPEND_LCANCEL,
  ``EyeBench.APPEND_RCANCEL, ``EyeBench.LENGTH_REPLICATE,
  ``EyeBench.ALL_MAP, ``EyeBench.MEM_MAP,
  ``EyeBench.FILTER_APPEND, ``EyeBench.MEM_FILTER,
  ``EyeBench.SUBSET_REFL, ``EyeBench.SUBSET_TRANS,
  ``EyeBench.SUBSET_ANTISYM, ``EyeBench.EMPTY_SUBSET,
  ``EyeBench.UNION_COMM, ``EyeBench.UNION_ASSOC,
  ``EyeBench.UNION_OVER_INTER, ``EyeBench.INTER_SUBSET,
  ``EyeBench.DIFF_EQ_EMPTY, ``EyeBench.SUBSET_UNION,
  ``EyeBench.INSERT_COMM, ``EyeBench.DISJOINT_SYM]

private def checks : List Name := [
  ``Eye.Resolution.Queue.pop?_spec, ``Eye.Resolution.Queue.toList_pushMany,
  ``Eye.Resolution.fairRun_resume, ``Eye.Resolution.fairRun_visit,
  ``Eye.Resolution.fairRun_complete, ``Eye.Resolution.fairRun_complete_root,
  ``Eye.Resolution.fairRun_complete_burst,
  ``Eye.Configured.uniform_threshold, ``Eye.Configured.interleaved_iff,
  ``Eye.eye_iff_config, ``Eye.bare_iff, ``Eye.Configured.iff_of_coverage,
  ``Eye.EnumerationConfig.coverage, ``Eye.EnumerationConfig.default_decode,
  ``Eye.witness_bound_config, ``Eye.decodeExpr_encodeExpr, ``Eye.stream_coverage,
  ``Eye.scan_fair, ``Eye.witness_bound,
  ``Eye.sound, ``Eye.complete, ``Eye.single_iff,
  ``Eye.unbounded_iff, ``Eye.block_total, ``Eye.resume,
  ``Eye.returns_sound, ``Eye.returns_complete, ``Eye.eye_iff,
  ``Eye.PropSearch.decideValid_iff, ``EyeTests.peirce,
  ``EyeTests.byClaims, ``EyeTests.byDiscovery,
  ``EyeTests.quantified, ``EyeTests.involution]

set_option maxHeartbeats 1600000 in
run_meta do
  unless suite.eraseDups.length == 48 do throwError "expected 48 different benchmark statements"
  let env ← getEnv
  let mut used := #[]
  for name in checks ++ suite do
    let some (.thmInfo _) := env.toKernelEnv.find? name
      | throwError "theorem not found in the kernel environment: {name}"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} used by {name}"
      unless used.contains ax do used := used.push ax
  logInfo m!"Checked {suite.length} benchmark theorems and {checks.length} more declarations. Axioms: {used}"

#print axioms Eye.eye_iff
#print axioms Eye.PropSearch.decideValid_iff
#print axioms EyeTests.byClaims
#print axioms EyeTests.byDiscovery
