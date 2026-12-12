import PathTSP.Gap
import PathTSP.Iteration
import PathTSP.ReconBits
import PathTSP.Final
import Lean.Util.CollectAxioms

#print axioms PathTSP.two_cut
#print axioms PathTSP.FloorRule.round
#print axioms PathTSP.Setup.cost_bound
#print axioms PathTSP.HK.three_halves
#print axioms PathTSP.gap_family
#print axioms PathTSP.path_tsp_gap
#print axioms PathTSP.gap_sSup
#print axioms PathTSP.DP.repair_best
#print axioms PathTSP.DP.complexity
#print axioms PathTSP.Opt.parity_formulation
#print axioms PathTSP.Opt.oddCuts_ok
#print axioms PathTSP.Opt.tests_iff
#print axioms PathTSP.Opt.tree_formulation
#print axioms PathTSP.Opt.tree_min
#print axioms PathTSP.Opt.decoded
#print axioms PathTSP.Opt.closure_formulation
#print axioms PathTSP.Opt.cutOracle
#print axioms PathTSP.Opt.list_narrow
#print axioms PathTSP.Opt.compute
#print axioms PathTSP.Ell.Shape.Step.contains
#print axioms PathTSP.Ell.engine
#print axioms PathTSP.LP.Corner.grid
#print axioms PathTSP.LP.exact_feasible
#print axioms PathTSP.LP.feasibility
#print axioms PathTSP.LP.optimize_ok
#print axioms PathTSP.LP.solve_eq
#print axioms PathTSP.LP.systems_small
#print axioms PathTSP.LP.Reached.clip
#print axioms PathTSP.LP.recon_bound
#print axioms PathTSP.LP.implement
#print axioms PathTSP.LP.output_size
#print axioms PathTSP.LP.tree_best
#print axioms PathTSP.LP.joinAlgorithm
#print axioms PathTSP.LP.hk_eq
#print axioms PathTSP.LP.hkProbe
#print axioms PathTSP.Alg.components
#print axioms PathTSP.Alg.kruskal_spec
#print axioms PathTSP.Alg.visit_spec
#print axioms PathTSP.Alg.prepared
#print axioms PathTSP.Alg.combined
#print axioms PathTSP.Alg.fromVector_spec
#print axioms PathTSP.Alg.path_hk
#print axioms PathTSP.Alg.chosen_opt
#print axioms PathTSP.Alg.algorithm_spec
#print axioms PathTSP.Alg.approximation
#print axioms PathTSP.LP.Poly.bound
#print axioms PathTSP.LP.record_ok
#print axioms PathTSP.LP.frame
#print axioms PathTSP.LP.Run.bill
#print axioms PathTSP.LP.certified
#print axioms PathTSP.LP.hk_time
#print axioms PathTSP.LP.tree_time
#print axioms PathTSP.LP.join_time
#print axioms PathTSP.Alg.rounds_sized
#print axioms PathTSP.Alg.width_eq
#print axioms PathTSP.Alg.invoice_le
#print axioms PathTSP.Alg.tableBill_le
#print axioms PathTSP.Alg.rounding
#print axioms PathTSP.Alg.poly_dominating
#print axioms PathTSP.Alg.total
#print axioms PathTSP.Alg.polynomial_algorithm
#print axioms PathTSP.Scan.lex_unique
#print axioms PathTSP.Scan.ends_ok
#print axioms PathTSP.LP.Size.frac
#print axioms PathTSP.Alg.pair_univ
#print axioms PathTSP.Alg.enum_visits
#print axioms PathTSP.Alg.encoded
#print axioms PathTSP.LP.loop_eq
#print axioms PathTSP.LP.numeric_eq
#print axioms PathTSP.LP.order_eval
#print axioms PathTSP.LP.join_gen
#print axioms PathTSP.LP.tree_gen
#print axioms PathTSP.LP.hk_gen
#print axioms PathTSP.Alg.hk_eval
#print axioms PathTSP.Alg.join_eval
#print axioms PathTSP.Alg.tree_eval
#print axioms PathTSP.Alg.table_eval
#print axioms PathTSP.Alg.payment_eq
#print axioms PathTSP.Alg.round_eval
#print axioms PathTSP.Alg.program_eq
#print axioms PathTSP.Alg.program_result
#print axioms PathTSP.Alg.verified_program
#print axioms PathTSP.Cycles.Circuit.cycle
#print axioms PathTSP.Cycles.split_even
#print axioms PathTSP.Cycles.simple_cover
#print axioms PathTSP.rational_family
#print axioms PathTSP.rational_gap
#print axioms PathTSP.sharp
#print axioms PathTSP.Tables.single_pass
#print axioms PathTSP.Tables.gauss_table
#print axioms PathTSP.Tables.updates_table
#print axioms PathTSP.all_optima
#print axioms PathTSP.all_gap
#print axioms PathTSP.Exact.array_eq
#print axioms PathTSP.Exact.array_fit
#print axioms PathTSP.Exact.update_eq
#print axioms PathTSP.Exact.run_eq
#print axioms PathTSP.Exact.test_eq
#print axioms PathTSP.Exact.reconstruct_eq
#print axioms PathTSP.Exact.solveQ_eq
#print axioms PathTSP.Exact.minimum_eq
#print axioms PathTSP.Exact.list_eq
#print axioms PathTSP.Exact.generate_join
#print axioms PathTSP.Exact.generate_hk
#print axioms PathTSP.Exact.generate_tree
#print axioms PathTSP.Exact.first_eq
#print axioms PathTSP.Exact.parity_eq
#print axioms PathTSP.Exact.tree_eq
#print axioms PathTSP.Exact.table_eq
#print axioms PathTSP.Exact.repair_eq
#print axioms PathTSP.Exact.rounds_eq
#print axioms PathTSP.Exact.weightQ_eq
#print axioms PathTSP.Exact.payment_cast
#print axioms PathTSP.Exact.combine_cast
#print axioms PathTSP.Exact.rounding_eq
#print axioms PathTSP.Exact.refinement
#print axioms PathTSP.Exact.result
#print axioms PathTSP.Exact.log_eq
#print axioms PathTSP.Exact.log_charge
#print axioms PathTSP.Exact.log_count
#print axioms PathTSP.Exact.actual_state
#print axioms PathTSP.Exact.selector
#print axioms PathTSP.Exact.rows_compare
#print axioms PathTSP.Exact.sets_compare
#print axioms PathTSP.Exact.writes_eq
#print axioms PathTSP.Exact.pivot_eq
#print axioms PathTSP.Exact.optimal_factor
#print axioms PathTSP.Exact.zero_case
#print axioms PathTSP.Exact.uniform
#print axioms PathTSP.verified

/- Check every safe declaration in all imported project modules. -/
open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut modules := 0
  for nm in env.header.moduleNames, m in env.header.moduleData do
    if (`PathTSP).isPrefixOf nm then
      for a in m.constNames do
        let some v := env.checked.get.find? a | throwError "Missing declaration {a}"
        unless v.isUnsafe || v.isPartial do names := names.push a
      modules := modules+1
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  for a in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unapproved axiom {a}"
  logInfo m!"KERNEL-AUDIT modules={modules} declarations={names.size} axioms={state.axioms}"

/- Inspect project definitions used by the rational program. This diagnostic
   complements the proof and does not count as a complexity theorem. -/
open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let mut todo := #[`PathTSP.Exact.program]
  let mut seen : NameSet := {}
  let mut values : Array String := #[]
  for _ in [:3000] do
    if todo.isEmpty then break
    let q := todo
    todo := #[]
    for nm in q do
      if seen.contains nm then continue
      seen := seen.insert nm
      let some (.defnInfo c) := env.checked.get.find? nm | continue
      values := values.push nm.toString
      for a in c.value.getUsedConstants do
        if #[`Real, `Classical.choose, `Classical.choice].contains a then
          throwError "Unexpected data dependency {a} in {nm}"
        if (`PathTSP).isPrefixOf a || a.toString.startsWith "_private.PathTSP." then
          todo := todo.push a
  unless todo.isEmpty do throwError "Definition traversal did not terminate"
  for bad in ["PathTSP.LP.ideal", "PathTSP.LP.hkRows", "PathTSP.LP.joinRows",
      "PathTSP.LP.treeRows", "PathTSP.LP.forestRows", "PathTSP.LP.Probe.localRows",
      "PathTSP.Opt.closure", "PathTSP.Alg.algorithm", "PathTSP.Alg.vector",
      "PathTSP.Graph.Linked", "PathTSP.SameBlock", "PathTSP.buildGrid",
      "PathTSP.Ell.solve", "PathTSP.boundedLists", "PathTSP.EvenFamily",
      "PathTSP.LP.stored", "PathTSP.Alg.program", "PathTSP.LP.numeric"] do
    if values.contains bad then throwError "Specification used as a program definition: {bad}"
  logInfo m!"VALUE-DEPS definitions={values.size}"
  for nm in values.qsort (fun a b => a < b) do
    logInfo m!"VALUE {nm}"
