import AbstractDP
/-!
Axiom audit for Track T1 (AGENTS.md §2.3). Run by `scripts/hygiene.sh`; output goes to
`AXIOMS.txt` and is parsed by `scripts/hygiene.py`.

1. `audit_axioms_of_package AbstractDP` walks **every** constant defined in a module
   `AbstractDP.*` and prints one line `AUDIT-AXIOM <axiom> <- <constant>` for each axiom outside
   `propext`, `Classical.choice`, `Quot.sound` (this includes `sorryAx` and the axioms introduced
   by `native_decide`). It does not depend on how a `sorry` or an axiom is spelled in the source.
   (Prototype by the P0 Reviewer, `REVIEWS/P0_review.md`, Appendix A.3.)
2. `#print axioms` for the headline declarations, as required for `AXIOMS.txt`.
-/
open Lean Elab Command

elab "audit_axioms_of_package " pkg:ident : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut cnt : Nat := 0
  for (c, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless pkg.getId.isPrefixOf modName do continue
    cnt := cnt + 1
    let axs ← liftCoreM <| Lean.collectAxioms c
    for a in axs do
      unless allowed.contains a do bad := bad.push (c, a)
  let mut msg : MessageData :=
    m!"AUDIT: audited {cnt} constants from modules {pkg.getId}.*; {bad.size} non-allowed axiom use(s)"
  for (c, a) in bad do
    msg := msg ++ m!"\nAUDIT-AXIOM {a} <- {c}"
  logInfo msg

audit_axioms_of_package AbstractDP

open AbstractDP
#print axioms AbstractDP.WBdd.instCompleteSpace
#print axioms AbstractDP.Model.isWBdd_T_of_isWBdd_Tμ
#print axioms AbstractDP.Model.Contractive.norm_T_sub_le
#print axioms AbstractDP.Model.Contractive.contractingWith_T
#print axioms AbstractDP.Model.Contractive.T_Jstar
#print axioms AbstractDP.Model.Contractive.eq_Jstar_of_T_eq
#print axioms AbstractDP.Model.Contractive.Tμ_Jμ
#print axioms AbstractDP.Model.Contractive.eq_Jμ_of_Tμ_eq
#print axioms AbstractDP.Model.Contractive.tendsto_iterate_Tμ
#print axioms AbstractDP.Model.Contractive.JπE_stationary
#print axioms AbstractDP.Model.Contractive.tendsto_iterate_T
#print axioms AbstractDP.Model.Contractive.norm_iterate_T_sub_Jstar_le
#print axioms AbstractDP.Model.Contractive.Jstar_le_Jμ
#print axioms AbstractDP.Model.Contractive.exists_norm_Jμ_sub_Jstar_le
#print axioms AbstractDP.Model.Contractive.isGLB_Jμ
#print axioms AbstractDP.Model.Contractive.Jstar_eq_JoptE
#print axioms AbstractDP.Model.Contractive.Tμ_Jstar_eq_T_Jstar_iff
#print axioms AbstractDP.Model.Contractive.exists_optimal_iff_attained
#print axioms AbstractDP.Model.Contractive.exists_optimal_of_finite
#print axioms AbstractDP.Model.Contractive.norm_Jstar_sub_le
#print axioms AbstractDP.Model.Contractive.norm_Jμ_sub_le
#print axioms AbstractDP.Model.Contractive.Tμ_le_Tμ_add
#print axioms AbstractDP.Model.Contractive.of_one_sided
#print axioms AbstractDP.Model.Contractive.Jstar_le_add_of_T_le
#print axioms AbstractDP.Model.Contractive.Jstar_le_iterate_T_add
#print axioms AbstractDP.Model.Contractive.norm_Jμ_sub_T_le_of_greedy
#print axioms AbstractDP.Model.Contractive.norm_Jμ_sub_Jstar_le_of_greedy
#print axioms AbstractDP.Model.Contractive.norm_Jμ_sub_Jstar_le_of_greedy'
#print axioms AbstractDP.Model.Contractive.norm_Jμ_sub_Jstar_le_of_greedy''
#print axioms AbstractDP.Model.Contractive.exists_forall_greedy_optimal
#print axioms AbstractDP.Model.Contractive.policyIteration_antitone
#print axioms AbstractDP.Model.Contractive.policyIteration_Jμ_succ_eq_iff
#print axioms AbstractDP.Model.Contractive.policyIteration_norm_sub_Jstar_le
#print axioms AbstractDP.Model.Contractive.policyIteration_tendsto
#print axioms AbstractDP.Model.Contractive.policyIteration_exists_optimal
#print axioms AbstractDP.Model.Contractive.approxVI_norm_sub_iterate_le
#print axioms AbstractDP.Model.Contractive.approxVI_limsup_le
#print axioms AbstractDP.Model.Contractive.approxVI_policy_limsup_le
#print axioms AbstractDP.Model.Contractive.approxPI_step
#print axioms AbstractDP.Model.Contractive.approxPI_norm_le
#print axioms AbstractDP.Model.Contractive.approxPI_limsup_le
#print axioms AbstractDP.FiniteMDP.monotone
#print axioms AbstractDP.FiniteMDP.contractive
#print axioms AbstractDP.FiniteMDP.bddBelow_H_all
#print axioms AbstractDP.FiniteMDP.bellman
#print axioms AbstractDP.FiniteMDP.exists_optimal_policy
#print axioms AbstractDP.FiniteMDP.policyIteration_exists_optimal
#print axioms AbstractDP.LookaheadTight.norm_Jμ_stay_sub_Jstar
#print axioms AbstractDP.LQ.Data.policyOp_eq_riccati_add
#print axioms AbstractDP.LQ.Data.isLeast_riccati
#print axioms AbstractDP.LQ.Data.riccati_mono
#print axioms AbstractDP.LQ.schurStable_of_lyapunov
#print axioms AbstractDP.LQ.Data.schurStable_closedLoop_gain_of_riccati_le
#print axioms AbstractDP.LQ.Data.IsRiccatiSolution.eq_of_posSemidef
#print axioms AbstractDP.LQ.not_forall_ge_Kstar_stabilizing
#print axioms AbstractDP.LQ.exists_stabilityRegion_not_isUpperSet
#print axioms AbstractDP.LQ.riccati_le_not_sufficient_without_posSemidef
#print axioms AbstractDP.Model.Monotone.iterate_T_le_Tπ
#print axioms AbstractDP.Model.Monotone.le_Jopt_of_le_T
#print axioms AbstractDP.Model.le_JstarS_of_le_T
#print axioms AbstractDP.Model.le_JstarS_of_isFixedPt
#print axioms AbstractDP.Model.existsUnique_isFixedPt_mem_wellBehavedRegion
#print axioms AbstractDP.Model.tendsto_iterate_T_JstarS
#print axioms AbstractDP.Model.isRegularOptimal_iff_Tμ_eq_T
#print axioms AbstractDP.Model.isFixedPt_JstarS_iff
#print axioms AbstractDP.Model.IsPISeq.antitone_Jμ
#print axioms AbstractDP.Model.HasWeakPIProperty.isFixedPt_JstarS
#print axioms AbstractDP.Model.IsPISeq.tendsto_Jμ_JstarS
#print axioms AbstractDP.Model.IsPISeq.exists_isRegularOptimal
#print axioms AbstractDP.Model.AssumptionI.Jπ_eq_iSup
#print axioms AbstractDP.Model.AssumptionI.T_Jopt_le
#print axioms AbstractDP.Model.AssumptionI.Jμ_eq_Tμ_Jμ
#print axioms AbstractDP.Model.AssumptionI.isLeast_Jμ
#print axioms AbstractDP.Model.AssumptionD.T_Jopt_le
#print axioms AbstractDP.Model.AssumptionD.Jμ_eq_Tμ_Jμ
#print axioms AbstractDP.Model.AssumptionD.isGreatest_Jμ
#print axioms AbstractDP.Model.Jμ_eq_Tμ_Jμ_of_assumptionI_or_assumptionD
#print axioms AbstractDP.Model.Jμ_eq_Tμ_Jμ_of_le_of_tendsto
#print axioms AbstractDP.Model.T_Jopt_le_of_le_of_tendsto
#print axioms AbstractDP.Counterexample.Prop212.monotone
#print axioms AbstractDP.Counterexample.Prop212.contractive
#print axioms AbstractDP.Counterexample.Prop212.bddBelow_H_all
#print axioms AbstractDP.Counterexample.Prop212.Jstar_eq_zero
#print axioms AbstractDP.Counterexample.Prop212.exists_Jμ_lt
#print axioms AbstractDP.Counterexample.Prop212.not_exists_uniformly_eps_optimal
