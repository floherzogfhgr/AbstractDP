# BOOK_MAP.md — T1 ID ↔ source numbering ↔ Lean name

> ADP3 = Bertsekas, *Abstract Dynamic Programming*, 3rd ed. (printed page numbers). Lean names are relative to `AbstractDP.`; `hC` abbreviates `Model.Contractive`. Status: `[LEAN]` = proved on `main` (statement not frozen by the PI); *open* = not written. The column "Elsewhere" records Lean formalizations of the same result found in the re-check of 2026-12-27 (`LITERATURE.md` §9; LML = LMLExplore, LE = LeanEconomics/DynamicProgramming, TC = Tau Ceti), in a different formulation and not checked against ours.
>
> Track re-scoped on 2026-12-27 (`AGENTS.md`, amendments); "open" rows are targets nobody has claimed (`docs/ROADMAP.md`).

## Definitions

| Source | Lean | File | Status |
|---|---|---|---|
| ADP3 §1.2.1 p. 5: `X`, `U`, `U(x)`, `H` | `Model` | `Basic/Model.lean` | def |
| p. 5: policies `𝓜` | `Model.Policy` | `Basic/Model.lean` | def |
| p. 5: `T_μ`, `T` | `Model.Tμ`, `Model.T` | `Basic/Model.lean` | def |
| p. 6, p. 58: `T_{μ₀}⋯T_{μ_{N−1}}`, `J_π`, `J* = inf_π J_π` | `Model.Tπ`; `Model.JπE`, `Model.JoptE` (real-valued models; costs in `EReal`); `Model.Jπ`, `Model.Jopt` (complete-lattice value types) | `Basic/Model.lean` | def |
| Assumption 1.2.1 = 2.1.1 (monotonicity) | `Model.Monotone`, `Model.MonotoneOn` | `Basic/Model.lean` | def |
| p. 7, App. B.2: weight `v` | `Weight` | `Contractive/Space.lean` | def |
| p. 8, (B.3): `B(X)`, `‖·‖` | `IsWBdd`, `WBdd`, `WBdd.norm_def` | `Contractive/Space.lean` | def |
| App. B.2: `B(X)` complete | `WBdd.instCompleteSpace` | `Contractive/Space.lean` | `[LEAN]` |
| Assumption 1.2.2 = 2.1.2 (contraction) | `Model.Contractive`; `Model.isWBdd_T_of_isWBdd_Tμ`, `hC.T_mem` ("`T J ∈ B(X)`" is derived) | `Contractive/Assumption.lean` | def; `[LEAN]` |
| `T_μ, T : B(X) → B(X)` | `hC.Tμ`, `hC.T` | `Contractive/Assumption.lean` | def |
| Prop. 2.1.1(a): `J_μ`, `J*` | `hC.Jμ`, `hC.Jstar` | `Contractive/Assumption.lean` | def |

## Layer C

| T1 ID | Source | Lean | Status | Elsewhere |
|---|---|---|---|---|
| C1 | eq. (1.9) p. 8; Prop. 2.1.1(a) | `hC.norm_T_sub_le`, `hC.contractingWith_T`, `hC.contractingWith_Tμ` | `[LEAN]` | LML |
| C2 | Prop. 2.1.1(a) | `hC.Tμ_Jμ`, `hC.eq_Jμ_of_Tμ_eq` | `[LEAN]` | LML |
| C2 | Prop. 2.1.1(b); p. 66; p. 58 | `hC.tendsto_iterate_Tμ`, `hC.norm_iterate_Tμ_sub_Jμ_le`, `hC.tendsto_Tπ_stationary`, `hC.JπE_stationary` | `[LEAN]` | LML (Mathlib's Banach API) |
| C3 | Prop. 2.1.1(a) | `hC.T_Jstar`, `hC.eq_Jstar_of_T_eq` | `[LEAN]` | LML |
| C3 | Prop. 2.1.1(b); p. 66 | `hC.tendsto_iterate_T`, `hC.norm_iterate_T_sub_Jstar_le` | `[LEAN]` | LML |
| C3 | Prop. 2.1.2 (first part; weighted form of (2.1)) | `hC.Jstar_le_Jμ`, `hC.isGLB_Jμ`, `hC.Jstar_apply_eq_iInf_Jμ`, `hC.exists_norm_Jμ_sub_Jstar_le`, `hC.exists_Jμ_le_Jstar_add` | `[LEAN]` | LML (`isLUB_iUnion_fixedPoints`) |
| C3 | p. 58: `J* = inf_π J_π` | `hC.JπE_eq_of_isWBdd`, `hC.Jstar_le_JπE`, `hC.Jstar_eq_JoptE` | `[LEAN]` | not found |
| — | eq. (2.1) as printed is false | `Counterexample.Prop212.not_exists_uniformly_eps_optimal` (+ `bddBelow_H_all`, `Jstar_eq_zero`, `exists_Jμ_lt`) | `[LEAN]` | not found |
| C4 | Prop. 2.1.1(c) and remark p. 56 | `hC.Tμ_Jstar_eq_T_Jstar_iff`, `hC.exists_optimal_iff_attained`, `hC.exists_optimal_of_finite` | `[LEAN]` | LML |
| C5 | Prop. 2.1.1(d),(e) | `hC.norm_Jstar_sub_le`, `hC.norm_Jstar_sub_T_le`, `hC.norm_Jμ_sub_le`, `hC.norm_Jμ_sub_Tμ_le` | `[LEAN]` | LML (one-sided forms), Mathlib |
| C5 | Prop. 2.1.3 (repaired) | `hC.Tμ_le_Tμ_add`, `hC.T_le_T_add`, `Model.Contractive.of_one_sided` | `[LEAN]` | LML takes (2.2) as the definition |
| C5 | Prop. 2.1.4(a)–(c) | `hC.Jstar_le_add_of_T_le`, `hC.le_Jstar_add_of_le_T`, `hC.Jμ_le_add_of_Tμ_le`, `hC.le_Jμ_add_of_le_Tμ`, `hC.Jstar_le_iterate_T_add`, `hC.iterate_T_le_Jstar_add` | `[LEAN]` | LML |
| C6 | Prop. 2.2.1, (2.5)–(2.7); Prop. 2.3.1 | `hC.norm_Jμ_sub_T_le_of_greedy`, `hC.norm_Jμ_sub_Jstar_le_of_greedy`, `hC.norm_Jμ_sub_Jstar_le_of_greedy'`, `hC.norm_Jμ_sub_Jstar_le_of_approx_greedy`, `hC.exists_forall_greedy_optimal` | `[LEAN]` | partial (rlib, Q-form) |
| C6-tight | Example 2.2.1: (2.6) holds with equality | `LookaheadTight.norm_Jμ_stay_sub_Jstar` | `[LEAN]` | not found |
| C7 | Prop. 2.4.1, (2.22) | `hC.IsPolicyIteration`, `hC.exists_isPolicyIteration`, `hC.T_Jμ_le`, `hC.policyIteration_Jμ_succ_le_T`, `hC.policyIteration_antitone`, `hC.policyIteration_Jμ_succ_eq_iff`, `hC.policyIteration_Jμ_le_iterate_T`, `hC.policyIteration_norm_sub_Jstar_le`, `hC.policyIteration_tendsto`, `hC.policyIteration_exists_optimal` | `[LEAN]` | LML, LE |
| C8 | Props. 2.4.3, 2.4.4, (2.23)–(2.25) | `hC.approxPI_step`, `hC.approxPI_norm_le`, `hC.approxPI_eventually_le`, `hC.approxPI_limsup_le` | `[LEAN]` | not found |
| C9 | Prop. 2.5.1; Lemmas 2.5.1–2.5.4 | — | open | LML, LE |
| C10 | Prop. 2.3.2, (2.17)–(2.21) | `hC.approxVI_norm_sub_iterate_le`, `hC.approxVI_norm_sub_Jstar_le`, `hC.approxVI_eventually_le`, `hC.approxVI_limsup_le`, `hC.approxVI_policy_norm_le`, `hC.approxVI_policy_eventually_le`, `hC.approxVI_policy_limsup_le` | `[LEAN]` | partial (different forms) |
| C11 | ADP3 p. 75; NDP Example 6.4 | — | open | not found |
| C12 | ADP3 §2.6.1 | — | open | not searched |

## Instances and later layers

| T1 ID | Source | Lean | Status | Elsewhere |
|---|---|---|---|---|
| IM1 | ADP3 Example 1.2.2, p. 12 | `FiniteMDP`, `FiniteMDP.toModel`, `.monotone`, `.contractive`, `.bddBelow_H_all`, `.bellman`, `.Jμ_eq`, `.exists_optimal_policy`, `.Tμ_eq`, `.Pμ_mem_rowStochastic`, … | `[LEAN]` | LML, TC, TorchLean, rlib (discounted MDPs) |
| A-I, A-D | ADP3 Assumptions I and D, pp. 241–242 | `Model.AssumptionI`, `Model.AssumptionD`; `AssumptionI.tendsto_H`, `Monotone.tendsto_H_iSup_iff` | def; `[LEAN]` | not found |
| (N, basics) | ADP3 pp. 242–244; Props. 4.3.1, 4.3.4, 4.3.7 | `AssumptionI.Jπ_eq_iSup`, `AssumptionI.Jbar_le_Jopt`, `AssumptionI.Jπ_eq_Tμ_Jπ_tail`, `AssumptionI.T_Jopt_le`, `AssumptionI.Jμ_eq_Tμ_Jμ`, `AssumptionI.isLeast_Jμ`, and the `AssumptionD` duals; `Jμ_eq_Tμ_Jμ_of_assumptionI_or_assumptionD` | `[LEAN]` | related special cases only |
| I1 | ADP3 Prop. 4.3.3 | `AssumptionI.T_Jopt_le` (`T J* ≤ J*` only) | partly `[LEAN]`; `J* ≤ T J*` and minimality open | related special cases only |
| I2, I3 | ADP3 Props. 4.3.9, 4.3.14 | — | open | related special cases only |
| D1 | ADP3 Prop. 4.3.6 | `AssumptionD.T_Jopt_le`; `Monotone.le_Jopt_of_le_T` (second assertion) | partly `[LEAN]`; the equality `J* = T J*` is open | related special cases only |
| D2, D3 | ADP3 Props. 4.3.10, 4.3.5 + 4.3.13 | — | open | related special cases only |
| N0 | ADP3 Examples 4.2.1–4.2.4, 4.3.1–4.3.3; Exercises 4.1–4.3 | — | open | not found |
| SC0 | ADP3 Defs. 3.2.1–3.2.3, eqs. (3.9), (3.10), (3.13) | `Model.Jμ`, `Model.IsRegular`, `Model.regularPolicies`, `Model.JstarS`, `Model.wellBehavedRegion`, `Model.IsPISeq`, `Model.HasWeakPIProperty` | def | not found |
| SC1 | ADP3 Prop. 3.2.1(a)–(c); Prop. 3.2.9 | `le_JstarS_of_le_T`, `le_JstarS_of_isFixedPt`, `existsUnique_isFixedPt_mem_wellBehavedRegion`, `tendsto_iterate_T_JstarS`, `isRegularOptimal_iff_Tμ_eq_T`, `isFixedPt_JstarS_iff` | `[LEAN]` | not found |
| SC3 (weak PI) | ADP3 Props. 3.2.3, 3.2.4 | `IsPISeq.antitone_Jμ`, `HasWeakPIProperty.isFixedPt_JstarS`, `IsPISeq.tendsto_Jμ_JstarS`, `IsPISeq.exists_isRegularOptimal` | `[LEAN]` | not found |
| SC2, SC3 (strong PI), SC4 | ADP3 Props. 3.2.2, 3.2.5–3.2.8, 3.3.1, 3.4.1–3.4.2 | — | open | not found |
| IM2 | ADP3 §3.5.1 (Props. 3.5.1–3.5.3) | — | open | not found |
| IM3 | ADP3 §3.5.2 (Props. 3.5.6–3.5.8) | — | open | not found |
| LQ0 | — | `LQ.SchurStable`, `LQ.schurStable_of_lyapunov` ("⇐" only), `LQ.schurStable_iff_tendsto_entry` | `[LEAN]` (one direction) | TC (Stein's theorem) |
| LQ1–LQ3 | see `definitions/LQ.md` | definitions `LQ.Data`, `closedLoop`, `gain`, `riccati`, `policyOp`; `policyOp_eq_riccati_add` (completion of squares), `isLeast_riccati`, `riccati_mono`, `IsRiccatiSolution.schurStable_closedLoop_gain`, `IsRiccatiSolution.eq_of_posSemidef` | `[LEAN]` (algebraic part; no series `K_L`, no Hewer iteration) | LE (`pi_converges`), TC (DARE) |
| LQ4–LQ6, LQ8 | see `definitions/LQ.md` | — | open | not found |
| LQ7 | stability region of one-step lookahead | `LQ.Data.stabilityRegion`, `mem_stabilityRegion_of_riccati_le`, `LQ.not_forall_ge_Kstar_stabilizing`, `LQ.exists_stabilityRegion_not_isUpperSet` | `[LEAN]` (sufficient condition and counterexample; a sharp description is open) | not found |
