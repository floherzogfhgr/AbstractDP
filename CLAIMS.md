# CLAIMS.md — Track T1 (`AbstractDP`)

> Every mathematical claim made by this track, with exactly one truth label (program §6) and a pointer to the evidence. Updated 2026-12-27 (session 1, third part: after the re-scope and the build-out of the machinery).
>
> Labels: `[LEAN]` · `[PAPER]` · `[PROOF-DRAFT]` · `[REVIEWED]` · `[NUMERICAL]` · `[CONJECTURE]`. **No label is `[REVIEWED]`**: that needs Reviewer *and* PI review, and the PI has not reviewed anything yet. "Reviewer: confirmed" below means the P0 Reviewer re-derived the claim independently (`REVIEWS/P0_review.md`).
>
> **Evidence for `[LEAN]` entries:** the git tag `v0.1.0` of this repository (a file cannot contain the hash of its own commit; the tag is the fixed reference). `[LEAN]` means: sorry-free; axioms of every constant audited; `scripts/hygiene.sh` green locally and in the CI run on GitHub for that commit (`STATUS.md` §4).

## Machine-checked (`[LEAN]`)

| # | Claim | Evidence |
|---|---|---|
| L-1 | `B(X)` with the weighted sup-norm is a complete normed space (ADP3 App. B.2) | `AbstractDP.WBdd.instCompleteSpace` |
| L-2 | Under the contraction assumption, `‖T J − T J′‖ ≤ α‖J − J′‖` on `B(X)`; `T` and `T_μ` are contractions (ADP3 eq. (1.9), Prop. 2.1.1(a); target C1) | `Model.Contractive.norm_T_sub_le`, `contractingWith_T`, `contractingWith_Tμ` |
| L-3 | `T_μ J_μ = J_μ`, `T J* = J*`, and both fixed points are unique in `B(X)` (parts of C2, C3) | `Tμ_Jμ`, `T_Jstar`, `eq_Jμ_of_Tμ_eq`, `eq_Jstar_of_T_eq` |
| L-4 | There is a model that satisfies ADP3 Assumptions 2.1.1 and 2.1.2 (weight `2^x`, modulus `3/4`) and the standing assumption that `T J` is real-valued for every real-valued `J`, with `J* = 0`, in which for every `ε > 0` no policy satisfies `J_μ(x) ≤ J*(x) + ε` for all `x`; while `inf_μ J_μ(x) = J*(x)` for every `x`. Hence ADP3 eq. (2.1) is false as written | `Counterexample.Prop212.monotone`, `.contractive`, `.bddBelow_H_all`, `.Jstar_eq_zero`, `.not_exists_uniformly_eps_optimal`, `.exists_Jμ_lt`. Reviewer: confirmed |
| L-5 | If every `T_μ` maps `J ∈ B(X)` into `B(X)` and `T J` is real-valued, then `T J ∈ B(X)`: one of the two membership requirements of ADP3 Assumption 2.1.2 is redundant | `Model.isWBdd_T_of_isWBdd_Tμ` (the Reviewer's proof) |
| L-6 | The 139 Mathlib declarations listed in `MATHLIB_INVENTORY.md` exist in Mathlib `v4.37.1`; `lp (fun _ => ℝ) ∞` is complete; the Loewner order on real matrices is `(B − A).PosSemidef` and is closed; `gelfandRadius a < r` gives geometric decay of `‖a^n‖` | `AbstractDP/Inventory.lean` |
| L-7 | **C2–C5** (ADP3 Props. 2.1.1–2.1.4, pp. 55–60; claims on pp. 58, 66): value iteration for `T_μ` and `T` converges with rate `α^k`; `J* ≤ J_μ`; for every `ε > 0` some policy has `‖J_μ − J*‖ ≤ ε` (weighted form of (2.1)); `J*(x) = inf_μ J_μ(x) = inf_π J_π(x)` (the latter in `EReal`); `T_μ J* = T J*` ⇔ `J_μ = J*`; an optimal stationary policy exists iff the minimum is attained at `J*`; the error bounds of Prop. 2.1.1(d),(e); Prop. 2.1.3 in repaired form (both directions); Prop. 2.1.4(a)–(c) | `Contractive/Bellman.lean` (30 theorems) |
| L-8 | **C6** (ADP3 Prop. 2.2.1, eqs. (2.5)–(2.7)), its `ε`-greedy form, and Prop. 2.3.1 (finitely many policies: greedy policies for `T^k J` are optimal for large `k`). Contraction only | `Contractive/Lookahead.lean` |
| L-9 | **C7** (ADP3 Prop. 2.4.1): for policy iteration `J_{μ^{k+1}} ≤ T J_{μ^k} ≤ J_{μ^k}`, with equality iff optimal; `‖J_{μ^k} − J*‖ ≤ α^k‖J_{μ^0} − J*‖`; finite termination for finitely many policies | `Contractive/PI.lean` |
| L-10 | **C10** (ADP3 Prop. 2.3.2): approximate value iteration, `limsup‖J_k − J*‖ ≤ δ/(1−α)` and `limsup‖J_{μ^k} − J*‖ ≤ ε/(1−α) + 2αδ/(1−α)²`, each also as an explicit bound for every `k`. Contraction only | `Contractive/Approx.lean` |
| L-11 | **C8** (ADP3 Props. 2.4.3, 2.4.4): approximate policy iteration, `‖J_μ̄ − J*‖ ≤ α‖J_μ − J*‖ + (ε+2αδ)/(1−α)` and `limsup‖J_{μ^k} − J*‖ ≤ (ε+2αδ)/(1−α)²`, also as an explicit bound for every `k` | `Contractive/Approx.lean` |
| L-12 | **IM1** (ADP3 Example 1.2.2): a finite-state discounted MDP with bounded costs satisfies the monotonicity and contraction assumptions with `v ≡ 1`, and `T J` is real-valued for every `J`; Bellman's equation; existence of an optimal stationary policy for finite control sets; `T_μ J = g_μ + αP_μ J`, `(I − αP_μ)J_μ = g_μ` | `Instances/FiniteMDP.lean` |
| L-13 | **The one-step lookahead bound (2.6) is attained** (ADP3 Example 2.2.1): a two-state MDP, for every `α ∈ [0,1)` and `ε ≥ 0`, with a policy `μ` that is greedy for `J̃` and `‖J_μ − J*‖ = (2α/(1−α))‖J̃ − J*‖ = 2αε/(1−α)` (a genuine tightness statement for `α, ε > 0`) | `LookaheadTight.Tμ_stay_Jt` (greedy), `norm_Jμ_stay_sub_Jstar_eq`, `norm_Jt_sub_Jstar`, `norm_Jμ_stay_sub_Jstar` |
| L-14 | **LQ, completion of squares**: for symmetric `K` with `R + BᵀKB` invertible and every gain `L`, `Q + LᵀRL + (A+BL)ᵀK(A+BL) = F(K) + (L − L⁺(K))ᵀ(R + BᵀKB)(L − L⁺(K))`; hence for `K ⪰ 0`, `F(K)` is the least element of `{T_L K}`; `F` is monotone on PSD matrices | `LQ.Data.policyOp_eq_riccati_add`, `isLeast_riccati`, `riccati_mono` |
| L-15 | **Lyapunov test**: if `P ⪰ 0` and `P − MᵀPM ≻ 0` then `M^k → 0` (the "⇐" half of LQ0) | `LQ.schurStable_of_lyapunov` |
| L-16 | **Sufficient condition for the stability region** (was P-8; the mathematics is classical — Bitmead, Gevers, Petersen, Kaye 1985, Theorem 1, `LITERATURE.md` §10): if `K ⪰ 0` and `F(K) ⪯ K` (with `Q ≻ 0`, `R ≻ 0`) then `A + BL⁺(K)` is Schur stable; in particular the closed loop of any PSD Riccati solution is Schur stable, and the Riccati equation has **at most one** PSD solution (existence is not proved; without stabilizability there may be none). The hypothesis `K ⪰ 0` cannot be dropped | `LQ.Data.schurStable_closedLoop_gain_of_riccati_le`, `IsRiccatiSolution.schurStable_closedLoop_gain`, `IsRiccatiSolution.eq_of_posSemidef`, `LQ.riccati_le_not_sufficient_without_posSemidef` |
| L-17 | **The LQ7 candidate conjecture is false** (was P-4; an instance of a phenomenon known since De Nicolao 1990, `LITERATURE.md` §10 — the example and the Lean proof are ours, the fact is not): for `A = [[0,1],[0,0]]`, `B = (0,1)ᵀ`, `Q = I`, `R = 1`, `K* = diag(1,2)` is the PSD Riccati solution, `K = [[17,8],[8,6]] ⪰ K*`, and `A + BL⁺(K) = [[0,1],[0,−8/7]]` is not Schur stable. The stability region of one-step lookahead is not an upper set | `LQ.not_forall_ge_Kstar_stabilizing`, `LQ.exists_stabilityRegion_not_isUpperSet` |
| L-18 | **Order-theoretic basics** for complete-lattice value types (ADP3 pp. 7, 55, 58): `T J = inf_μ T_μ J`; under monotonicity `T_μ`, `T` and their iterates are monotone and `T^N J ≤ T_{μ₀}⋯T_{μ_{N−1}} J`; if `J ≤ J̄` and `J ≤ T J` then `J ≤ J*` (second assertion of Prop. 4.3.6), and the analogues for `J_μ` (second assertions of Props. 4.3.4, 4.3.7) — these need only monotonicity | `Basic/Order.lean` (`Monotone.iterate_T_le_Tπ`, `Monotone.le_Jopt_of_le_T`, `Monotone.le_Jμ_of_le_Tμ`, `Monotone.Jμ_le_of_Tμ_le`) |
| L-19 | **Semicontractive models, well-behaved region theorem** (ADP3 Def. 3.2.2, Prop. 3.2.1): for a set `S` and the `S`-regular policies, (a) every `J′` with `J′ ≤ T J′` and `J′ ≤ J̃` for some `J̃ ∈ S` satisfies `J′ ≤ J*_S`, and `T` has at most one fixed point in the well-behaved region `W_S`; (b) if `J*_S` is a fixed point of `T`, then `T^k J → J*_S` for every `J ∈ W_S`; (c) if `J*_S` is a fixed point of `T` and `J*_S ∈ S`, an `S`-regular `μ` is optimal among the `S`-regular policies iff `T_μ J*_S = T J*_S` (`J*_S ∈ S` is needed only for "if", and cannot be dropped). Proved for any complete linear order with the order topology as value type (`EReal` and `ℝ≥0∞` are instances) | `Semicontractive/Regular.lean` (`le_JstarS_of_le_T`, `existsUnique_isFixedPt_mem_wellBehavedRegion`, `tendsto_iterate_T_JstarS`, `isRegularOptimal_iff_Tμ_eq_T`) |
| L-20 | **Policy iteration under regularity** (ADP3 Props. 3.2.3, 3.2.4, 3.2.9): cost improvement along a PI sequence of `S`-regular policies; under the weak PI property **and the continuity condition (3.16)** (`IsContinuousFromAboveOn S`), `J*_S` is a fixed point of `T` and every PI sequence of `S`-regular policies satisfies `J_{μ^k} ↓ J*_S`; with finitely many `S`-regular policies one of them is optimal | `IsPISeq.antitone_Jμ`, `HasWeakPIProperty.isFixedPt_JstarS`, `IsPISeq.tendsto_Jμ_JstarS`, `IsPISeq.exists_isRegularOptimal`, `isFixedPt_JstarS_iff` |
| L-21 | **Noncontractive models** (ADP3 §4.3): under monotonicity and Assumption I (resp. D), `T_{μ₀}⋯T_{μ_N} J̄` is nondecreasing (nonincreasing) in `N`, so `J_π` is a monotone limit; `J̄ ≤ J_π`, `J̄ ≤ J*` (resp. `≥`); `J_π = T_{μ₀} J_{π₁}`; `T J* ≤ J*`; **Prop. 4.3.1** `J_μ = T_μ J_μ`; **Props. 4.3.4 / 4.3.7** `J_μ` is the least (greatest) `J′ ≥ J̄` (`≤ J̄`) with `J′ ≥ T_μ J′` (`≤`). `J_μ = T_μ J_μ` and `T J* ≤ J*` are also proved from parts (a) (the inequality) and (b) of Assumption I alone. Not proved: Bellman's equation `J* = T J*` (Props. 4.3.3, 4.3.6) | `Noncontractive/Assumptions.lean` (`AssumptionI.Jπ_eq_iSup`, `AssumptionI.T_Jopt_le`, `AssumptionI.Jμ_eq_Tμ_Jμ`, `AssumptionI.isLeast_Jμ`, the `AssumptionD` duals; `Model.Jμ_eq_Tμ_Jμ_of_le_of_tendsto`, `Model.T_Jopt_le_of_le_of_tendsto`) |

L-7 … L-21 are proved against statements that the PI has not frozen. For L-12 … L-21 the statements were written by the proof agents themselves. All of them were compared with the sources after proving by fresh-context reviewer agents (`REVIEWS/R2_statements_review.md`: 69 faithful, 4 stronger, 2 weaker — the two documented repairs —, 0 wrong; `REVIEWS/R3_extended_real_review.md`: 49 faithful, 10 stronger, 0 weaker, 0 wrong). The reviewers are instances of the same model as the Builder; this is not an independent check.

## From the sources (`[PAPER]`)

The items under **Statement** / **Hypotheses** in `DEFINITIONS.md` §1–§3 and in `definitions/*.md`, with the references given there — **except** the statements flagged ⚠, which are contradicted by the entries below. The Builder's and the transcribers' own remarks in those files are `[PROOF-DRAFT]`.

## Proof drafts (`[PROOF-DRAFT]`) — written, not accepted by the PI

| # | Claim | Evidence | Reviewer |
|---|---|---|---|
| P-1 | ADP3 Prop. 2.1.3, "if" direction, fails as printed: `H(x,u,J) = x + αJ(x)` on `X = ℕ`, `v ≡ 1`, satisfies (2.2) but `T_μ 0 ∉ B(X)` | `ASSUMPTIONS_LOG.md` A-005 | confirmed |
| P-2 | ADP3 Prop. 4.4.4(d) fails as printed: `T` = identity on a one-point space, `J̄ = 0`, `J ≡ −1` | A-007 | confirmed |
| P-3 | ADP3 Prop. 4.4.3(a) and the remark after it fail as printed: same model, `J′ ≡ 1` | A-008 | confirmed |
| P-4 | *(the case `t = 4` and uniqueness of `K*` among PSD solutions are now `[LEAN]`, see L-17; the family `t ≥ 3` and "the only symmetric solution" remain `[PROOF-DRAFT]`)* The LQ7 candidate conjecture is false. For `A = [[0,1],[0,0]]`, `B = (0,1)ᵀ`, `Q = I`, `R = 1`: `K* = diag(1,2)` is the only symmetric Riccati solution, and `K_t = K* + t(2,1)(2,1)ᵀ ⪰ K*` gives `A + BL⁺(K_t) = [[0,1],[0,−2t/(3+t)]]`, not Schur stable for `t ≥ 3` | `py/lq7_counterexample.py` (exact rational arithmetic); found by the LQ transcription agent | confirmed by hand |
| P-5 | The closed form printed in ADP3 Example 4.3.3 is wrong; the correct one is `(T^k J̄)(x) = min{1, (2^k − 1)x}` | A-006 | confirmed |
| P-6 | LQ4 (cost-difference identity) holds as stated in `AGENTS.md`, for any symmetric Riccati solution `K*` with `R + BᵀK*B` invertible and any `L` with `A + BL` Schur stable | 12-line derivation in `definitions/LQ.md`, "LQ4 — source status" (transcription agent) | not reviewed; reproduced numerically by the Reviewer (309 instances) |
| P-7 | **ADP3 Prop. 3.5.4(b) is false as written for infinite control sets**: in the book's Example 3.4.2 the VI error obeys `e_{k+1} = e_k − e_k²/4`, which is not linear | A-009 | confirmed, independently |
| P-8 | *(now `[LEAN]`, see L-16)* If `K ⪰ 0`, `F(K) ⪯ K`, `Q ≻ 0`, `R ≻ 0`, then `A + BL⁺(K)` is Schur stable. Proof: with `L = L⁺(K)`, `F(K) = Q + LᵀRL + (A+BL)ᵀK(A+BL)`; so `K − (A+BL)ᵀK(A+BL) ⪰ Q + LᵀRL ≻ 0` and `K ⪰ F(K) ⪰ Q ≻ 0`; `xᵀKx` is a strict Lyapunov function | this entry; `REVIEWS/P0_review.md` Finding 12; `definitions/LQ.md` LQ7 (i) | written by the Reviewer |
| P-9 | Under Assumption 2.1.2 the cost `J_π` of a nonstationary policy can be `+∞`; with a real-valued `limsup` the statement "`J* = inf_π J_π`" is false in Lean | A-013; Lean proof in `REVIEWS/P0_review.md` Appendix A.2 (not part of the library) | found independently |
| P-10 | ADP3 eq. (2.1) holds as printed, even for unbounded `v`, when `H(x,u,J + c e) ≤ H(x,u,J) + αc` (e.g. ADP3 Exercise 2.4) | A-001; `REVIEWS/P0_review.md` Finding 16 | written by the Reviewer; not checked by the Builder |
| P-11 | `AGENTS.md`'s working version of Assumption I omits part (c), and without it target I1 is false (ADP3 Example 4.3.1) | `DEFINITIONS.md` X-11 | found by the Reviewer |
| P-12 | In the **scalar** LQ case `K ≥ K*` does imply that one-step lookahead is stabilizing: the closed loop is `ar/(r + b²K)`, stable iff `r + b²K > |a| r`, which is monotone in `K` and holds at a PSD Riccati solution | `REVIEWS/R2_statements_review.md` Finding 19 | written by the Reviewer |
| P-13 | ADP3 Example 1.2.2 needs only the averaged bound `Σ_y p_xy(u)|g(x,u,y)| ≤ B` | `ASSUMPTIONS_LOG.md` A-014 | not in Lean: `FiniteMDP` assumes the pointwise bound |

## Numerical evidence (`[NUMERICAL]`)

| # | Claim | Evidence |
|---|---|---|
| N-1 | In ADP3 Example 3.4.2, `k·e_k → 4` (`3.9997` at `k = 2·10⁵`), and a grid evaluation of `T` agrees with `J − (1+J)²/4` | `py/a009_vi_rate.py` |

## Reported, without artefact (no label)

- The LQ transcription agent reported numerical checks of LQ4, of the matrix Newton identity, and that "about 38 %" of random `K ⪰ K*` (2×2) give an unstable one-step lookahead policy. No script was kept. The Reviewer reproduced the LQ4 check, and found that the percentage depends entirely on the sampler (3 % with its own). **Do not quote the percentage.** To be redone with a committed script in P4, if P4 happens.

## Beliefs (`[CONJECTURE]`)

| # | Claim | Reason |
|---|---|---|
| J-1 | No Lean formalization exists of: semicontractive models and `S`-regular policies; SSP with proper/improper policies; affine monotonic models; Bertsekas-form noncontractive models (Assumptions I, D); the approximate-PI error bound and a tightness instance; LQ4–LQ8 (Newton identity for the Riccati equation with rate, region of stability, Kleinman) | `LITERATURE.md` §9 (re-check of 2026-12-27). **Weak evidence:** the first survey missed three public libraries; the largest existing library was not searched |

## Retracted

| # | Claim | Why |
|---|---|---|
| R-1 | `[CONJECTURE]` "`K ⪰ K*` ⇒ `K ∈ R`" (AGENTS.md LQ7) | Refuted by P-4 |
| R-2 | `[CONJECTURE]` "No Lean, Isabelle or Coq formalization of Bertsekas-style abstract DP exists" (mission statement of `AGENTS.md`; `LITERATURE.md` §1; J-1 in the first version of this file) | False for the contractive layer, the order-theoretic layer and LQ0–LQ3: LMLExplore, LeanEconomics/DynamicProgramming, Tau Ceti (`LITERATURE.md` §9). The two decisive source files were re-fetched and read by the Builder |
| R-3 | The Builder's remark that "`T J ∈ B(X)`" is independent of "`T_μ J ∈ B(X)` for all `μ`" (first version of `DEFINITIONS.md`, DEF-1.6) | Refuted by L-5 |
| R-4 | The first design of `J_π` for real-valued models (`Model.Jπ` at `V = ℝ`) and the planned statement `isGLB_Jπ` | P-9 |
