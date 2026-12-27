# ROADMAP — what is proved, what is open

IDs are those of `AGENTS.md`; `docs/BOOK_MAP.md` gives the Lean names. "Elsewhere" means: a Lean formalization of a closely related result was found in another library (`LITERATURE.md` §9), in a different formulation and not compared with ours.

## Proved (on `main`)

| Area | IDs | Notes |
|---|---|---|
| Contractive models | C1–C8, C10 | Bertsekas form: `H(x,u,J)`, `U(x)`, weighted sup-norm on any state space. C8 (approximate policy iteration) was not found elsewhere |
| Finite discounted MDP | IM1, C6-tight | Also the worked example of instantiation |
| Linear-quadratic | parts of LQ0–LQ3, LQ7 | Algebra of the Riccati map; Lyapunov test; `K ⪰ 0` and `F(K) ⪯ K` ⇒ stabilizing; at most one PSD Riccati solution (existence not proved); the stability region is not upward closed. Both stability facts are classical (`LITERATURE.md` §10) |
| Semicontractive foundations | SC0, SC1, SC3 (weak PI) | `S`-regular policies; the well-behaved region theorem (Prop. 3.2.1); Props. 3.2.3, 3.2.4, 3.2.9. Value type: any complete linear order with the order topology |
| Noncontractive foundations | parts of I1, D1 | Assumptions I and D; `J_π` as a monotone limit; Props. 4.3.1, 4.3.4, 4.3.7; `T J* ≤ J*` |
| Audit | A-001 | Counterexample to ADP3 eq. (2.1) |

## Open targets

### Good first contributions

| Target | What to do | Hints |
|---|---|---|
| **C9** — optimistic policy iteration (ADP3 Prop. 2.5.1, Lemmas 2.5.1–2.5.4) | State and prove convergence of `J_{k+1} = T_{μ^k}^{m_k} J_k` | The four lemmas are transcribed in `DEFINITIONS.md` (C9); everything needed is in `Contractive/Bellman.lean` |
| **C11** — tightness of the approximate-PI bound (NDP Example 6.4) | For every `η > 0` exhibit a finite MDP and an approximate-PI run whose error exceeds `(ε+2αδ)/(1−α)² − η` | Use `Instances/FiniteMDP.lean`; the bound is approached as the number of states grows, not attained; see `DEFINITIONS.md` (C11) for what the book's sketch leaves out |
| **Counterexamples of the audit in Lean** | A-005, A-007, A-008 are one-state or countable-state models checked by hand | Follow `Counterexamples/Prop212.lean` |
| **Helper consolidation** | Move general sup-norm lemmas out of the `FiniteMDP` namespace; remove private duplicates in `PI.lean` | `STATUS.md` §6 |
| **Worked examples for Chapters 3–4** | Move the reviewer's instances into `Instances/`: ADP3 Example 3.2.1 (an `S`-regular and an `S`-irregular policy, `J*_S`, the well-behaved region), and Assumptions I and D for deterministic models `H = g + J∘f` with `g ≥ 0` / `g ≤ 0` | Compiling code in `REVIEWS/R3_extended_real_review.md`, Appendix A.3 and A.5; the in-file examples of `Regular.lean` and `Assumptions.lean` are only consistency checks |
| **Boundedness lemmas for the `limsup` theorems** | Export `IsBoundedUnder` for the sequences in `approxVI_limsup_le`, `approxPI_limsup_le`, so that a reader of the `limsup` form alone can see it is not a junk value | Proved in the appendix of `REVIEWS/R2_statements_review.md` |
| **Prop. 2.1.3 as one equivalence** | Combine `Tμ_le_Tμ_add` and `of_one_sided` into a single `iff` | Same appendix |
| **`Jstar_congr`** | `hC.Jstar` depends on the proof `hC` and on `α`; a congruence lemma is needed when two moduli are in play | `DESIGN.md` D11 |

### Research-level targets

For the semicontractive and noncontractive layers we found no formalization elsewhere. For the linear-quadratic rows read `LITERATURE.md` §9 and §10 first: much is classical mathematics, and a larger Lean development of the Riccati equation exists.

| Target | Source | State of the transcription |
|---|---|---|
| **Layer N** — monotone increasing/decreasing models: Bellman's equation `J* = T J*` and extremality of `J*` (I1, D1), optimality conditions (I2, D2), convergence of value iteration (I3, D3) | ADP3 §4.3: Props. 4.3.2, 4.3.3, 4.3.5, 4.3.6, 4.3.9, 4.3.10, 4.3.13, 4.3.14 | `definitions/N.md` (48 entries). The inequality `T J* ≤ J*` and the comparison halves are done (`Noncontractive/Assumptions.lean`, `Basic/Order.lean`). Missing: existence of `ε`-optimal policies under I (Prop. 4.3.2, the diagonal construction that uses part (c)) and `J*_N = T^N J̄` under D (Prop. 4.3.5) |
| **N0** — the counterexamples of ADP3 Ch. 4 | Examples 4.2.1–4.2.4, 4.3.1–4.3.3 | `definitions/N.md`; the closed form printed in Example 4.3.3 is wrong (A-006) |
| **Layer SC** — the rest of the semicontractive theory: rate of value iteration (Prop. 3.2.2), strong PI property (Props. 3.2.5–3.2.8), the main assumption and theorem of §3.3 (SC2), perturbations (SC4) | ADP3 §3.2–3.4; the SIAM 2017 paper | `definitions/SC.md` (54 entries); book and paper differ in several hypothesis lists. Prop. 3.2.2 needs a bridge between `Semicontractive/` and the space `B(X)` of `Contractive/Space.lean` |
| **IM2** — finite stochastic shortest path with proper/improper policies | ADP3 §3.5.1 | `definitions/SC.md` Part D. Prop. 3.5.4(b) is false as written for infinite control sets (A-009) |
| **IM3** — affine monotonic / exponential-cost models | ADP3 §3.5.2; arXiv:1608.01393 | `definitions/SC.md` Part E |
| **LQ4** — cost-difference identity `K_L − K* = Σ_k (A_Lᵀ)^k (L−L*)ᵀ(R+BᵀK*B)(L−L*) A_L^k` | classical; derivation in `definitions/LQ.md` | Needs the series `K_L` (discrete Lyapunov equation); `LQ.Data.policyOp_eq_riccati_add` is the algebraic core |
| **LQ5, LQ6** — policy iteration as Newton's method on the Riccati equation, with quadratic rate | Bertsekas 2022; Hewer 1971 | An explicit global constant is proposed in `definitions/LQ.md` (unreviewed) |
| **LQ7** — describe the stability region `{K ⪰ 0 : A + BL⁺(K) Schur stable}` | An exact description was not found in the literature; sufficient conditions and counterexamples are classical (Bitmead et al. 1985; the "fake algebraic Riccati" estimate of 1988; De Nicolao 1990 — `LITERATURE.md` §10) | In the library: it contains `{K ⪰ 0 : F(K) ⪯ K}` and is not upward closed (`LQ/Region.lean`), both known facts. Not in the library: the weaker classical condition `F(K) ≺ K + Q`; multi-step lookahead; truncated rollout |
| **Bridges** to LMLExplore, LeanEconomics, Tau Ceti | — | Show that `Model.Contractive` gives the Blackwell-type conditions used there, so that results can be imported instead of re-proved; compare statements |
| **Borel models** (universally measurable policies) | Bertsekas–Shreve | Mathlib has analytic sets but no universal measurability; a measurable-selection PR is open (`LITERATURE.md` §9.5) |

### Audit

`ASSUMPTIONS_LOG.md` A-012 lists 44 candidate findings from the transcription pass that nobody has re-checked. Confirming or refuting one of them is a self-contained task.

## How to claim a target

Open an issue naming the ID, then a pull request from a branch `statements/<ID>` with the statement and a `sorry` (`CONTRIBUTING.md`, rule 3). The statement is compared with the transcription before the proof is reviewed.
