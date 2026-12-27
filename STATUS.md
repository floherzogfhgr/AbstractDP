# STATUS.md — Track T1 (`AbstractDP`)

> Updated at the end of every session. Last update: **2026-12-27, end of session 1**.

## Current phase

**Re-scoped track (PI decision D-018). The basic Lean machinery is built, reviewed by agents, and published on GitHub; the repository is public since 2026-12-27 (PI decisions D-019, D-032). Waiting for the PI: statement freeze.**

No statement has been frozen by the PI. No gate of `AGENTS.md` has been formally passed; the PI's decisions of 2026-12-27 replace gates G0/G1 for the work done so far (`DECISIONS.md` D-018 … D-026).

## 1. Decisions taken by the PI on 2026-12-27

- **Option A**: T1 is re-scoped to what existing Lean libraries do not cover, keeping the thin contractive core as substrate (`AGENTS.md`, amendments box; `LITERATURE.md` §9).
- **Goal**: a GitHub repository that is a complete resource for others doing this kind of research, providing the basic Lean machinery.
- The core results are proved now rather than stopping at statements with `sorry`; the T2–T4 proposal files are not part of the repository.
- The git history is squashed before publication; the GitHub repository is deleted and recreated from the squashed history so that no earlier commit remains reachable.
- The repository contains a concise paper on what is provided and how to use it.

## 2. What is on `main` (machine-checked; `scripts/hygiene.sh`: 0 violations)

16 library files, about 5,600 lines, 424 theorems; 832 constants audited, axioms ⊆ `propext`, `Classical.choice`, `Quot.sound`.

| Area | Files | Content | T1 IDs |
|---|---|---|---|
| Model, order | `Basic/Model.lean`, `Basic/Order.lean` | Abstract model, policies, `T_μ`, `T`, `J_π`, `J*`; monotonicity and its consequences for complete-lattice value types | §3.1 |
| Space | `Contractive/Space.lean` | `B(X)` with the weighted sup-norm; completeness | — |
| Contractive core | `Contractive/Assumption.lean`, `Bellman.lean` | Contraction assumption; fixed points; value iteration with rate; `J* = inf_μ J_μ = inf_π J_π`; optimality conditions; error bounds (Props. 2.1.1–2.1.4) | C1–C5 |
| Lookahead | `Contractive/Lookahead.lean` | Prop. 2.2.1 (three bounds, and (2.7) with the sharper constant `2α/(1−α)`), `ε`-greedy form, Prop. 2.3.1 | C6 |
| Policy iteration | `Contractive/PI.lean` | Prop. 2.4.1 | C7 |
| Approximations | `Contractive/Approx.lean` | Prop. 2.3.2; Props. 2.4.3–2.4.4, `(ε+2αδ)/(1−α)²` | C10, C8 |
| Instance | `Instances/FiniteMDP.lean` | Finite discounted MDP (Example 1.2.2) and corollaries; matrix view; Example 2.2.1: bound (2.6) is attained | IM1, C6-tight |
| Semicontractive | `Semicontractive/Regular.lean` | `S`-regular policies, `J*_S`, `W_S`; Prop. 3.2.1 (all parts), Props. 3.2.3, 3.2.4, 3.2.9 | SC0, SC1, SC3 (weak PI) |
| Noncontractive | `Noncontractive/Assumptions.lean` | Assumptions I and D; `J_π` as a monotone limit; Props. 4.3.1, 4.3.4, 4.3.7; `T J* ≤ J*` | parts of I1, D1 |
| LQ | `LQ/Basic.lean`, `Stability.lean`, `Region.lean` | Riccati map, completion of squares, `F(K) = min_L T_L K`, monotonicity; Lyapunov ⇒ Schur stable; `K ⪰ 0` and `F(K) ⪯ K` ⇒ lookahead stabilizing; at most one PSD Riccati solution; the stability region is not upward closed; `F(K) ⪯ K` without `K ⪰ 0` is not enough | parts of LQ0–LQ3, LQ7 |
| Counterexample | `Counterexamples/Prop212.lean` | ADP3 eq. (2.1) fails for unbounded weights | A-001 |
| Inventory | `Inventory.lean` | 139 Mathlib names, 12 examples | — |

**Not done:** C9, C11, C12; Bellman's equation and the main theorems of Layers N and SC; SSP and affine-monotonic instances; LQ4 (cost-difference identity), LQ5–LQ6; bridge lemmas to the existing libraries. See `docs/ROADMAP.md`.

## 3. How the statements came about — read this before trusting them

The statement-first rule of `AGENTS.md` §2.2 was **not** followed for this build-out (D-020, with the PI's approval). What actually happened:

| Files | Who wrote the statements | When they were compared with the sources |
|---|---|---|
| `Contractive/Bellman.lean`, `Lookahead.lean`, `PI.lean`, `Approx.lean` | The Builder, from `DEFINITIONS.md`, with `sorry`, before the proof agents started. One was then changed by a proof agent: `JπE_eq_of_isWBdd` gained the contraction assumption, without which it is false (D-027). One was added afterwards by the Builder (the sharper form of (2.7)) | After proving (review R2) |
| `Instances/FiniteMDP.lean`, `LQ/*.lean` | The proof agents, from a specification by the Builder (structure fields, formulas, list of targets) | After proving (review R2) |
| `Basic/Order.lean`, `Semicontractive/Regular.lean`, `Noncontractive/Assumptions.lean` | The proof agent, from `definitions/SC.md`, `definitions/N.md` and the book | After proving (review R3) |

None of this can be verified from the public git history, which is a single commit.

**Review results.** R2 (`REVIEWS/R2_statements_review.md`): 69 statements faithful, 4 stronger than the source, 2 weaker (the two documented repairs, A-001 and A-005), 0 wrong. R3 (`REVIEWS/R3_extended_real_review.md`): 49 faithful, 10 stronger, 0 weaker, 0 wrong. Both verdicts were "accept with required changes"; every required change was in the *documents* — summaries by the Builder that dropped a hypothesis or overstated a claim — and all are applied (D-028, D-029). The reviewers are fresh-context instances of the same AI model as the Builder, briefed by it. That is not an independent check.

## 4. Verification state

| Check | State |
|---|---|
| `lake build`, axiom audit of every constant, forbidden tokens, build log | green locally: 832 constants, 0 violations (`AXIOMS.txt`) |
| CI on GitHub | The workflow ran successfully on 2026-12-27 on an earlier tree of the same day (contractive layer, finite MDP, LQ; 3m42s). The run for the published commit is listed under the repository's Actions tab; its result is not recorded in this file, because a file cannot record the CI result of its own commit |
| Evidence reference for `[LEAN]` labels | git tag `v0.1.0` |
| Review of P0 material | `REVIEWS/P0_review.md`: accept with required changes, applied |
| Review of statements | `REVIEWS/R2_…`, `REVIEWS/R3_…`: accept with required changes, applied |
| Human review of statements | **none yet** |

## 5. Open points for the PI

1. **Statement freeze.** Nothing is frozen. The fidelity tables of R2 and R3 list every statement with its source and verdict; they are the natural basis for a freeze.
2. ~~Confirm or reject D-005, D-022, D-027~~ — **confirmed by the PI on 2026-12-27**: C1 proved before any freeze (D-005), license Apache-2.0 (D-022), the contraction assumption added to `JπE_eq_of_isWBdd` by a proof agent (D-027).
3. ~~Check the wording of the book findings before the repository becomes public~~ — **wording approved by the PI on 2026-12-27** (D-030). The findings: five statements of ADP3 are false as written (`ASSUMPTIONS_LOG.md` A-001, A-005, A-007, A-008, A-009), and `AGENTS.md`'s working Assumption I lacks part (c); they are stated in `README.md` and in the paper. The approval concerns the wording; the truth label of each finding is unchanged.
4. **The paper** (`paper/abstractdp.tex`, PDF committed; author Florian Herzog) is not submitted anywhere (gate G5).
5. ~~Visibility~~ — **the PI made the GitHub repository public on 2026-12-27** (D-032).
6. ~~Commit identity~~ — **accepted by the PI on 2026-12-27** (D-031): commits carry a neutral agent identity, not the PI's name or e-mail; the PI's name appears only as author of the paper.

## 6. History

The public history starts with a single root commit, tagged `v0.1.0`; later commits change documents only unless they say otherwise, so the tag remains the evidence reference for the `[LEAN]` labels until a new tag is set. Hashes that appear in older records (`REVIEWS/P0_review.md`, `REVIEWS/R2_statements_review.md`, `AI_LOG.md`, `DECISIONS.md`: `dd40848`, `b86a5b9`, `6a54568`, `2b798b4`, `7a9d8bc`) refer to pre-publication history that is not part of this repository; the PI holds a backup bundle of it.

| Pre-publication commit | Content |
|---|---|
| `dd40848` | P0 deliverables as first written (reviewed in `REVIEWS/P0_review.md`) |
| `b86a5b9`, `6a54568` | Stop condition reported; P0 review applied |
| `2b798b4`, `7a9d8bc` | Re-scope; contractive layer C2–C10, IM1, LQ (the tree reviewed in R2) |

## 7. Open items

- **Prior art found after publication (D-033).** The linear-quadratic results are classical mathematics, and `google-deepmind/formal-papers` has a larger Lean development of the Riccati equation (`LITERATURE.md` §10). Still to do: compare our LQ statements with the classical theorems and with that development line by line; decide whether `lean/AbstractDP/LQ/` should be kept, reduced to what is not available elsewhere, or rebuilt on the external library. The 1990 paper of De Nicolao was not obtained.

- Obtain Hewer (IEEE TAC 1971), Kleinman (IEEE TAC 1968), Lesner–Scherrer (arXiv:1304.5610).
- Have the decisive files of the overlapping libraries compiled, and compare their statements with ours.
- Process the remaining candidate findings (`ASSUMPTIONS_LOG.md` A-012).
- Move the reviewers' worked examples and auxiliary lemmas from the review appendices into the library (`docs/ROADMAP.md`, "Good first contributions").
- Consolidate helper lemmas that the proof agents duplicated (`PI.lean` has private copies of monotonicity lemmas that are public in `Bellman.lean`; general sup-norm helpers sit in the `FiniteMDP` namespace).
- The local directory name `DP_lean ` ends with a space (risk R-5).
