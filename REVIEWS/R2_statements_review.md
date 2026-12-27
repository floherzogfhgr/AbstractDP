# R2 review — statements of the contractive layer, the finite-MDP instance, the LQ files, and the documents

| | |
|---|---|
| Date | 2026-12-27 |
| Commit | Asked to review `2b798b4` (`main`). **During the review the history was squashed**: `main` and `origin/main` now point to the single root commit `7a9d8bc`; `2b798b4` no longer exists in the repository. Everything below refers to the tree of `7a9d8bc`. I could not compare it with `2b798b4`. For the files I read before the squash (`STATUS.md`, `README.md`, `CLAIMS.md`, `DEFINITIONS.md`, the Lean files) I re-checked that the working tree equals `7a9d8bc`, except as stated in the next row |
| Working tree | Other processes edited the tree while I worked. At my last check (13:17 local time), uncommitted changes relative to `7a9d8bc` existed in `README.md`, `CLAIMS.md`, `DECISIONS.md`, `AI_LOG.md`, `ASSUMPTIONS_LOG.md`, `docs/BOOK_MAP.md`, `docs/ROADMAP.md`, `.gitignore`, `AXIOMS.txt`, `scripts/Axioms.lean`, `lean/AbstractDP.lean`, `lean/AbstractDP/Contractive/Lookahead.lean` (one theorem added), and a new directory `paper/`. Of these I reviewed only: the added theorem in `Lookahead.lean`, the in-scope rows of the new entry A-014, and the new block of `AI_LOG.md`. I scanned `paper/abstractdp.tex` for the sentences I had already flagged elsewhere; I did not review it |
| Reviewer | Fresh-context sub-agent (Claude Code, model `claude-fable-5-2` — **the same model as the Builder**), briefed by the coordinating session. I wrote none of the reviewed material. The brief named the items to check and gave the expected numbers of the LQ example; I re-derived them by hand. No web access used |
| Files changed by this review | Only this file |

**Tools.** Rendered PDF pages of ADP3: PDF pp. 26–28, 70–79, 82–91 (printed pp. 10–12, 54–63, 66–75). `lake env lean` on scratch files that `import AbstractDP`, and on each reviewed library file separately (no `lake build`, no `scripts/hygiene.sh`). `pdftotext` on *Lessons from AlphaZero* for searching two cited passages. Read-only `git`. A 20-line Python script to count docstrings.

**What I checked.** Every public declaration of `Contractive/Bellman.lean`, `Lookahead.lean`, `PI.lean`, `Approx.lean` against the rendered page it cites (hypotheses, quantifier order, constants, indices, where monotonicity is assumed). `Instances/FiniteMDP.lean` against Example 1.2.2 (p. 12) and Example 2.2.1 (pp. 62–63). `LQ/Basic.lean`, `Stability.lean`, `Region.lean`: definitions against the standard formulas, the completion-of-squares identity and the numbers of the counterexample by hand, the junk-value question for `⁻¹`. `CLAIMS.md` L-7 … L-17, `docs/BOOK_MAP.md`, `README.md`, `docs/ROADMAP.md`, `docs/METHOD.md` §2 and §7, `STATUS.md`, against the code, `AI_LOG.md` and `REVIEWS/P0_review.md`. Axioms, forbidden tokens, linter warnings.

**What I did not check** is in the last section.

Labels: **[LEAN-scratch]** = compiled by me against the built library, `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`; sources in the Appendix. Hand arguments of mine are **[PROOF-DRAFT]**.

---

## Verdict

**ACCEPT WITH REQUIRED CHANGES.**

The Lean statements are sound. I found **no wrong statement, no vacuous statement and no reliance on a junk value** in the four `Contractive/` files, in `FiniteMDP.lean` or in the three LQ files. The two deliberate deviations from the printed text (weighted form of (2.1); repaired converse of Prop. 2.1.3) are documented and correct. All required changes concern the documents.

Required (all `major`; none is `blocking`):

1. **(Finding 1)** `README.md`, `STATUS.md`, `docs/ROADMAP.md` state the LQ sufficient condition as "`F(K) ⪯ K` ⇒ lookahead stabilizing". Without `K ⪰ 0` this is false; counterexample machine-checked. Add `K ⪰ 0` in all five places.
2. **(Finding 2)** `README.md`, last section: "Dimitri P. Bertsekas (1942–2026)". Nothing in the repository supports the second year. Remove it or have the PI confirm it against a source.
3. **(Finding 3)** `README.md`, "Related Lean libraries": "What this library adds is …" is stated as fact about libraries whose statements were not compared and one of which was not read. Reword as what was not found, with the date.
4. **(Finding 4)** `STATUS.md` §3.1 says all statements were transcribed before proving and "none was altered". `AI_LOG.md` contradicts this in two ways, the pointer to `DECISIONS.md` is dangling, and nothing of it can be verified from the squashed history. Correct the paragraph and add the missing `DECISIONS.md` entries.
5. **(Finding 5)** `docs/METHOD.md` §7.8 and `paper/abstractdp.tex` describe a process in which statements are compared with the source *before* proving, with one early proof as the only deviation. In this repository every result of L-7 … L-17 was proved before any comparison or freeze. Say so.

---

## Findings

### 1. `major` — "`F(K) ⪯ K` ⇒ stabilizing" is stated without `K ⪰ 0` in five places; it is false without it

- **Location.** `README.md`: table row `LQ/Stability.lean` ("`F(K) ⪯ K` implies the lookahead policy is stabilizing") and the paragraph "On the control side" ("`F(K) ⪯ K` is a correct sufficient condition"). `STATUS.md` §2, row LQ. `docs/ROADMAP.md`: row "Linear-quadratic" and row LQ7 ("it contains `{K : F(K) ⪯ K}`").
- **What is wrong.** The Lean theorem `LQ.Data.schurStable_closedLoop_gain_of_riccati_le` has the hypothesis `hK : K.PosSemidef`, and `CLAIMS.md` L-16 and `paper/abstractdp.tex` state it. The five summaries drop it. It cannot be dropped, even when `R + BᵀKB` is invertible and positive.
- **Evidence [LEAN-scratch] (Appendix A.2).** Scalar problem `a = 10`, `b = q = r = 1`, `K = −1/2`: `R + BᵀKB = 1/2`, `F(K) = 1 − 50 − 50 = −99 ⪯ K`, `L⁺(K) = 10`, closed loop `20`. Theorem `R2.riccati_le_not_sufficient_without_psd : IsUnit (P.S K) ∧ P.riccati K ≤ K ∧ ¬ SchurStable (P.closedLoop (P.gain K))`. The stability region is defined inside the PSD cone, so `{K : F(K) ⪯ K}` is also not a subset of it.
- **Fix.** Write "`K ⪰ 0` and `F(K) ⪯ K`" in the five places; in the ROADMAP row write `{K ⪰ 0 : F(K) ⪯ K}`. Optionally add the counterexample to `LQ/Region.lean`. The audit of the book lists two findings of exactly this kind (a dropped bound, A-007 and A-008).

### 2. `major` — `README.md` gives a year of death for D. P. Bertsekas that nothing in the repository supports

- **Location.** `README.md`, "License and acknowledgement": "due to Dimitri P. Bertsekas (1942–2026)".
- **What is wrong.** `grep -rn 1942` over the repository and the program directory finds this one line. No source is cited, `LITERATURE.md` does not mention it, and `AI_LOG.md` records no human input on it. I cannot verify it offline and I do not know it to be true or false.
- **Fix.** Remove the years, or let the PI confirm them against a source before the repository is made public.

### 3. `major` — `README.md`: the sentence on what the library adds relative to other libraries is stronger than the evidence

- **Location.** `README.md`, "Related Lean libraries": "What this library adds is Bertsekas's own formulation — constraint sets `U(x)`, weighted sup-norms on arbitrary state spaces, minimization, the approximate-policy-iteration bound — as a base for …".
- **What is wrong.** (i) `LITERATURE.md` §9.6: "the 'nothing found' rows above are beliefs, not established facts"; §9.2: the Tau Ceti sources were not read; §9 header: nothing was compiled. The same README paragraph says "We have not compared statements with those libraries." A list of additions is a comparison. (ii) "minimization" is contradicted by `LITERATURE.md` §9.2 itself: LeanEconomics has "minimization by duality". (iii) The other libraries are active (LMLExplore: last commit 2026-12-22 per §9.2); the sentence is undated.
- **Fix.** For example: "As of 2026-12-27 we did not find the following in the parts of those libraries that we read: a mapping `H(x,u,J)` with constraint sets `U(x)`; weighted sup-norms on arbitrary state spaces; the approximate-policy-iteration bound; semicontractive or noncontractive models. Tau Ceti's sources were not read." `docs/ROADMAP.md` ("was not found elsewhere") already has the right register.

### 4. `major` — `STATUS.md` §3.1 overstates the statement discipline; `AI_LOG.md` contradicts it; the pointer to `DECISIONS.md` is dangling

- **Location.** `STATUS.md` §3.1: "All statements on `main` were transcribed from `DEFINITIONS.md` / `definitions/*.md` before proving, and the proof agents were not allowed to alter them (none was altered; two proofs turned out to need fewer hypotheses than the informal plan, see `DECISIONS.md`)." `DECISIONS.md` D-020.
- **What is wrong.**
  1. `DECISIONS.md` has no entry about two proofs or fewer hypotheses (`grep -n fewer DECISIONS.md` is empty). I cannot tell which statements are meant. Candidates by docstring: `LQ.schurStable_of_lyapunov` (`P ⪰ 0` instead of `P ≻ 0`) and `LQ.Data.policyOp_eq_riccati_add`.
  2. The uncommitted block of `AI_LOG.md` says that proof agent A1 "added `include hC` to `JπE_eq_of_isWBdd`, whose statement is false without the contraction assumption". That adds a hypothesis to a statement in order to prove it. It is the right repair, but it is an alteration by a proof agent, which D-020 forbids ("a statement found false is reported, not adjusted") and §3.1 denies.
  3. The same block says that for `Instances/FiniteMDP.lean` the "statements and proofs" are proof agent A3's, and for the LQ files "definitions, statements and proofs" are proof agent A5's. So for these files the statements were written by the agent that proved them, not "transcribed … before proving" by someone else.
  4. None of this can be verified from the repository: the public history is one commit that contains statements and proofs together, and the branch `statements/P1` is gone.
- **Fix.** Rewrite §3.1 along the lines of `AI_LOG.md`: Builder-written `sorry` statements for the four `Contractive/` files; one of them changed by the proof agent (name it, say what changed); statements of `FiniteMDP.lean` and `LQ/*.lean` written by the proving agents; the pre-proof files are not in the public history. Add `DECISIONS.md` entries for the `include hC` change and for the "two proofs", or delete that clause.

### 5. `major` — `docs/METHOD.md` §7.8 and the paper describe the process as it was planned, not as it happened

- **Location.** `docs/METHOD.md` §5 (phases), §7.8 ("We proved one result early 'for design validation'"); the introduction ("The repository itself is the worked example"). `paper/abstractdp.tex`, "The method behind it": "statements transcribed from the rendered page and compared with the source before proving".
- **What is wrong.** `DECISIONS.md` D-005 already lists more than one result (C1 and the four fixed-point lemmas), D-006 adds the counterexample file, and D-020 (confirmed by the PI) authorizes proving the whole contractive layer, the MDP instance and the LQ files before any freeze. The comparison with the sources is this review, after the proofs. `README.md`, `STATUS.md` and `CLAIMS.md` disclose that nothing is frozen; `METHOD.md` and the paper do not disclose that gate 2 of §5 was skipped for everything in L-7 … L-17.
- **Fix.** In §7.8 add: "Later, with the PI's approval (D-020), the contractive layer, the finite-MDP instance and the LQ files were proved before any statement was frozen; the comparison with the sources was done afterwards (`REVIEWS/R2_statements_review.md`). This is a deviation from §5." In the paper replace "before proving" by "after proving, by a fresh-context reviewer".

### 6. `minor` — `CLAIMS.md` header is stale; no commit hash is recorded for the `[LEAN]` labels; the CI result is unrecorded

- `CLAIMS.md` header: "The CI workflow has never run on a remote (there is none)". `git remote -v` shows `origin`, and `origin/main` is at `7a9d8bc`.
- `CLAIMS.md` points to "the commit recorded under 'Commits' in `STATUS.md`". `STATUS.md` §5 now lists only pre-squash hashes that no longer exist and says the evidence commit is "the current head of `main`". That is a moving reference; P0 Finding 12 asked for a hash. Record `7a9d8bc` (or its successor).
- `STATUS.md` §4 says of the CI "result to be recorded here"; §5 says "every push is checked by `scripts/hygiene.sh` in CI". Until a result is recorded, "CI green" is still met only locally. I did not query GitHub.

### 7. `minor` — "the PSD solution of the Riccati equation is unique" presupposes existence

- **Location.** `CLAIMS.md` L-16; `README.md`, `STATUS.md`, `docs/ROADMAP.md` ("uniqueness of the PSD Riccati solution"); `paper/abstractdp.tex`; header of `LQ/Stability.lean`.
- **What is wrong.** `IsRiccatiSolution.eq_of_posSemidef` proves that two PSD solutions coincide. Under the hypotheses of `LQ.Data` (`Q ≻ 0`, `R ≻ 0`, no stabilizability) a PSD solution need not exist. The docstring of the theorem says "Existence is not addressed here"; the summaries do not.
- **Evidence [LEAN-scratch] (Appendix A.1, G).** `A = 2`, `B = 0`, `Q = R = 1`: `R2.no_psd_riccati_solution : ¬ ∃ K, K.PosSemidef ∧ P.IsRiccatiSolution K`.
- **Fix.** "There is at most one PSD solution of the Riccati equation (existence is not proved)."

### 8. `minor` — L-13 and the C6-tight row cite only half of the evidence; the headline theorem includes the degenerate cases

- `CLAIMS.md` L-13 and `docs/BOOK_MAP.md` (C6-tight) cite `LookaheadTight.norm_Jμ_stay_sub_Jstar` for "… for a greedy `μ`". That the policy is greedy is the separate theorem `LookaheadTight.Tμ_stay_Jt`; the value `2αε/(1−α)` is `norm_Jμ_stay_sub_Jstar_eq`. Cite all three.
- The theorem holds for `ε ≥ 0` and `α ∈ [0,1)`. For `ε = 0` or `α = 0` it reads `0 = 0` [LEAN-scratch, Appendix A.1, E]. Tightness is the case `α, ε > 0`, where both sides equal `2αε/(1−α) > 0`. Say so in the docstring.

### 9. `minor` — Stale text

- `Basic/Model.lean`, docstring of `JoptE`, and `Contractive/Assumption.lean`, docstring of `Jstar`: "(target C3, not yet formalized)". It is `Model.Contractive.Jstar_eq_JoptE`.
- `ASSUMPTIONS_LOG.md` A-005: "Lean statement. Drafted, not frozen, not proved (… branch `statements/P1`)". It is proved on `main`; the branch does not exist.
- `DEFINITIONS.md` C2, C3: "Lean (draft) … draft statements, not frozen"; the lists omit `exists_Jμ_le_Jstar_add`, `Jstar_apply_eq_iInf_Jμ`, `JπE_eq_of_isWBdd`. C6: Prop. 2.3.1 is listed as "not targeted" but is formalized.
- `STATUS.md` §1 heading: "D-018 … D-024"; D-025 and (uncommitted) D-026 exist.
- `AGENTS.md`, amendment A2, names `docs/TUTORIAL.md`. There is no such file.

### 10. `minor` — `README.md`: smaller overstatements

| Sentence | What is wrong | Fix |
|---|---|---|
| "`docs/BOOK_MAP.md` maps every result to its Lean name" | It maps the headline results. Not listed, for example: `Jstar_le_of_T_le`, `iterate_T_apply_le_Tπ`, `abs_Tπ_sub_Tπ_le`, `IsRiccatiSolution.le_of_riccati_le`, `le_zero_of_le_conj_of_schurStable`; the IM1 row ends with "…" | "the targeted results" |
| "`Inventory.lean` — Every Mathlib declaration the library relies on" | The library uses declarations that are not in it: `CFC.exists_pos_algebraMap_le_iff`, `Finite.exists_ne_map_eq_of_infinite`, `Matrix.PosDef.diagonal`, `Set.exists_min_image`, `Matrix.rowStochastic` (0 matches each in `Inventory.lean`). `METHOD.md` §6 says it correctly: "the design relies on" | as in `METHOD.md` |
| "none affects a main theorem" (also in the paper) | The P0 Reviewer: "This is a search of the text, not a proof" | "we found no later use of them in a main theorem" |
| "Formalization forces every hypothesis into the open. So far … five statements" | Three of the five (A-007, A-008, A-009) concern Chapters 3–4, for which no Lean statement was on `main` at `7a9d8bc`; `AI_LOG.md` attributes them to the transcription agents. One of the five counterexamples is in Lean. The Evidence column is honest; the lead sentence is not | "Formalization and the transcription that precedes it …" |
| Row Prop. 3.5.4(b) | `CLAIMS.md` P-7 and the P0 review restrict the finding to infinite control sets | add "for infinite control sets" |
| Row Prop. 2.1.3: "needs `T_μ`, `T` to map `B(X)` into itself" | The repaired converse also concludes monotonicity only on `B(X)` (`of_one_sided`), not Assumption 2.1.1 on `R(X)` | add "and gives monotonicity on `B(X)` only" |
| Row "Prop. 4.4.4(d); Prop. 4.4.3(a) … (the original statements in §4.3 are correct)" | P0 Finding 9: Prop. 4.4.3(a) is a new proposition, not a restatement. The paper's table has this right | split the row as in the paper |
| "one of the two membership requirements in the contraction assumption is redundant" | Only given that `T J` is real-valued (`CLAIMS.md` L-5 says so) | add the qualifier |

### 11. `minor` — "independent AI reviewer"

`README.md` (status box, repository map) and the paper call the reviews "independent". The Reviewer is a fresh-context instance of the same model as the Builder, started and briefed by the Builder's session; the brief for this review listed the checks and the expected numbers. `METHOD.md` §2 says "agent, fresh context", which is accurate. The paper also states "Statements were compared with the sources by independent AI reviewers" in a file written before this report existed. Fix: "a fresh-context instance of the same AI model, briefed by the Builder"; let the paper's sentence follow the reviews, with their verdicts.

### 12. `minor` — Who caught the junk-prone definition of `J_π`: the documents disagree

`docs/METHOD.md` §2: the Reviewer found "a definition that made a planned theorem false … none of which the Builder had seen". The paper: "Both were caught by a separate agent, not by the one that made them." `AI_LOG.md` and `ASSUMPTIONS_LOG.md` A-013: "Found independently by the Builder (while drafting the C3 statements) and by the Reviewer"; `CLAIMS.md` P-9: "found independently". One of the two versions is wrong. I cannot tell which: the draft branch is gone.

### 13. `minor` — New entry A-014 (uncommitted): one row carries a `[LEAN]` label that no theorem supports; the entry announces this review's result

- The header of A-014 says "Each item is a proved theorem (`[LEAN]`)" and "the observations … are checked in reviews R2 and R3". The second clause was written before the reviews.
- My verdicts on the rows in my scope:

| Row | Verdict |
|---|---|
| (2.7) holds with `2α/(1−α)` | **Confirmed.** `‖J_μ̄ − J*‖ ≤ ‖J_μ̄ − T J̃‖ + ‖T J̃ − J*‖`, then (2.5) and the second bound of Prop. 2.1.1(d). The uncommitted theorem `norm_Jμ_sub_Jstar_le_of_greedy''` compiles, axioms clean. Consistent with Example 2.2.1, where `‖T J̃ − J̃‖ = (1+α)ε` |
| `δ, ε ≥ 0` follow from the hypotheses | **Confirmed** (norms are nonnegative). ADP3 p. 67 has "`δ` a given positive scalar", p. 68 and p. 73 "some scalar(s)" |
| Example 1.2.2: "only the averaged form `Σ_y p_xy(u)·abs(g(x,u,y)) ≤ B` is used" | **Not `[LEAN]`.** `FiniteMDP.g_bdd` is the pointwise bound and `abs_H_le` uses it pointwise. The remark is true mathematically but no theorem states it. Label it `[PROOF-DRAFT]` or prove it |
| Example 2.2.1: `ε ≥ 0` suffices | **Confirmed**, with Finding 8 |
| LQ completion of squares: symmetry and invertibility needed, nothing else | **Confirmed.** Invertibility cannot be dropped [LEAN-scratch, Appendix A.1, F] |
| LQ Lyapunov test: `P ⪰ 0` suffices | **Confirmed** by reading the statement and proof outline |

### 14. `minor` — `CLAIMS.md` P-4 "(now `[LEAN]`, see L-17)"

L-17 covers `t = 4` and uniqueness among PSD solutions (`RegionExample.Kstar_unique`). P-4 also claims that `K*` is "the only symmetric Riccati solution" and the family `t ≥ 3`. Those two parts are not in Lean. By hand they are right [PROOF-DRAFT]: for any `K = [[a,b],[b′,c]]`, `F(K) = [[1,0],[0, 1 + a − b b′/(1+c)]]` when `1 + c ≠ 0`, and `[[1,0],[0,1+a]]` with Mathlib's inverse when `1 + c = 0`; the only fixed point is `diag(1,2)`. Say which parts of P-4 remain `[PROOF-DRAFT]`.

### 15. `note` — C7: the rate on p. 75 is the one-step inequality

`policyIteration_norm_sub_Jstar_le` (`α^k`) cites p. 75. Page 75 prints `‖J_{μ^{k+1}} − J*‖ ≤ α‖J_{μ^k} − J*‖`. The `α^k` form follows from it, and independently from `J_{μ^k} ≤ T^k J_{μ^0}` (p. 72), which is how the Lean proof goes. The one-step form is in the library only as `approxPI_step` with `δ = ε = 0`. A two-line corollary would make the citation exact. `DEFINITIONS.md` C7 ("also stated on p. 75") has the same imprecision.

### 16. `note` — P0 Finding 2, fix (i), is not in the library

The P0 review asked "in the spirit of D8" for the junk-free form `∀ η > 0, ∀ᶠ N, J*(x) − η ≤ (T_{μ₀}⋯T_{μ_{N−1}} J̄)(x)`. The `EReal` statement `Jstar_le_JπE` is itself junk-free, so nothing is wrong. The real-valued form is four lines [LEAN-scratch, Appendix A.1, D].

### 17. `note` — Prop. 2.1.3 can be stated as one equivalence

`Tμ_le_Tμ_add` (bundled `WBdd`) and `of_one_sided` (raw functions with `IsWBdd`) fit together: `R2.prop213_iff` [LEAN-scratch, Appendix A.1, A] proves, under `α ∈ [0,1)`, `T_μ B(X) ⊂ B(X)` and real-valuedness of `T J` on `B(X)`: `(M.Contractive v α ∧ M.MonotoneOn (WBddSet v)) ↔ (2.2)`. On minimality of the hypotheses of `of_one_sided` [PROOF-DRAFT]: `hTμ` is needed (`H = x + αJ(x)` on `ℕ`, checked by hand); `hbdd` is needed (`H = −u + αJ(x)`, `U = ℕ`); `hα1` is the book's; `hα0` follows from (2.2) when `X ≠ ∅` and is harmless. "`T` maps `B(X)` into `B(X)`" is correctly not a hypothesis.

### 18. `note` — The `limsup` statements are honest; the library does not export the boundedness

`approxVI_limsup_le`, `approxVI_policy_limsup_le`, `approxPI_limsup_le` use `Filter.limsup` in `ℝ`. The sequences are norms, hence bounded below, and bounded above by the explicit bounds. `R2.approxVI_isBounded`, `R2.approxPI_isBounded : IsBoundedUnder (· ≤ ·) atTop …` [LEAN-scratch, Appendix A.1, B]. A reader of the `limsup` theorem alone cannot see this (a junk `limsup` would be `0 ≤ c`); the "eventually" forms next to each one carry the content. Adding the two boundedness lemmas would close the gap.

### 19. `note` — What the instance and the LQ files do not formalize

- `FiniteMDP` is the abstract model of Example 1.2.2: `H`, `T_μ`, `T`, and `J_μ`, `J*` as fixed points. That `(T_{μ₀}⋯T_{μ_{N−1}} J̄)(x)` is an expected discounted cost (ADP3 p. 11) is not formalized; there is no probability space. The docstring of `FiniteMDP.Jstar` says "defined by the abstract theory", which is accurate. `README.md` could say it.
- The LQ files are matrix algebra. `policyOp` is defined on matrices; no theorem links it to `Model.Tμ` of a model with `H(x,u,J) = xᵀQx + uᵀRu + J(Ax+Bu)`. "`F(K) = min_L T_L K`" is a minimum over linear gains in the Loewner order. The docstrings say this.
- The scalar claim in `README.md` ("although it does in the scalar case") has no label in `CLAIMS.md`. It is true [PROOF-DRAFT]: the closed loop is `ar/(r + b²K)`, stable iff `r + b²K > |a| r`, which is monotone in `K`, and it holds at a PSD solution `K*` by `IsRiccatiSolution.schurStable_closedLoop_gain`.

### 20. `note` — Smaller points

- `exists_isPolicyIteration` assumes attainment for every `J ∈ B(X)`; the book needs it only at the `J_{μ^k}`. Auxiliary; harmless.
- `LQ/Region.lean`: "LAZ p. 98 poses the matrix case as an open question". The passage (text extraction, not the rendered page) asks for "the multidimensional analogs of the intervals I–IV" of the truncated-rollout analysis and adds "it seems that the preceding discussion should generalize broadly". Quote it.
- The working-tree `README.md` now lists `Basic/Order.lean`, `Semicontractive/Regular.lean`, `Noncontractive/Assumptions.lean` and `paper/` as contents while its status box says "Everything on `main` is machine-checked". At my last check these files were untracked.
- `.lake/build` holds a stale `AbstractDP/EscapeTest.olean` with no source file. Untracked; harmless.

---

## Statement fidelity table

Verdicts: **F** = faithful (same conclusion; hypotheses are the book's, or weaker only in the three ways that hold throughout and are logged as A-002 – A-004: `α ∈ [0,1)` instead of `(0,1)`; monotonicity only on `B(X)`; real-valuedness of `T J` only on `B(X)`). **S** = stronger in a further, specific way. **W** = weaker than, or different from, the printed statement. **NIS** = not in the source as a statement (auxiliary, or classical); for these I checked correctness, not fidelity. No row is **WRONG**. "mon." = monotonicity on `B(X)` assumed.

### `Contractive/Bellman.lean` (42 public theorems)

| Declaration | Source (ADP3, printed page) | Verdict | Note |
|---|---|---|---|
| `coe_iterate_Tμ` | — | NIS | |
| `tendsto_iterate_Tμ` | Prop. 2.1.1(b), p. 56 | F | contraction only, as in the book |
| `norm_iterate_Tμ_sub_Jμ_le` | p. 66 | F | |
| `tendsto_Tπ_stationary` | p. 58 | F | pointwise limit |
| `JπE_stationary` | p. 58 | F | `EReal` |
| `tendsto_iterate_T` | Prop. 2.1.1(b), p. 56 | F | |
| `norm_iterate_T_sub_Jstar_le` | p. 66 | F | |
| `Tμ_mono`, `T_mono`, `iterate_Tμ_mono`, `iterate_T_mono` (4) | p. 55, first display | NIS | restricted to `B(X)`; the book's line is on `R(X)` without the contraction |
| `Jμ_le_of_Tμ_le`, `le_Jμ_of_le_Tμ`, `Jstar_le_of_T_le`, `le_Jstar_of_le_T` (4) | Prop. 2.1.4 with `c = 0` | NIS | mon. |
| `abs_Tπ_sub_Tπ_le` | p. 58, second display | F | pointwise form of the norm inequality; `N` maps for the book's `k+1` |
| `iterate_T_apply_le_Tπ` | p. 58, bracket | F | mon. |
| `Jstar_le_Jμ` | Prop. 2.1.2, proof, p. 57 | F | mon., as in the book |
| `exists_norm_Jμ_sub_Jstar_le` | remark after Prop. 2.1.1, p. 56 | F | contraction only, as in the remark |
| `exists_Jμ_le_Jstar_add` | Prop. 2.1.2, eq. (2.1), p. 57 | **W** | `+ ε v(x)` for the printed `+ ε`. Deliberate (A-001). Equal for `v ≡ 1`; weaker when `inf v > 0`; neither implies the other in general. The printed form is false for unbounded `v` (re-checked by hand: `J_μ(x) = (3/2)^x μ(0)`) |
| `isGLB_Jμ` | Prop. 2.1.2, p. 57 | F | |
| `Jstar_apply_eq_iInf_Jμ` | Prop. 2.1.2, p. 57 | F | real `⨅`; genuine (nonempty, bounded below by `J*(x)`) |
| `JπE_eq_of_isWBdd` | p. 58 | F | hypothesis `hC` enters through `include hC` (Finding 4) |
| `Jstar_le_JπE` | p. 58 | F | mon. |
| `Jstar_eq_JoptE` | p. 58 | F | for every `J̄ ∈ B(X)`, every `x`; `limsup` and `⨅` in `EReal`; no junk value; mon. as in the book |
| `Tμ_Jstar_eq_T_Jstar_iff` | Prop. 2.1.1(c), p. 56 | F | |
| `exists_optimal_iff_attained` | p. 56 | F | |
| `exists_optimal_of_finite` | p. 56 | F | |
| `norm_Jstar_sub_le`, `norm_Jstar_sub_T_le` | Prop. 2.1.1(d), p. 56 | F | `1/(1−α)`, `α/(1−α)` |
| `norm_Jμ_sub_le`, `norm_Jμ_sub_Tμ_le` | Prop. 2.1.1(e), p. 56 | F | |
| `H_le_H_add_of_le` | eq. (2.3), p. 59 | F | mon. |
| `Tμ_le_Tμ_add` | Prop. 2.1.3 "only if", eq. (2.2), p. 59 | F | proof avoids `‖v‖ = 1`, so no `X ≠ ∅` |
| `T_le_T_add` | proof of Prop. 2.1.4, p. 60 | F | |
| `of_one_sided` | Prop. 2.1.3 "if", p. 59 | **W** | Deliberate (A-005): extra hypotheses `T_μ B(X) ⊂ B(X)`, `T J` real-valued; conclusion monotone on `B(X)` only. Faithful converse of `Tμ_le_Tμ_add` (Finding 17) |
| `Jstar_le_add_of_T_le`, `le_Jstar_add_of_le_T` | Prop. 2.1.4(a), p. 60 | F | `c/(1−α)` |
| `Jμ_le_add_of_Tμ_le`, `le_Jμ_add_of_le_Tμ` | Prop. 2.1.4(b), p. 60 | F | |
| `Jstar_le_iterate_T_add`, `iterate_T_le_Jstar_add` | Prop. 2.1.4(c), p. 60 | F | `α^k c/(1−α)` |

### `Contractive/Lookahead.lean` (5 public theorems at `7a9d8bc`; 1 more in the working tree)

| Declaration | Source | Verdict | Note |
|---|---|---|---|
| `norm_Jμ_sub_T_le_of_greedy` | Prop. 2.2.1, (2.5), p. 61 | F | no monotonicity, as in the book |
| `norm_Jμ_sub_Jstar_le_of_greedy` | (2.6), p. 61 | F | `2α/(1−α)` |
| `norm_Jμ_sub_Jstar_le_of_greedy'` | (2.7), p. 61 | F | `2/(1−α)` |
| `norm_Jμ_sub_Jstar_le_of_approx_greedy` | first display of p. 69 | F | |
| `exists_forall_greedy_optimal` | Prop. 2.3.1, p. 67 | F | `∃ k̄ ∀ k ≥ k̄ ∀ μ*`; `[Finite M.Policy]` |
| `norm_Jμ_sub_Jstar_le_of_greedy''` (uncommitted) | — | NIS | sharper than (2.7) by the factor `α`; correct (Finding 13) |

### `Contractive/PI.lean` (1 definition, 9 public theorems)

| Declaration | Source | Verdict | Note |
|---|---|---|---|
| `IsPolicyIteration` | p. 70 | F | `T_{μ^{k+1}} J_{μ^k} = T J_{μ^k}` for all `k` |
| `exists_isPolicyIteration` | — | NIS | Finding 20 |
| `T_Jμ_le` | p. 70, proof | F | |
| `policyIteration_Jμ_succ_le_T` | (2.22), p. 72 | F | mon. |
| `policyIteration_antitone` | Prop. 2.4.1, p. 70 | F | |
| `policyIteration_Jμ_succ_eq_iff` | Prop. 2.4.1, p. 70 | F | equality iff `J_{μ^k} = J*` |
| `policyIteration_Jμ_le_iterate_T` | p. 72 | F | |
| `policyIteration_norm_sub_Jstar_le` | pp. 72, 75 | F | consequence; Finding 15 |
| `policyIteration_tendsto` | Prop. 2.4.1, p. 70 | F | norm convergence |
| `policyIteration_exists_optimal` | Prop. 2.4.1, p. 70 | F | `[Finite M.Policy]` |

### `Contractive/Approx.lean` (11 public theorems)

| Declaration | Source | Verdict | Note |
|---|---|---|---|
| `approxVI_norm_sub_iterate_le` | (2.21), p. 68 | F | hypothesis (2.17) with `J (k+1)`, `J k` |
| `approxVI_norm_sub_Jstar_le` | proof of (2.19) | S | explicit bound for every `k` |
| `approxVI_eventually_le` | (2.19) | F | junk-free form |
| `approxVI_limsup_le` | (2.19), p. 68 | F | uses (2.17) only; Finding 18 |
| `approxVI_policy_norm_le` | proof of (2.20), p. 69 | S | explicit bound |
| `approxVI_policy_eventually_le` | (2.20) | F | hypothesis (2.18) with `μ k`, `J k` |
| `approxVI_policy_limsup_le` | (2.20), p. 68 | F | `ε/(1−α) + 2αδ/(1−α)²`; no monotonicity, as in the book |
| `approxPI_step` | Prop. 2.4.4, (2.25), p. 74 | F | mon., as in the book |
| `approxPI_norm_le` | proof of Prop. 2.4.3, p. 75 | S | explicit bound; hypothesis (2.23) with `μ (k+1)`, `J k` |
| `approxPI_eventually_le` | (2.24) | F | |
| `approxPI_limsup_le` | Prop. 2.4.3, (2.24), p. 73 | F | `(ε + 2αδ)/(1−α)²` |

### `Instances/FiniteMDP.lean` (headline declarations)

| Declaration | Source | Verdict | Note |
|---|---|---|---|
| `FiniteMDP`, `toModel` | Example 1.2.2, p. 12 | F | `H = Σ_y p_xy(u)(g(x,u,y) + αJ(y))`; cost bounded in absolute value by `B`; hypotheses only for `u ∈ U(x)` |
| `ofFintype` | p. 12: "or more simply, when `U` is a finite set" | F | |
| `monotone` | p. 12 | F | on all of `R(X)` |
| `contractive` | p. 12 | F | `v ≡ 1`, modulus `α` |
| `bddBelow_H_all` | footnote ‡, p. 5 | F | for every real-valued `J` |
| `bellman` | p. 12; Prop. 2.1.1(a) | F | real `⨅`, genuine; Finding 19 |
| `eq_Jstar_of_bellman` | Prop. 2.1.1(a) | F | among all real vectors |
| `exists_optimal_policy` | p. 56 | F | |
| `Tμ_eq`, `Jμ_eq_matrix`, `one_sub_smul_Pμ_mulVec_Jμ` | — | NIS | standard matrix form |
| `LookaheadTight.mdp` | Example 2.2.1, pp. 62–63 | F | book's state 1 = `0`, state 2 = `1`; both controls admissible at the absorbing state with the same effect — same `T`, `T_μ` as the book's single decision |
| `LookaheadTight.Jstar_eq_zero` | p. 63 | F | needs `ε ≥ 0` |
| `LookaheadTight.Tμ_stay_Jt` | p. 63: `2αε + αJ̃(1) = αε = 0 + αJ̃(2)` | F | holds for every real `ε` |
| `LookaheadTight.norm_Jt_sub_Jstar` | p. 63 | F | |
| `LookaheadTight.Jμ_stay_zero`, `norm_Jμ_stay_sub_Jstar_eq` | p. 63 | F | `2αε/(1−α)` |
| `LookaheadTight.norm_Jμ_stay_sub_Jstar` | p. 63: "(2.6) holds with equality" | F | Finding 8 |

### `LQ/` (headline declarations)

No printed source states these results in matrix form; the source for the formulas is the brief and `AGENTS.md` §3.5, and LAZ (2.15) for `F` (found in the text extraction). "Correct" = re-derived by hand.

| Declaration | Verdict | Note |
|---|---|---|
| `closedLoop`, `S`, `gain`, `riccati`, `policyOp` | F | `A + BL`; `R + BᵀKB`; `−(R+BᵀKB)⁻¹BᵀKA`; `Q + AᵀKA − AᵀKB(R+BᵀKB)⁻¹BᵀKA`; `Q + LᵀRL + (A+BL)ᵀK(A+BL)` |
| `policyOp_eq_riccati_add` | NIS, correct | by hand: `T_L K = Q + AᵀKA + LᵀSL + AᵀKBL + LᵀBᵀKA`, `SL⁺ = −BᵀKA`, `L⁺ᵀS = −AᵀKB`. Both hypotheses are needed |
| `policyOp_gain`, `isLeast_riccati` | NIS, correct | minimum over linear gains, Loewner order |
| `riccati_mono` | NIS, correct | on the PSD cone |
| `schurStable_of_lyapunov` | S | relative to "⇐" of LQ0 in `AGENTS.md`: `P ⪰ 0` instead of `P ≻ 0` |
| `schurStable_closedLoop_gain_of_riccati_le` | NIS, correct | `K ⪰ 0` is needed (Finding 1) |
| `IsRiccatiSolution.schurStable_closedLoop_gain` | NIS, correct | |
| `IsRiccatiSolution.eq_of_posSemidef` | NIS, correct | at most one; Finding 7 |
| `stabilityRegion` | F | LQ7 of `AGENTS.md` |
| `RegionExample.*` | NIS, correct | by hand: `S(K*) = 3`, `BᵀK*A = 0`, `F(K*) = I + diag(0,1) = K*`; `K − K* = 4(2,1)(2,1)ᵀ`; `S(K) = 7`, `BᵀKA = (0,8)`, `L⁺(K) = (0,−8/7)`, closed loop `[[0,1],[0,−8/7]]`; `F(K) = diag(1, 62/7)` |
| `not_forall_ge_Kstar_stabilizing` | NIS, correct | `K ⪰ K* ⪰ 0`, so `R + BᵀKB` is invertible: no junk value |
| `exists_stabilityRegion_not_isUpperSet` | NIS, correct | the failure is instability, not loss of `K ⪰ 0` |

**Counts.** The four `Contractive/` files are counted per declaration (68 at `7a9d8bc`, 69 with the uncommitted theorem): F 53 · S 3 · W 2 · WRONG 0 · NIS 11. `FiniteMDP.lean` and `LQ/` are counted per table row (27 rows): F 16 · S 1 · W 0 · WRONG 0 · NIS 10. **Total: F 69 · S 4 · W 2 (both deliberate and documented) · WRONG 0 · NIS 21.**

---

## Checks performed that found nothing

- **Pages against Lean, four `Contractive/` files.** Assumptions 2.1.1, 2.1.2; Props. 2.1.1(a)–(e), 2.1.2, 2.1.3, 2.1.4(a)–(c); p. 58 (definition of `J_π`, independence of `J̄`, `J* = inf_π J_π`); p. 66 (rates); Prop. 2.2.1 with (2.5)–(2.8); Prop. 2.3.1; (2.17)–(2.21), Prop. 2.3.2 and the first display of p. 69; the PI box and Prop. 2.4.1 with (2.22); (2.23)–(2.28), Props. 2.4.3, 2.4.4. Constants, indices (`μ k` in (2.18), `μ (k+1)` in (2.23)), quantifier order, and the split between "contraction only" and "monotonicity and contraction" agree with the book.
- **`Tπ`.** `Tπ π N J = T_{μ₀}(⋯T_{μ_{N−1}} J)`; the shift against the book's `T_{μ₀}⋯T_{μ_k}` does not change a `limsup`.
- **Misprint on p. 75** (`(ε + αδ)e` for `(ε + 2αδ)v`): confirmed by the algebra of (2.26)–(2.28).
- **Non-vacuity.** Exact value iteration satisfies (2.17) with `δ = 0`; a PI sequence satisfies (2.23) with `δ = ε = 0` [LEAN-scratch]. `Contractive` and `IsPolicyIteration` are inhabited (`FiniteMDP.contractive`, `FiniteMDP.exists_policyIteration`). A PSD Riccati solution exists for `RegionExample.P`.
- **Junk values.** Real infima: `M.T` on `B(X)` (`bddBelow_H`), `Jstar_apply_eq_iInf_Jμ`, `FiniteMDP.bellman` are over nonempty sets bounded below. `limsup`: Finding 18. Matrix inverse: every LQ theorem whose conclusion involves `gain` or `riccati` assumes `IsUnit (P.S K)` or `K ⪰ 0`; `S_inv_isSymm`, `gain_transpose`, `riccati_isSymm` hold for the junk inverse too and say so. `(0 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 0` confirmed.
- **Order on matrices.** In the LQ files `A ≤ B ↔ (B − A).PosSemidef` (`Matrix.le_iff`), and `PosSemidef` includes symmetry.
- **`docs/BOOK_MAP.md`.** 56 names checked with `#check` in one scratch file; all exist with the described statements. Every other name of the Layer C, IM1 and LQ rows I saw in the source files.
- **`CLAIMS.md` L-7 … L-17.** Each claim is what the cited theorems prove, with the exceptions in Findings 7 and 8. "30 theorems" in L-7 counts the results tagged C2–C5; the file has 42 public theorems.
- **`README.md` code blocks.** Both examples compile verbatim. "Five fields" and "200 lines" are right.
- **`docs/METHOD.md` §7.** Items 1–4, 6, 7, 9 agree with `AI_LOG.md` and the P0 review; in particular §7.7 (the P0 review had exactly one blocking finding, and it was that one). Item 8: Finding 5.
- **Axioms.** `#print axioms` of 18 declarations of my choice across the eight files: `propext`, `Classical.choice`, `Quot.sound` only. My own walk over every constant of the 12 modules `Basic.Model`, `Contractive.{Space, Assumption, Bellman, Lookahead, PI, Approx}`, `Instances.FiniteMDP`, `LQ.{Basic, Stability, Region}`, `Counterexamples.Prop212` (615 constants in the built library): 0 other axioms.
- **Forbidden tokens.** `grep` for `sorry`, `admit`, `stop`, `native_decide`, `decide +native`, `axiom`, `maxHeartbeats`, `unsafe`, `implemented_by`, `extern`, `set_option`, `attribute`, `local instance`, `notation`, `macro` in the eight new Lean files: no hit in code.
- **Linter.** `lake env lean` on each of `Bellman`, `Lookahead`, `PI`, `Approx`, `FiniteMDP`, `LQ/Basic`, `LQ/Stability`, `LQ/Region`, and on `Model`, `Space`, `Assumption`, `Prop212`: exit code 0, no output, so no unused variable. (A scratch theorem with an unused hypothesis did produce the warning.)
- **Docstrings.** Every declaration of the eight new files has one.
- **Suspiciously easy statements.** None found. Hypotheses that look optional are not: `K ⪰ 0` (Finding 1), invertibility in the completion of squares (Appendix A.1, F), `ε ≥ 0` for `J* = 0` in Example 2.2.1, monotonicity in both directions of `policyIteration_Jμ_succ_eq_iff`.
- **Committed root file.** `lean/AbstractDP.lean` at `7a9d8bc` imports only tracked modules.

## Not reviewed

- `Basic/Order.lean`, `Semicontractive/`, `Noncontractive/`; `CLAIMS.md` L-18 … L-21; the rows of A-014 about Chapters 3–4 (excluded by the brief).
- `Contractive/Space.lean`, `Contractive/Assumption.lean`, `Basic/Model.lean`, `Counterexamples/Prop212.lean`, `Inventory.lean`, beyond what the checks above needed (covered by the P0 review at an earlier commit); `CLAIMS.md` L-1 … L-6.
- Findings A-007, A-008, A-009 on the page. I relied on the P0 review for the mathematics and compared only the wording of `README.md` with it.
- `paper/abstractdp.tex` and its PDF (created during the review; scanned for six phrases only). `DESIGN.md`, `LITERATURE.md` beyond §9, `MATHLIB_INVENTORY.md`, `templates/`, `CONTRIBUTING.md` beyond a reading, `definitions/N.md`, `definitions/SC.md`, `definitions/LQ.md` beyond the sections "LQ0–LQ7 — source status" and finding 1.
- Every external claim about other libraries (no web access), and the state of the GitHub repository and its CI.
- `scripts/hygiene.sh`, `scripts/hygiene.py`, `scripts/Axioms.lean`: not run, by instruction. The figure "617 constants" is from `AXIOMS.txt` at `7a9d8bc`.
- Source citations in the LQ docstrings other than LAZ (2.15) and LAZ p. 98 (DP87, ROL20, RLC2, NM22, DPOC2), and those two only in the text extraction.
- Whether the tree of `7a9d8bc` equals that of `2b798b4` apart from `STATUS.md` and `DECISIONS.md`.
- Whether the statements were written before the proofs (Finding 4).
- My hand arguments (Findings 14, 17, 19) have not been checked by anyone else.

---

## Appendix — Reviewer's Lean sources

Compiled with `lake env lean <file>` from `lean/` against the library as built on 2026-12-27. `#print axioms` of every theorem below: `[propext, Classical.choice, Quot.sound]`.

### A.1 Probes

```lean
import AbstractDP
open AbstractDP AbstractDP.Model Filter Topology

namespace R2

variable {X U : Type*} {M : Model X U ℝ} {v : Weight X} {α : ℝ}

/-! A. Prop. 2.1.3 as one equivalence -/
theorem prop213_iff (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hTμ : ∀ (μ : M.Policy) {J : X → ℝ}, IsWBdd v J → IsWBdd v (M.Tμ μ J))
    (hbdd : ∀ {J : X → ℝ}, IsWBdd v J →
      ∀ x, BddBelow (Set.range fun u : M.ctrl x => M.H x u J)) :
    (M.Contractive v α ∧ M.MonotoneOn (WBddSet v)) ↔
      (∀ (μ : M.Policy) (J J' : X → ℝ) (c : ℝ), IsWBdd v J → IsWBdd v J' → 0 ≤ c →
        (∀ x, J x ≤ J' x + c * v x) → ∀ x, M.Tμ μ J x ≤ M.Tμ μ J' x + α * c * v x) := by
  constructor
  · rintro ⟨hC, hM⟩ μ J J' c hJ hJ' hc h x
    have := hC.Tμ_le_Tμ_add hM μ (J := ⟨J, hJ⟩) (J' := ⟨J', hJ'⟩) hc (fun y => h y)
    exact this x
  · exact fun h22 => Model.Contractive.of_one_sided hα0 hα1 hTμ hbdd h22

section
variable (hC : M.Contractive v α) {δ ε : ℝ} {J : ℕ → WBdd v} {μ : ℕ → M.Policy}

/-! B. The sequences under the `limsup`s are bounded -/
theorem approxVI_isBounded (hJ : ∀ k, ‖J (k + 1) - hC.T (J k)‖ ≤ δ) :
    IsBoundedUnder (· ≤ ·) atTop (fun k => ‖J k - hC.Jstar‖) := by
  refine isBoundedUnder_of ⟨‖J 0 - hC.Jstar‖ + δ / (1 - α), fun k => ?_⟩
  have h := hC.approxVI_norm_sub_Jstar_le hJ k
  have h1 : α ^ k * ‖J 0 - hC.Jstar‖ ≤ ‖J 0 - hC.Jstar‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hC.α_nonneg hC.α_lt_one.le)
  linarith

theorem approxPI_isBounded (hM : M.MonotoneOn (WBddSet v))
    (h1 : ∀ k, ‖J k - hC.Jμ (μ k)‖ ≤ δ)
    (h2 : ∀ k, ‖hC.Tμ (μ (k + 1)) (J k) - hC.T (J k)‖ ≤ ε) :
    IsBoundedUnder (· ≤ ·) atTop (fun k => ‖hC.Jμ (μ k) - hC.Jstar‖) := by
  refine isBoundedUnder_of
    ⟨‖hC.Jμ (μ 0) - hC.Jstar‖ + (ε + 2 * α * δ) / (1 - α) ^ 2, fun k => ?_⟩
  have h := hC.approxPI_norm_le hM h1 h2 k
  have h1' : α ^ k * ‖hC.Jμ (μ 0) - hC.Jstar‖ ≤ ‖hC.Jμ (μ 0) - hC.Jstar‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hC.α_nonneg hC.α_lt_one.le)
  linarith

/-! C. (2.17) and (2.23) are satisfiable -/
example (J₀ : WBdd v) :
    ∀ k, ‖(fun k => hC.T^[k] J₀) (k + 1) - hC.T ((fun k => hC.T^[k] J₀) k)‖ ≤ 0 := by
  intro k
  simp [Function.iterate_succ_apply']

example {μ : ℕ → M.Policy} (hPI : hC.IsPolicyIteration μ) :
    (∀ k, ‖hC.Jμ (μ k) - hC.Jμ (μ k)‖ ≤ 0) ∧
      (∀ k, ‖hC.Tμ (μ (k + 1)) (hC.Jμ (μ k)) - hC.T (hC.Jμ (μ k))‖ ≤ 0) :=
  ⟨fun k => by simp, fun k => by rw [hPI k]; simp⟩

/-! D. Junk-free real form of `J* ≤ J_π` (P0 Finding 2, fix (i)) -/
theorem eventually_Jstar_sub_le_Tπ (hM : M.MonotoneOn (WBddSet v)) (Jbar : WBdd v)
    (π : M.NSPolicy) (x : X) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, hC.Jstar x - η ≤ M.Tπ π N Jbar x := by
  have h := WBdd.tendsto_apply (hC.tendsto_iterate_T Jbar) x
  filter_upwards [h.eventually_const_lt (sub_lt_self (hC.Jstar x) hη)] with N hN
  exact hN.le.trans (hC.iterate_T_apply_le_Tπ hM π N Jbar x)
end

/-! E. Example 2.2.1 at `α = 1/2`, `ε = 1`: both sides are 2; at `ε = 0`: `0 = 0` -/
example :
    ‖(LookaheadTight.mdp (1/2) 1 (by norm_num) (by norm_num)).Jμ
        (LookaheadTight.stay (by norm_num) (by norm_num)) -
      (LookaheadTight.mdp (1/2) 1 (by norm_num) (by norm_num)).Jstar‖ = 2 := by
  rw [LookaheadTight.norm_Jμ_stay_sub_Jstar_eq _ _ (by norm_num)]
  norm_num

example (hα0 : (0:ℝ) ≤ α) (hα1 : α < 1) :
    ‖(LookaheadTight.mdp α 0 hα0 hα1).Jμ (LookaheadTight.stay hα0 hα1) -
      (LookaheadTight.mdp α 0 hα0 hα1).Jstar‖ = 0 := by
  rw [LookaheadTight.norm_Jμ_stay_sub_Jstar_eq hα0 hα1 le_rfl]; simp

/-! F. Completion of squares fails when `R + BᵀKB` is singular (`A = B = Q = R = 1`, `K = −1`) -/
open Matrix in
example : (0 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = 0 := by simp

def Pjunk : LQ.Data 1 1 where
  A := 1
  B := 1
  Q := 1
  R := 1
  hQ := Matrix.PosDef.one
  hR := Matrix.PosDef.one

open Matrix in
theorem S_junk : Pjunk.S (-1) = 0 := by
  ext i j; simp [LQ.Data.S, Pjunk]

open Matrix in
theorem completion_fails_without_invertibility :
    Pjunk.policyOp 1 (-1) ≠ Pjunk.riccati (-1) + (1 - Pjunk.gain (-1))ᵀ * Pjunk.S (-1) *
      (1 - Pjunk.gain (-1)) := by
  intro h
  simp only [LQ.Data.policyOp, LQ.Data.riccati, LQ.Data.gain, LQ.Data.closedLoop, S_junk] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [Pjunk, Matrix.mul_apply] at h00
  norm_num at h00

/-! G. No PSD Riccati solution for `A = 2`, `B = 0`, `Q = R = 1` -/
open Matrix in
def Pnostab : LQ.Data 1 1 where
  A := !![2]
  B := 0
  Q := 1
  R := 1
  hQ := Matrix.PosDef.one
  hR := Matrix.PosDef.one

open Matrix in
theorem no_psd_riccati_solution :
    ¬ ∃ K : Matrix (Fin 1) (Fin 1) ℝ, K.PosSemidef ∧ Pnostab.IsRiccatiSolution K := by
  rintro ⟨K, hK, h⟩
  have h00 := congrFun (congrFun h 0) 0
  have hpos : 0 ≤ K 0 0 := hK.diag_nonneg
  simp [LQ.Data.riccati, LQ.Data.S, Pnostab, Matrix.mul_apply] at h00
  nlinarith

end R2
```

### A.2 `F(K) ⪯ K` is not sufficient without `K ⪰ 0`

```lean
import AbstractDP
open AbstractDP Filter Topology Matrix
open scoped MatrixOrder

namespace R2

def Pscal : LQ.Data 1 1 where
  A := !![10]
  B := !![1]
  Q := 1
  R := 1
  hQ := Matrix.PosDef.one
  hR := Matrix.PosDef.one

noncomputable def Kneg : Matrix (Fin 1) (Fin 1) ℝ := !![-1 / 2]

theorem Bt : Pscal.Bᵀ = !![1] := by
  ext i j; fin_cases i; fin_cases j; rfl

theorem At : Pscal.Aᵀ = !![10] := by
  ext i j; fin_cases i; fin_cases j; rfl

theorem S_Kneg : Pscal.S Kneg = !![1 / 2] := by
  rw [LQ.Data.S, Bt]
  ext i j; fin_cases i; fin_cases j
  simp [Pscal, Kneg]
  norm_num

theorem gain_Kneg : Pscal.gain Kneg = !![10] := by
  rw [LQ.Data.gain, S_Kneg, LQ.RegionExample.inv_fin_one (1 / 2) (by norm_num), Bt]
  ext i j; fin_cases i; fin_cases j
  simp [Pscal, Kneg]
  norm_num

theorem riccati_Kneg : Pscal.riccati Kneg = !![-99] := by
  rw [LQ.Data.riccati, S_Kneg, LQ.RegionExample.inv_fin_one (1 / 2) (by norm_num), Bt, At]
  ext i j; fin_cases i; fin_cases j
  simp [Pscal, Kneg]
  norm_num

theorem riccati_Kneg_le : Pscal.riccati Kneg ≤ Kneg := by
  rw [Matrix.le_iff, riccati_Kneg]
  have e : Kneg - !![-99] = Matrix.diagonal (fun _ : Fin 1 => (197 / 2 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    simp [Kneg]; norm_num
  rw [e]
  exact Matrix.PosSemidef.diagonal fun _ => by norm_num

theorem closedLoop_Kneg : Pscal.closedLoop (Pscal.gain Kneg) = !![20] := by
  rw [gain_Kneg, LQ.Data.closedLoop]
  ext i j; fin_cases i; fin_cases j
  simp [Pscal]
  norm_num

theorem pow_fin_one (a : ℝ) (k : ℕ) :
    ((!![a] : Matrix (Fin 1) (Fin 1) ℝ) ^ k) 0 0 = a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply]; simp [ih, pow_succ]

theorem riccati_le_not_sufficient_without_psd :
    IsUnit (Pscal.S Kneg) ∧ Pscal.riccati Kneg ≤ Kneg ∧
      ¬ LQ.SchurStable (Pscal.closedLoop (Pscal.gain Kneg)) := by
  refine ⟨?_, riccati_Kneg_le, ?_⟩
  · rw [S_Kneg, Matrix.isUnit_iff_isUnit_det]
    simp
  · rw [closedLoop_Kneg]
    refine LQ.not_schurStable_of_one_le_abs_entry 0 0 fun k => ?_
    rw [pow_fin_one, abs_pow]
    exact one_le_pow₀ (by norm_num)

end R2
```
