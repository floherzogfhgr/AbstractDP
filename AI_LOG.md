# AI_LOG.md — Track T1 (`AbstractDP`) — provenance

> Which model or agent produced which idea, construction, proof step or code. Detailed enough to write the AI-disclosure statement of a paper (program rule §4.5).

## Session 1 — 2026-12-27 — Phase P0

**Human input.** The PI's instruction for this session was to read the program file and the T1 track file and to execute T1, with the local Bertsekas library as literature. The PI supplied no mathematical idea, construction or proof step in this session.

**Pre-existing material.** `LITERATURE.md` and `MATHLIB_INVENTORY.md` (both dated 2026-12-17, then named `T1_*.md`) were in the repository before the session. Their authorship is not recorded in the files and is unknown to this log.

**Agents.**

| Role | Agent | What it did |
|---|---|---|
| Builder | Claude Code, model `claude-fable-5-2` (the main session) | Everything not attributed below |
| Transcriber N | sub-agent of the main session (fresh context) | `definitions/N.md` |
| Transcriber SC | sub-agent of the main session (fresh context) | `definitions/SC.md` |
| Transcriber LQ | sub-agent of the main session (fresh context; limited web use for Hewer's theorem) | `definitions/LQ.md` |
| Librarian | sub-agent of the main session (fresh context; web search) | `notes/P0_literature_recheck_2026-12-27.md` |
| Reviewer | sub-agent of the main session (fresh context; did not see the Builder's reasoning) | `REVIEWS/P0_review.md` |

**Provenance of individual items.**

| Item | Produced by | Notes |
|---|---|---|
| Repository skeleton, toolchain pin, `scripts/hygiene.*`, CI workflow | Builder | — |
| `lean/AbstractDP/Basic/Model.lean` (model parametric in the value type) | Builder | Starting point: the illustrative skeleton in AGENTS.md §4.3 |
| `lean/AbstractDP/Contractive/Space.lean` (structure `WBdd`, norm API, completeness proof) | Builder | Proof follows ADP3 App. B.2 (pointwise limits of a Cauchy sequence). The switch from a `Submodule` to a structure was forced by a topology-instance clash found by the compiler |
| `lean/AbstractDP/Contractive/Assumption.lean` (encoding of Assumption 2.1.2, proof of C1) | Builder | Proof of C1 follows ADP3 pp. 8–9 |
| `lean/AbstractDP/Inventory.lean` | Builder | Name list from the pre-existing inventory, extended by the Builder |
| **Finding A-001** (ADP3 eq. (2.1) false for unbounded weights) and its counterexample (`v(x) = 2^x`, `H(x+1,u,J) = (3/2)J(x)`) | Builder | Noticed while writing the Lean statement of Prop. 2.1.2: the proof delivers a weighted bound, the statement an unweighted one. Counterexample constructed and formalized by the Builder |
| **Finding A-005** (Prop. 2.1.3, "if" direction) | Builder | Noticed while encoding "`T J ∈ B(X)`" |
| Misprint p. 75; observation that C6, C10 need no monotonicity | Builder | — |
| **Findings A-007, A-008** (Props. 4.4.4(d), 4.4.3(a)) | Transcriber N (its F4, F5) | Statements re-read on the rendered pages by the Builder; the one-point counterexample for A-007 is the transcriber's, the one for A-008 (`J′ ≡ 1`) is the Builder's simplification of the transcriber's (`J′ ≡ ∞`) |
| Corrected closed form in Example 4.3.3 | Transcriber N (F7) | Recursion re-derived by hand by the Builder |
| **Finding A-009** (Prop. 3.5.4(b)) and the sublinear example | Transcriber SC | Proof gap confirmed on the page by the Builder; example not yet matched to the book's model |
| Finding A-010 and SC findings 3–19 | Transcriber SC | Not re-checked |
| **Refutation of the LQ7 candidate conjecture** (`K_t = K* + t(2,1)(2,1)ᵀ`) | Transcriber LQ | Re-derived by hand and checked in exact arithmetic by the Builder (`py/lq7_counterexample.py`). The Builder had independently expected the conjecture to fail by a "large terminal weight forces a projection" heuristic before the report arrived, but had no example |
| Derivation of LQ4; Lyapunov/eigenvector argument for LQ2; explicit constant for LQ5; matrix Newton identity for LQ6 | Transcriber LQ | Marked `[TRANSCRIBER]` in `definitions/LQ.md`; not re-checked |
| `DEFINITIONS.md` §1–§3, §7; `DESIGN.md`; `ASSUMPTIONS_LOG.md`; `CLAIMS.md`; `DECISIONS.md`; `docs/BOOK_MAP.md` | Builder | — |

**Added after the literature re-check and the P0 review (same session).**

| Item | Produced by | Notes |
|---|---|---|
| **Discovery of the overlapping Lean libraries** (LMLExplore, LeanEconomics/DynamicProgramming, Tau Ceti) and the verdict "partial overlap"; resolution of the open checks of the first survey; the Mathlib facts `gelfandRadius`, `lpBCFₗᵢ`, the `LittleLp` module move | Librarian | Found through the GitHub API, Zulip and roadmap files, **not** through web search engines, which returned none of them. Nothing compiled by the Librarian |
| Independent confirmation of the two decisive files (title and citation of LMLExplore's `DynamicProgramming.lean`; statement of LeanEconomics' `pi_converges`) | a separate page-fetch sub-agent, instructed by the Builder | Verbatim quotes returned; the Builder did not read the files directly |
| Confirmation by compilation that `gelfandRadius` and `lpBCFₗᵢ` exist in the pinned Mathlib | Builder | `Inventory.lean` |
| **Finding A-013** (`J_π` can be `+∞` under the contraction assumption; a real `limsup` makes "`J* = inf_π J_π`" false in Lean) | Builder and Reviewer, independently | The Builder met it while drafting the C3 statements and switched the draft to `EReal`; the Reviewer found it in the committed definitions and machine-checked a counterexample (`REVIEWS/P0_review.md`, Appendix A.2). The one-state example (`H = 1 + u + J/2`) quoted in the documents is the Reviewer's |
| Redundancy of "`T J ∈ B(X)`" in Assumption 2.1.2; Lean proof `isWBdd_T_of_isWBdd_Tμ` | Reviewer | It contradicted a remark the Builder had written in `DEFINITIONS.md`; the Builder checked the argument and adopted the proof |
| Lemmas `bddBelow_H_all`, `Jstar_eq_zero`, `exists_Jμ_lt` for the A-001 counterexample; the point that a counterexample must satisfy the book's hypotheses in full strength, not T1's weaker encoding | Reviewer | Adopted verbatim |
| **Upgrade of A-009**: identification of the sublinear example with ADP3 Example 3.4.2 and check of Assumptions 3.5.1, 3.5.2, 3.5.4 | Reviewer; independently the Builder (reading the example in the book and recomputing the recursion numerically) | Original observation: Transcriber SC |
| Three-line Lyapunov proof of "`F(K) ⪯ K` ⇒ lookahead stabilizing" (`CLAIMS.md` P-8) | Reviewer | The statement and a sketch were already in `definitions/LQ.md` (Transcriber LQ) |
| Scope note on A-001 ((2.1) holds for discounted-MDP-type `H`, e.g. Exercise 2.4) | Reviewer | Not checked by the Builder |
| Discrepancy X-11 (Assumption I part (c) missing in `AGENTS.md`; I1 false without it) | Reviewer | Part (c) itself had been transcribed correctly by Transcriber N |
| Five ways to bypass the first hygiene script; the whole-package axiom audit | Reviewer | The Builder rewrote `scripts/hygiene.py` and `scripts/Axioms.lean` around the Reviewer's prototype and tested all five bypasses |
| Correction of the false justification in `DESIGN.md` §4; wrong severity labels; wrong page reference; `Set.Ici` instance gap; out-of-date reason in D6 | Reviewer (found), Builder (fixed) | — |

**Third part of the session: re-scope and build-out of the machinery.**

*Human input.* The PI accepted option A (re-scope), asked for a public GitHub repository that gives others the basic Lean machinery, confirmed that core results be proved now and that the T2–T4 proposals stay out, authenticated the GitHub CLI, asked for the history to be squashed before publication, asked for a concise paper on what is provided and how to use it, gave the author name for the paper, confirmed decisions D-005, D-022 and D-027, approved the wording of the book findings (D-030), accepted the neutral commit identity (D-031), and made the repository public (D-032). No mathematical input.

| Item | Produced by | Notes |
|---|---|---|
| Statements of C2–C5 (`Bellman.lean`), C6 (`Lookahead.lean`), C7 (`PI.lean`), C8 and C10 (`Approx.lean`) | Builder (main session), from `DEFINITIONS.md` | Written with `sorry` before any proof agent started |
| Proofs of C2–C5 (30 theorems) and the helper lemmas of `Bellman.lean` | proof agent A1 | Statements unchanged (checked by script). Added `include hC` to `JπE_eq_of_isWBdd`, whose statement is false without the contraction assumption |
| Proofs of C6, C7, C8, C10 (25 theorems) | proof agent A2 | Statements unchanged (compared `#check` output before and after). Observed that (2.7) holds with the sharper constant `2α/(1−α)` |
| `Instances/FiniteMDP.lean`: statements and proofs, including the formalization of ADP3 Example 2.2.1 | proof agent A3 | Structure fields specified by the Builder; everything else is the agent's |
| `Basic/Order.lean`, `Semicontractive/Regular.lean`, `Noncontractive/Assumptions.lean`: definitions, statements and proofs | proof agent A4 | **Statements written by the agent itself** from `definitions/SC.md`, `definitions/N.md` and the book; it chose to generalize the value type of `Regular.lean` beyond `EReal` |
| `LQ/Basic.lean`, `LQ/Stability.lean`, `LQ/Region.lean`: definitions, statements and proofs | proof agent A5 | Formulas and the list of targets specified by the Builder; the Lyapunov test, the sufficient condition, uniqueness of the PSD Riccati solution and "not an upper set" are the agent's proofs; the counterexample data come from Transcriber LQ |
| Sharper form of (2.7) as a separate theorem | Builder | After A2's observation |
| Reviews of the new statements: `REVIEWS/R2_statements_review.md` (contractive layer, finite MDP, LQ, documents), `REVIEWS/R3_extended_real_review.md` (order, semicontractive, noncontractive) | two Reviewer agents (fresh contexts) | — |
| `README.md`, `docs/METHOD.md`, `docs/ROADMAP.md`, `templates/track/*`, `CONTRIBUTING.md`, amendments to `AGENTS.md`, `paper/abstractdp.tex` | Builder | — |
| GitHub repository creation, pushes, history squash | Builder, with the PI's credentials on the PI's machine | Commits carry a neutral agent identity; the PI's name and e-mail were not put into commits |

**Tools.** Lean 4.37.1 with Mathlib `v4.37.1` (compiler feedback drove several corrections); `pdftotext` for searching the sources; rendered PDF pages for every transcribed statement; Python `fractions` for the exact LQ check.

**Errors made by AI agents in this session and how they were caught.**
- The first literature survey (2026-12-17, authorship unknown) and web search engines in general missed three public Lean libraries that overlap the target; caught by the Librarian's use of the GitHub API and roadmap files.
- The Builder wrote the stop condition into `LITERATURE.md` but had not yet carried it into `STATUS.md`, `CLAIMS.md` and `DESIGN.md` when the Reviewer read the tree; the Reviewer flagged this as blocking. (The Builder had deferred those edits so as not to change files under review; the effect was a tree in which the most important fact was hard to find.)
- The Builder's justification for proving C1 before the freeze was false; caught by the Reviewer with a three-line Lean test.
- The Builder's remark that "`T J ∈ B(X)`" is independent of the other requirements was false; caught by the Reviewer with a Lean proof.
- The Builder's first definition of `J_π` for real-valued models was junk-prone; caught independently by the Builder and the Reviewer before anything was frozen.
- The Builder's hygiene script could be bypassed in five ways; caught by the Reviewer.
- The Builder labelled A-009 too weakly and attached it to the wrong target (IM2); caught by the Reviewer.
- A transcription agent reported a percentage ("38 %") from a script it did not keep; the Reviewer could not reproduce the number.
- The Builder's draft statement of `JπE_eq_of_isWBdd` lacked the contraction assumption (a section variable that Lean silently did not include) and was false; caught and repaired by proof agent A1 (`DECISIONS.md` D-027).
- The Builder's summaries in `README.md`, `STATUS.md` and `docs/ROADMAP.md` dropped the hypothesis `K ⪰ 0` from "`F(K) ⪯ K` ⇒ stabilizing" — the same kind of slip the audit found in the book; caught by the second Reviewer, who also proved in Lean that the hypothesis is needed.
- The Builder's `README.md` stated novelty relative to other libraries as fact, called the reviews "independent", and `STATUS.md`, `docs/METHOD.md` and the first draft of the paper described the statement-first process as if it had been followed; caught by the second Reviewer.
- The Builder wrote years of birth and death for D. P. Bertsekas into `README.md` from a local, unverified note; removed after the second Reviewer flagged it.
- The Builder's `CLAIMS.md` entries for the semicontractive results dropped two hypotheses that the Lean theorems have (`J*_S ∈ S`; the continuity condition (3.16)), and `ASSUMPTIONS_LOG.md` A-014 labelled three hypothesis reductions `[LEAN]` although no theorem stated them; caught by the third Reviewer, who proved a counterexample for the first and supplied the missing lemmas for the second. (Three reviews in a row found summaries by the Builder that were stronger than the theorems they summarize.)
- Proof agent A4's file header claimed that the definitions assume the order topology; they accept any topology. Caught by the third Reviewer; header corrected.
- The Builder used a Mathlib command name from memory (`assert_exists`) that does not exist in the pinned version; caught by the compiler (DECISIONS D-008).
- The Builder's first design for `B(X)` silently changed the meaning of convergence; caught by the compiler (DECISIONS D-004).
- **After publication (2026-12-27):** the literature survey, the Librarian's re-check and the Builder all missed the classical literature on the Riccati difference equation (1985–1996) and the Riccati development in `google-deepmind/formal-papers` (public since 2026-12-04). As a result `README.md`, `docs/ROADMAP.md` and the paper presented two classical facts about stabilizing terminal costs without attribution, and the track's research item LQ7 tested a conjecture that had been refuted in 1990. Caught by a literature scout working on a later task; the Builder then read the 1985 paper and listed the external files, and corrected the documents (`LITERATURE.md` §10, `DECISIONS.md` D-033). The searches of §9 had been keyed to "abstract dynamic programming" and to Lean libraries, not to the control literature behind the LQ layer.
