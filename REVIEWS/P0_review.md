# P0 review — Track T1 (`AbstractDP`)

| | |
|---|---|
| Date | 2026-12-27 |
| Commit reviewed | `dd40848` (`[T1/P0] Repository skeleton, pinned toolchain, hygiene/CI, transcriptions, design, design-validation Lean`), branch `main` |
| Working tree | At review time two files differed from the commit and were being edited by another process: `LITERATURE.md`, `notes/P0_literature_recheck_2026-12-27.md`. Neither is under review, but see Finding 1 |
| Reviewer | Fresh-context sub-agent (Claude Code, model `claude-fable-5-2`). Wrote none of the reviewed material. No web access used |
| Files changed by this review | Only this file. `scripts/hygiene.sh` was run twice as instructed; it regenerates `AXIOMS.txt`, which stayed byte-identical to the commit |

**Tools.** Rendered PDF pages of ADP3 (PDF pp. 21–28, 70–99, 147–151, 186–201, 253–258, 262–269, 272–275, 280–289, 393–402) and of NDP (PDF pp. 290–291, 297–299); the text extractions for searching only; Lean 4.37.1 + pinned Mathlib through `lake env lean` on scratch files that `import AbstractDP`; `python3` (`fractions`, `numpy`); `scripts/hygiene.sh`, `scripts/hygiene.py`; `git`.

**What I checked.** `DEFINITIONS.md` §0–§3 and §7 entry by entry against the rendered pages, and the summary table of §4; the five findings A-001, A-005, A-007, A-008, A-009 (statement on the page, charitable readings, counterexample by hand against every hypothesis, severity), plus A-006 and A-010 on the page; the four Lean files and `Prop212.lean` (statements, encodings, junk values, own instantiations); `CLAIMS.md` label by label; `DESIGN.md` D1–D17, §4, §8, §9; hygiene scripts, CI file, `AXIOMS.txt`.

**What I did not check** is listed in the last section. In short: `definitions/N.md`, `definitions/SC.md`, `definitions/LQ.md` entry by entry; `LITERATURE.md` and the Librarian's note (their external claims cannot be checked without the web); A-011 and A-012; `MATHLIB_INVENTORY.md`.

Truth labels used in this report: statements marked **[LEAN-scratch]** were compiled by me against the pinned toolchain, with `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound`; the sources are in the Appendix because the scratch directory is not durable. Hand arguments of mine are **[PROOF-DRAFT]**: nobody has reviewed them.

---

## Verdict

**ACCEPT WITH REQUIRED CHANGES.**

The transcription of Layer C is accurate, the Lean code is sound and means what it says, and the four escalated findings survive attack. The required changes are about what the documents omit or overstate, one definition that makes a planned P1 statement false, and a hygiene script that does not enforce what it claims.

Required before the PI signs G0:

1. **(blocking, Finding 1)** Reconcile `STATUS.md`, `CLAIMS.md` (J-1), `README.md`, `DESIGN.md` and `DECISIONS.md` with the Librarian's re-check, which is in the reviewed commit and concludes "PARTIAL OVERLAP (substantial)". The stop-and-report condition of `AGENTS.md` §5 P0 step 2 is not reported anywhere the PI is told to look.
2. **(major, Finding 2)** Change the design of `J_π` / `J* = inf_π J_π` for `V = ℝ` (D12, X-4, `Model.Jπ`, `Model.Jopt`). As designed, the planned statement "`Jopt = Jstar`" (C3, item 4) is false; counterexample machine-checked.
3. **(major, Finding 5)** Upgrade A-009 to `statement-false-as-written` and add it to the escalations; the missing identification with the book's example is done in this report.
4. **(major, Finding 4)** Correct the justification in `DESIGN.md` §4 / D16 / `DECISIONS.md` D-005: it is not true that C2–C10 cannot be stated unless C1 is proved. Ask the PI to acknowledge the deviation as a deviation.
5. **(minor)** Fix the transcription, labelling and design points of Findings 7–15.

Required before P1 starts (statement branches will contain `sorry`, so this becomes live):

6. **(major, Finding 3)** Make the hygiene check fail on what rule 2.3 forbids: five bypasses are demonstrated below. Run the CI workflow at least once.
7. **(minor, Finding 6)** Add two lemmas to `Counterexamples/Prop212.lean` so that the `[LEAN]` label of L-4 covers the book's standing assumption on all of `R(X)`.

---

## Findings

### 1. `blocking` — The stop-and-report condition is recorded in the commit but not reported

- **Location.** `STATUS.md` (escalations, lines 10–20; "Next", lines 41–45); `CLAIMS.md` J-1 (line 43); `README.md`; `DESIGN.md` §6, §8, D6; versus `notes/P0_literature_recheck_2026-12-27.md` at the same commit.
- **What is wrong.** The Librarian's note, as committed in `dd40848`, opens with: "The novelty premise of the 2026-12-17 survey does not hold as written", verdict "PARTIAL OVERLAP (substantial)": three Lean 4 libraries are said to cover "(i) the contractive abstract-DP model in the style of Bertsekas, *Abstract DP* Ch. 2, (ii) the Sargent–Stachurski order-theoretic framework planned as Layer 0, and (iii) discrete-time LQ control including Riccati iteration, the DARE and Hewer's policy iteration". (The uncommitted `LITERATURE.md` §9.3 translates this into target IDs: C1–C5, C7, C9, Layer 0 and LQ0–LQ3 "formalized" elsewhere.) `AGENTS.md` §5 P0 step 2 says: "If an `AbstractDP`-like Lean library exists, stop and report." At the same commit:
  - `STATUS.md` lists four escalations, none of them this one, and puts "P1: statements C1–C8" next.
  - `CLAIMS.md` J-1 still carries `[CONJECTURE]` "No Lean, Isabelle or Coq formalization of Bertsekas-style abstract DP exists" and points to the very note that contradicts it.
  - `LITERATURE.md` at the commit still says "The novelty premise of T1 holds."
  - In the uncommitted working tree, `LITERATURE.md` §9 now says "stop condition triggered … Work on P1 was therefore stopped and the matter is with the PI (see `STATUS.md`)" and "decision D6 is amended accordingly in `DESIGN.md`". Neither `STATUS.md` nor `DESIGN.md` contains such text, in the commit or in the working tree.
- **Evidence.** `git show dd40848:notes/P0_literature_recheck_2026-12-27.md` (lines 9–17); `grep -n "LMLExplore\|LeanEconomics\|Tau Ceti\|stop condition\|overlap" STATUS.md CLAIMS.md DESIGN.md DECISIONS.md README.md` returns nothing.
- **Limits.** I did not verify any external claim of the note: I had no web access, and the note itself says nothing was compiled and that the largest library was not searched. One Mathlib fact it reports I could check offline, and it is correct (Finding 14).
- **Fix.** Before G0: add the stop condition as escalation no. 1 in `STATUS.md` and put P1 on hold pending the PI's scope decision; move J-1 to "Retracted" or narrow it to what the note still supports (semicontractive models, SSP with proper/improper policies, affine monotonic models, approximate PI with its tightness instance, LQ4–LQ8); add a `DECISIONS.md` entry; update `README.md`, `DESIGN.md` §6 (alignment), §8 (Layer 0 is reported to exist elsewhere) and §9 (S-7, S-8 and the LQ targets); remove the two dangling forward references in `LITERATURE.md` §9 or make them true. Given that the first survey missed three public libraries, the PI may want the decisive files read and compiled by a second agent before deciding.

### 2. `major` — `Model.Jπ` and `Model.Jopt` are junk-prone for `V = ℝ`; the planned C3 item 4 is false as designed

- **Location.** `lean/AbstractDP/Basic/Model.lean` lines 104–114; `DESIGN.md` D12 ("Their equality is part of C3") and D8; `DEFINITIONS.md` DEF-1.3, C3 item 4, X-4, CONV-4; `docs/BOOK_MAP.md` row `hC.isGLB_Jπ`.
- **What is wrong.** Under Assumption 2.1.2 the book's `J_π(x) = limsup_k (T_{μ₀}⋯T_{μ_k} J̄)(x)` can be `+∞`, because nothing bounds `‖T_μ 0‖` uniformly in `μ`. The book's claim on p. 58 is unaffected: an infimum ignores `+∞`. In Lean, `Filter.limsup` of a real sequence that is unbounded above is `sInf ∅ = 0`. So `Model.Jπ` can lie strictly below `J*`: the lower-bound half of "`J*` is the infimum of the `J_π`" fails for the real-valued definitions, and with it the equality. D8 treats this problem for `limsup` of norms but not for the pointwise `limsup` in `Jπ`.
- **Evidence [LEAN-scratch] (Appendix A.2).** `X = Unit`, `U(x) = ℕ`, `H(x,u,J) = 1 + u + J(x)/2`, `v ≡ 1`. Proved: `Review2.monotone : M.Monotone`; `Review2.contractive : M.Contractive (Weight.one Unit) (1/2)`; `Jstar_eq : contractive.Jstar () = 2`; for `π = (μ_k ≡ 2^k)`, `Tπ_ge : N ≤ M.Tπ π N 0 ()` and `Jπ_junk : M.Jπ 0 π () = 0`; hence `not_Jstar_le_Jπ : ¬ ∀ π', contractive.Jstar () ≤ M.Jπ 0 π' ()` and `Jopt_ne_Jstar : M.Jopt 0 () ≠ contractive.Jstar ()`. In the book's terms `J_π = +∞` here and `J* = 2 = inf_π J_π`: the book is right, the encoding is wrong.
- **Related.** CONV-4 in `DEFINITIONS.md` says the extended-real conventions are "not used in Ch. 1–2, where everything is real-valued". That is not so: `J_π` may be `+∞` in Ch. 2, and the footnote on p. 11 uses `∞ − ∞ = ∞` for Example 1.2.1.
- **Fix.** For Layer C take the `limsup` in `EReal`: `Jπᴱ x := limsup (fun N => ((M.Tπ π N J̄ x : ℝ) : EReal)) atTop`, and state C3 item 4 as `IsGLB (range fun π => Jπᴱ π x) (hC.Jstar x : EReal)`. In the spirit of D8 also give the junk-free forms: (i) `∀ π x, ∀ η > 0, ∀ᶠ N, hC.Jstar x − η ≤ M.Tπ π N J̄ x`; (ii) `Jμ_eq_Jπ_stationary`; (iii) `isGLB_Jμ`. Rewrite D12 and X-4, correct CONV-4, and note in DEF-1.3 that `J_π` is extended-real-valued.

### 3. `major` — The hygiene check can be bypassed; the CI has never run

- **Location.** `scripts/hygiene.py`, `scripts/hygiene.sh` line 10, `scripts/Axioms.lean`, `.github/workflows/ci.yml`; claims "hygiene: 0 violations" (`STATUS.md`) and "`scripts/hygiene.sh` (local) = `ci.yml` (CI)" (`DESIGN.md` §0).
- **What is wrong.** The code on `main` is clean (see "Checks performed that found nothing"), but the checker would not notice if it were not:
  1. `sorry` enters without the token through `stop` (a core tactic that closes the goal with `sorryAx`).
  2. `native_decide` enters as `decide +native`.
  3. `set_option autoImplicit false in axiom foo : False` is not matched: the `axiom` pattern is anchored at the start of a line.
  4. A character literal `'"'` makes the string stripper swallow everything up to the next `"`, including a literal `sorry`. A raw string `r"\"` does the same (tested separately: `[sorryAx]`, 0 violations).
  5. `set_option maxHeartbeats 00` is accepted by Lean and not matched.
  6. Only `lean/AbstractDP/**/*.lean` is scanned: not the root file `lean/AbstractDP.lean`, not `scripts/Axioms.lean`, not `lakefile.toml` (where `maxHeartbeats = 0` under `[leanOptions]` would be global). This item is from reading the script, not tested.
  7. `lake build` warnings "declaration uses `sorry`" are printed but never fail the script (`… | grep … || true`).
  8. The `#print axioms` list in `scripts/Axioms.lean` is hand-curated (11 declarations). A declaration that is not listed is not checked.
  9. There is no remote (`git remote -v` is empty; D-012), so the workflow has never executed. The acceptance criterion "CI is green" (`AGENTS.md` §5) is met only by its local equivalent.
- **Evidence.** `Escape.lean` (Appendix A.4) compiles with warnings only; `#print axioms` gives `escA: [sorryAx]`, `escB: [propext, escB._native.decide.ax_1_1]`, `escC: [escC]`, `escD: [sorryAx]`; `python3 scripts/hygiene.py <dir with Escape.lean> AXIOMS.txt` prints "0 violation(s)" and exits 0.
- **Fix.** Replace the curated list by an audit of every constant defined in a module `AbstractDP.*`. A 20-line prototype is in Appendix A.3; on the reviewed commit it reports "audited 227 constants …; 0 violation(s)" in under 3 s. It catches cases 1–4 and 8 regardless of spelling; on `statements/*` branches allow `sorryAx` only. In addition: make the script fail when the build log contains "declaration uses"; extend the scan to `lean/*.lean`, `scripts/*.lean` and `lakefile.toml`; match `maxHeartbeats\s+0+\b`; keep the token scan as a second line of defence. Run the workflow once on a private remote or with a local runner. Minor: a pull request from a `statements/*` branch into `main` is checked with `--allow-sorry`, so `main` is strict only after the merge.

### 4. `major` — `DESIGN.md` §4: the stated reason for proving C1 before the freeze is false

- **Location.** `DESIGN.md` §4 item 1 and D16; `DECISIONS.md` D-005; `STATUS.md` escalation 3 and "IDs completed".
- **What is wrong.** §4 says: "Stating C2–C10 at all therefore requires C1 as a theorem, not as a `sorry`." A definition can take a `sorry`-proved lemma as argument; Lean only warns.
- **Evidence [LEAN-scratch].** With `theorem contractingWith_T' (hC : M.Contractive v α) : ContractingWith hC.αNN hC.T := sorry`, the definition `noncomputable def Jstar' (hC) : WBdd v := ContractingWith.fixedPoint hC.T (contractingWith_T' hC)` and the statement `theorem T_Jstar' (hC) : hC.T (Jstar' hC) = Jstar' hC := sorry` compile (two `sorry` warnings, no error).
- **Assessment of the question "acceptable reading or violation?"** It is a deviation from the letter of rule 2.2, not a reading of it. The rule exists so that statements are not shaped by proofs; here the shape of `Model.Contractive` (fields `bddBelow_H`, `T_mem`, `α ∈ [0,1)`) was settled while proving. The deviation is disclosed, logged and small, the choices are recorded (A-002, A-003), and the statements are still to be submitted at G1. I consider it acceptable **only** with explicit PI acknowledgement and with the honest reason: design validation before G0, which `AGENTS.md` §4.3 invites ("the agent must validate every name").
- **Fix.** Replace the sentence in §4 and the rationale of D-005 and D16. In `STATUS.md`, list C1 and the fixed-point lemmas as "proved against statements that are not yet frozen", not as "Completed".

### 5. `major` — A-009 is under-labelled: ADP3 Prop. 3.5.4(b) is false as written for infinite control sets

- **Location.** `ASSUMPTIONS_LOG.md` A-009; `CLAIMS.md` P-7, J-3; `STATUS.md` escalation 1; `DESIGN.md` S-9.
- **What the log leaves open.** Whether the sublinear example is the book's Example 3.4.2 and satisfies Assumptions 3.5.1, 3.5.2, 3.5.4.
- **Verification [PROOF-DRAFT], pages read: pp. 131–134, 176–185.**
  - *Statement* (p. 184): under the weak SSP conditions, "The VI sequence `{T^k J}` converges linearly to `Ĵ` starting from any `J ∈ R(X)` with `J ≥ Ĵ`." "Linear" is the rate of Prop. 3.2.2, eq. (3.11): `‖T J − J*_S‖_v ≤ β ‖J − J*_S‖_v` with `β < 1`.
  - *Proof gap* (p. 184): the rate is derived from "the existence of an optimal proper policy to be shown in part (c)". Part (c) is an equivalence and shows no existence.
  - *Model* (p. 134, third variant of the blackmailer problem, `c = 0`; p. 176–177, Example 3.4.2): `X = {1}`, `U(1) = [0,1]`, `H(1,u,J) = −u + u² + (1−u) J` for `u > 0`, and `H(1,0,J) = c + J = J`. This is an SSP in the sense of §3.5.1 with `g(1,u) = −u + u²`, `p₁₁(u) = 1 − u`.
  - *Assumption 3.5.1*: every `u > 0` is proper. *Assumption 3.5.2*: `[0,1]` is compact, `p₁₁` and `g(1,·)` are continuous (at `u = 0` because `c = 0`; for `c > 0` lower semicontinuity fails). *Assumption 3.5.4*: `J* = −1` (stated on p. 134 and p. 177; check: `T(−1) = min_u (u² − 1) = −1`, so by monotonicity `T_{μ₀}⋯T_{μ_k} 0 ≥ −1`, and `J_μ = u − 1 ↓ −1`).
  - *`Ĵ`*: `J_μ = u − 1` for proper `μ ≡ u ∈ (0,1]`, so `Ĵ = −1`, not attained: no optimal proper policy exists. The book says so itself on p. 185.
  - *VI*: for `J ∈ [−1, 1]` the minimizer is `u = (1+J)/2` and `T J = J − (1+J)²/4`. With `e_k = T^k J + 1`: `e_{k+1} = e_k − e_k²/4`, hence `e_{k+1}/e_k → 1` and `e_k ~ 4/k`. No `β < 1` works, from any `J > Ĵ`.
- **Charitable reading.** None that I can see: the statement has no proviso, and the book's own remark on p. 185 places this example under the weak SSP conditions.
- **Severity.** `statement-false-as-written` (for infinite `U(x)`); the repair in the log (an optimal proper policy exists; automatic for finite `U(x)`) is right. For finite `U(x)` the existence needs a short argument through the `δ`-perturbed problems (finitely many policies, one of them optimal for a sequence `δ_k ↓ 0`).
- **Fix.** Upgrade A-009; move J-3 to `[PROOF-DRAFT]`; add it to the escalations ("five", not "four"). Correct "Affects T1 target: IM2" and the rationale of S-9: IM2 in `AGENTS.md` is stated under the strong conditions ("every improper policy has infinite cost from some state"), i.e. Prop. 3.5.2, so A-009 does not touch IM2 at all. Finite `U(x)` for IM2 is justified by "Finite SSP" in `AGENTS.md` and by the unproved Prop. 3.5.3, not by A-009.

### 6. `minor` (required for the `[LEAN]` label of L-4) — The machine-checked counterexample does not cover the book's standing assumption on all of `R(X)`

- **Location.** `lean/AbstractDP/Counterexamples/Prop212.lean`; `CLAIMS.md` L-4; `ASSUMPTIONS_LOG.md` A-001.
- **What is wrong.** `Model.Contractive` is deliberately weaker than "Assumption 2.1.2 + footnote ‡" in two ways (A-002: bounded below only for `J ∈ B(X)`; A-003: `α = 0` allowed). That is the right direction for theorems and the wrong one for a counterexample, where the model must satisfy the book's stronger hypotheses. `α = 3/4` is explicit. "`T J` is real-valued for every `J ∈ R(X)`" is true in the model but not proved in the file. Also the file header says "`J* = 0`" while only `Jstar_nonpos` is proved.
- **Evidence [LEAN-scratch] (Appendix A.1).** `prop212_bddBelow_all : ∀ (J : ℕ → ℝ) x, BddBelow (range fun u : M.ctrl x => M.H x u J)`; `prop212_Jstar_eq_zero : contractive.Jstar x = 0`; and, as a sanity check that the model is not degenerate, `prop212_inf : 0 < η → ∃ μ, contractive.Jμ μ x < contractive.Jstar x + η` (the first assertion of Prop. 2.1.2 holds in it).
- **Fix.** Add the first two lemmas to `Prop212.lean` and to `scripts/Axioms.lean`.

### 7. `minor` — DEF-1.6: the remark on the independence of "`T J ∈ B(X)`" is wrong; the field `T_mem` is redundant

- **Location.** `DEFINITIONS.md` DEF-1.6, first remark; `Contractive/Assumption.lean` line 45.
- **What is wrong.** The remark says that `T J ∈ B(X)` "does not follow from `T_μ J ∈ B(X)` for all `μ`". Under the standing assumption that DEF-1.1 records (`T J` real-valued) it does follow: choose `μ(x)` within `v(x)` of the infimum; then `T_μ J − v ≤ T J ≤ T_μ J`. The example given (`H = −u + αJ`, `U = ℕ`) violates the standing assumption, not the membership. In the Lean encoding it does not even separate the fields: there `M.T J` is the junk value `0`, so `T_mem` holds and `bddBelow_H` fails.
- **Evidence [LEAN-scratch] (Appendix A.1).** `T_mem_of`: from `Tμ_mem` and `bddBelow_H` alone, `IsWBdd v J → IsWBdd v (M.T J)`.
- **Fix.** Rewrite the remark ("the independent requirement is that `T J` is real-valued; given it, membership follows by a choice argument"). Either drop the field `T_mem` and prove it, or keep it and say that it is redundant. Dropping it removes about ten lines from every instance (see the `T_mem` block in `Prop212.lean`) and simplifies the planned `Contractive.of_one_sided`.

### 8. `minor` — DEF-1.4: one consequence of monotonicity is not transcribed as printed

- **Location.** `DEFINITIONS.md` DEF-1.4, "Consequences stated (p. 55)".
- **What is wrong.** The book's second line reads `J ≤ T J ⇒ T^k J ≤ T^{k+1} J, T_μ^k J ≤ T_μ^{k+1} J, ∀ μ` (one hypothesis for both conclusions). The file has `J ≤ T_μ J ⇒ T_μ^k J ≤ T_μ^{k+1} J`. Both are true, and the file's version implies the book's (since `T J ≤ T_μ J`), but the header promises that the mathematics is reproduced exactly.
- **Evidence.** Rendered p. 55 (PDF p. 71).
- **Fix.** Give the book's line and add the stronger variant as a remark.

### 9. `minor` — `DEFINITIONS.md` §4: wrong page for §4.1; "restatements"

- §4 says "Model (§4.1, p. 237 ff.)". §4.1 starts on p. 233 and Assumption 4.1.1 is on that page (PDF p. 249; read in the text extraction, whose running head is "Sec. 4.1 … 233"); p. 237 is in §4.2 (rendered page). `definitions/N.md` has the right page.
- The ⚠ paragraph calls Prop. 4.4.3(a) a "restatement" of the Section 4.3 results. It is a new proposition about `S`-regular collections; only Prop. 4.4.4 is a summary. A-008 in the log describes it correctly.

### 10. `minor` — `DEFINITIONS.md` §7: two entries are not discrepancies, and a consequential one is missing

- X-2 ("Same") and X-10 ("Confirmed") are not discrepancies between `AGENTS.md` and the book; X-2 is a T1 deviation and belongs to A-003 only. X-5 and X-7 are refinements, not conflicts.
- **Missing.** `AGENTS.md` §3.2 (A-I) lists parts (a) and (b) of Assumption I but not part (c) (`H(x,u,J + r e) ≤ H(x,u,J) + α r`). The book's Example 4.3.1 (p. 248) satisfies (a), (b), violates (c), and has `J* ≠ T J*`. So target I1 is false under the working version of A-I in `AGENTS.md`. `DEFINITIONS.md` §4 transcribes (c) correctly, but §7 does not tell the PI.
- **Missing.** `AGENTS.md` §3.1 states the model with `E(X)` and `[−∞, ∞]` throughout; ADP3 Ch. 1–2 uses `R(X)` and `ℝ` with footnote ‡.
- **Fix.** Add X-11 and X-12; drop or re-file X-2 and X-10.

### 11. `minor` — Severity labels in `ASSUMPTIONS_LOG.md`

- A-005 carries two labels ("`statement-false-as-written` under the literal reading; `genuinely-missing` under the charitable one"). The scale needs one. The literal "if" direction is false and the counterexample is valid, so `statement-false-as-written` is defensible; say once that it concerns the "if" direction only and is the weakest of the findings.
- A-002: nothing is missing in the source (footnote ‡ and p. 7 state the assumption explicitly) and the entry itself says "Extra hypotheses: None. Gap: None". `cosmetic` fits better than `implicit-but-standard`. "Would be vacuous" should read "would be a statement about junk values".
- A-006, last row: the swap of `ε` and `δ` between NDP and ADP3 is a difference of notation, not a misprint.

### 12. `minor` — `CLAIMS.md`: labels that the evidence does not carry

- **N-1 `[NUMERICAL]`** points to a report whose scripts "were not kept". There is no artefact. The 38 % figure depends on an unspecified sampler: with mine (`K = K* + s·WWᵀ`, `s ~ Exp(1)`, Gaussian `W`, `n ∈ {2,3,4}`) the fraction is 3 %. The LQ4 part reproduces (309 random instances, worst relative residual `7·10⁻¹⁰`). Relabel until `py/` contains a script, and drop or qualify the percentage.
- **J-2 `[CONJECTURE]`** versus `DESIGN.md` S-7(i), which calls the same statement "the theorem". The proof is three lines [PROOF-DRAFT]: with `L = L⁺(K)`, `F(K) = Q + LᵀRL + (A+BL)ᵀK(A+BL)`; so `F(K) ⪯ K` gives `K − (A+BL)ᵀK(A+BL) ⪰ Q + LᵀRL ≻ 0` and `K ⪰ Q ≻ 0`; a Lyapunov function with strict decrease gives Schur stability. Numerically: 282 samples with `F(K) ⪯ K`, no unstable closed loop. Write it down and use one label in both files.
- **P-7 / J-3**: see Finding 5.
- **`[LEAN]` and the commit hash.** The program's definition of `[LEAN]` requires the hash to be recorded. `CLAIMS.md` says it is "the P0 commit recorded in `STATUS.md`"; `STATUS.md` records none.
- **Blanket `[PAPER]`.** `DEFINITIONS.md` labels every unflagged statement `[PAPER]`. The Builder's own remarks are not in the source: DEF-1.6 remark 1 (wrong, Finding 7), C8 remark (iii), C11 remarks (i)–(ii), IM1 remark (ii). They should carry `[PROOF-DRAFT]`.

### 13. `minor` — D5: `Set.Ici J̄` has no `CompleteLattice` instance in the pinned Mathlib

- **Location.** `DESIGN.md` D5 ("`J* = OrderHom.lfp` of `T` on the complete lattice `Set.Ici J̄`"; declared "not validated by code yet").
- **Evidence [LEAN-scratch].** `example (X) (J̄ : X → EReal) : CompleteLattice (Set.Ici J̄) := inferInstance` fails; the same for `Set.Iic J̄` succeeds (`Mathlib/Order/CompleteLatticeIntervals.lean`, line 260; a text search of the pinned Mathlib found no counterpart for `Ici`).
- **Fix.** Avoid the interval: on the complete lattice `X → EReal`, `OrderHom.lfp (J ↦ J̄ ⊔ T J)` is the least `J` with `J̄ ≤ J` and `T J ≤ J`, which is Prop. 4.3.3; dually `gfp (J ↦ J̄ ⊓ T J)` for Prop. 4.3.6. The mathematical content of D5 is right: `J* ≥ J̄` under I, `J* ≤ J̄` under D, and `T` preserves both sets.

### 14. `minor` — D6: the reason given for avoiding a real spectral radius is out of date

- **Location.** `DESIGN.md` D6, last bullet ("Mathlib's Gelfand formula is for ℂ-algebras").
- **Evidence [LEAN-scratch].** In the pinned Mathlib `#check @gelfandRadius : {A : Type u_1} → [SeminormedRing A] → A → ℝ` and `norm_pow_le_mul_pow_of_gelfandRadius_lt : gelfandRadius a < r → ∃ C > 0, ∀ n, ‖a ^ n‖ ≤ C * r ^ n` exist, as does `Matrix.gelfandRadius_mul_comm`.
- **Fix.** Keep the norm-free definition of Schur stability (it is what `AGENTS.md` asks for), but state the stretch goal of LQ0 through `gelfandRadius`, and correct the sentence. The uncommitted `LITERATURE.md` §9.5 already claims that D6 "is amended"; it is not.

### 15. `minor` — Docstrings and legends

- `Model.Jopt` (line 112) refers to `Model.Contractive.isGLB_Jπ`, which does not exist (and cannot be true as designed, Finding 2).
- `Prop212.lean`, header: "`J* = 0`" is asserted; only `≤ 0` is proved (Finding 6).
- `docs/BOOK_MAP.md`, legend: "*stmt* = statement drafted on branch `statements/P1`". There is no such branch and no row uses the tag.
- `DESIGN.md` D14: "the hygiene script accepts `--allow-sorry` only there". The script accepts the flag anywhere; the CI file restricts it.
- `STATUS.md`: "Reviewer report … see 'Open items'", but "Open items" does not mention it.

### 16. `note` — A-001: scope of the failure (for the write-up)

Eq. (2.1) is false at the stated generality, but [PROOF-DRAFT] it holds, with unbounded `v`, in the book's main unbounded-weight application: the countable-state discounted MDP of Exercise 2.4 (p. 116). There `T_μ(J + c e) = T_μ J + αc e`, because the rows of `P_μ` sum to 1. Choose `μ` with `T_μ J* ≤ J* + (1−α)ε e`; then `T_μ^k J* ≤ J* + ε(1−α^k) e` by induction, and `T_μ^k J* → J_μ` pointwise. So the counterexample needs an `H` that is not of discounted-MDP form, such as the factor `3/2` balanced by the weight `2^x`. The log's "for `v ≡ 1` … (2.1) is correct as printed" is true but understates where (2.1) holds. Proposal S-1 could add the unweighted form as a corollary under `sup v < ∞` or under the condition `H(x,u,J + c e) ≤ H(x,u,J) + αc`.

### 17. `note` — Further slips seen while reading (not in the log; low priority)

- p. 185: "The first variant of the blackmailer Example 3.4.2": Example 3.4.2 is the third variant with `c = 0`; the first variant has `U = (0,1]` and `J* = −∞`. (Rendered page.)
- Proof of Prop. 4.4.5, p. 275: "`J′ ≥ J*` [by Prop. 4.4.4(b)]" should cite 4.4.4(a). (Text extraction only; not checked on the rendered page.)
- Proof of Prop. 4.3.10, p. 253: cites Prop. 4.3.4 for `J_μ = T_μ J_μ` under D; it is Prop. 4.3.7. (Rendered page; this is F8 of `definitions/N.md`.)

### 18. `note` — Two smaller design remarks

- `hC.Jstar` depends on the proof `hC`, and `α` is an index of `Contractive`. Two proofs `hC₁ : M.Contractive v α₁`, `hC₂ : M.Contractive v α₂` give fixed points that are equal but not definitionally so. A lemma `Jstar_congr` will be needed sooner or later.
- D1 says Layers N/SC "will use `V = EReal`"; no code in the repository instantiates `Model` at `EReal`. I checked that `M.T`, `M.Jopt` and `M.Monotone` elaborate for `M : Model X U EReal` [LEAN-scratch], so the claim holds.

---

## Verdicts on ASSUMPTIONS_LOG entries

| ID | Verdict | Justification |
|---|---|---|
| A-001 | **CONFIRMED WITH CHANGES** | Statement read on p. 57 and p. 58: "∃ μ_ε ∀ x" with unweighted `ε`, no reading saves it for unbounded `v`. Counterexample re-derived by hand against every hypothesis (nonempty `U(x)`, real-valued `H`, `T_μ J`, `T J` on all of `R(X)`, monotone on `R(X)`, self-maps, `α = 3/4 ∈ (0,1)`); `J* = 0`, `J_μ(x) = (3/2)^x μ(0)`. The Lean theorem says what the log claims; no junk values are involved. Severity right. Changes: Findings 6 and 16 |
| A-002 | **CONFIRMED WITH CHANGES** | Encoding is correct and weaker than the source. Label should be `cosmetic`; note that `T_mem` is redundant (Findings 7, 11) |
| A-003 | **CONFIRMED** | Nothing in the pages read uses `α > 0`; Example 2.2.1 itself takes `α ∈ [0,1)` |
| A-004 | **CONFIRMED** | In every Ch. 2 proof read, monotonicity is applied to elements of `B(X)` |
| A-005 | **CONFIRMED WITH CHANGES** | Statement and proof read on p. 59. `H(x,u,J) = x + αJ(x)` on `ℕ`, `v ≡ 1` satisfies (2.2) and `T_μ 0 ∉ B(X)`: checked. Repaired form is right. Only later use of the proposition found by search is the "only if" direction (proofs of Props. 2.1.4, 2.4.4). Change: one severity label (Finding 11) |
| A-006 | **CONFIRMED WITH CHANGES** | Rows 1–4 confirmed (p. 75 by algebra; p. 54; Example 4.3.3 by the recursion `c ↦ 1 + 2c`, `k = 1`: `min{1,x}`, `k = 3`: `min{1,7x}`; Example 1.2.6 on the text of p. 16). Row 5 is not a misprint |
| A-007 | **CONFIRMED** | Prop. 4.4.4(d) (p. 272) and Prop. 4.3.14 (p. 257) read. One-point model satisfies Assumption I (a), (b), (c) with `α = 1`, the compactness condition and monotonicity; `J ≡ −1 ≤ J* = 0`, `T^k J = −1`. Severity right, with the qualifier "restatement". The later uses I found (proof of Prop. 4.4.5(b); §4.5) are in `E⁺(X)` with `J̄ = 0`, where the missing bound holds |
| A-008 | **CONFIRMED** | Prop. 4.4.3(a) and its proof (pp. 270–271), Prop. 4.4.1(b) (p. 266), Definition 4.4.1 (p. 265) and the sentence on p. 256 read. The proof needs `J′ ≤ J̄`. Counterexample checked: `S = {J̄}` and `C` nonempty, `C` is `S`-regular, `J*_C = 0 ≤ J̄`, `J′ ≡ 1 ≤ T J′`, `1 ≰ 0`. The remark after the proposition fails in the same model. Severity right. Prop. 4.4.3 is not cited again by number |
| A-009 | **CONFIRMED WITH CHANGES** | Upgrade to `statement-false-as-written` for infinite `U(x)`: the example is the book's Example 3.4.2, it satisfies Assumptions 3.5.1, 3.5.2, 3.5.4, and VI is sublinear (Finding 5). "Affects IM2" is not correct |
| A-010 | **CONFIRMED** (as a proof gap) | Prop. 3.4.1 and its proof read (pp. 172–174): condition (4) is stated for sequences in `S` and applied to `{Ĵ_{δ_m}}`, for which no membership in `S` is assumed or derived. Whether the statement fails without it: unknown to me too. Label `genuinely-missing (candidate)` is appropriate |
| A-011 | **NOT REVIEWED** | The LQ sources were not opened. Only the LQ7 refutation (P-4) and the LQ4 identity (numerically) were checked |

---

## Checks performed that found nothing

- **`DEFINITIONS.md` §0–§3 against the rendered pages.** CONV-1 to CONV-3; DEF-1.1, 1.2, 1.3, 1.5, 1.6 (statement); C1; C2 (with p. 66 and Prop. B.1); C3 items 1, 2, 4; C4; C5 (Props. 2.1.1(d),(e), 2.1.3, 2.1.4(a)–(c)); C6 (Prop. 2.2.1, proof steps, Example 2.2.1); C7 (Prop. 2.4.1, (2.22), intermediate facts, standing attainment assumption); C8 (Props. 2.4.3–2.4.5, (2.23)–(2.28), the misprint, the non-asymptotic bound); C9 (Prop. 2.5.1, Lemmas 2.5.1–2.5.4, (2.33)–(2.46)); C10 (Prop. 2.3.2, (2.17)–(2.21)); C11 (NDP Example 6.4: I re-derived the two-state comparison giving the difference `δ`, the other states and the wrap-around step; `g_n = (δ+2αε)(1−α^{n−1})/(1−α)`); C12 references; IM1 (Example 1.2.2). Hypotheses, quantifier order, constants and the monotone/non-monotone split agree with the book except as stated in Findings 8–10.
- **X-1, X-3, X-4, X-6, X-8, X-9** are real discrepancies and are resolved in favour of the source.
- **§4 table** (I1–I3, D1–D3 against Props. 4.3.3, 4.3.9, 4.3.14, 4.3.6, 4.3.10, 4.3.5, 4.3.13) and Assumptions I and D: agree with pp. 241–242, 246, 249–250, 252–253, 256–257.
- **`Basic/Model.lean`.** `Tπ π N J = T_{μ₀}(T_{μ₁}(⋯T_{μ_{N−1}} J))` (unfolded for `N = 1, 2`); `Monotone` quantifies over all of `R(X)` and over `u ∈ U(x)` as the book does; `T` uses the subtype infimum, and the reason given in D2 is correct [LEAN-scratch]: `⨅ u ∈ ({0} : Set ℕ), (1 : ℝ) = 0`.
- **`Contractive/Space.lean`.** `‖J‖ = ⨆ x, |J x| / v x` by `rfl`, which is (B.3); `IsWBdd` is equivalent to "`J/v` bounded"; completeness is proved; no `Nonempty X` is hidden.
- **`Contractive/Assumption.lean`.** `Model.Contractive` is a `Prop`, is satisfiable (two instances: the repository's and mine, unweighted, in Appendix A.2), and is weaker than the book's assumption only as logged in A-002 and A-003. `norm_T_sub_le` is the book's (1.9) under these weaker hypotheses and uses no monotonicity. `hC.Jμ μ` and `hC.Jstar` are the unique fixed points in `B(X)`, which is how Prop. 2.1.1(a) and p. 58 define `J_μ` and `J*`.
- **`Counterexamples/Prop212.lean`.** `not_exists_uniformly_eps_optimal : 0 < ε → ¬∃ μ, ∀ x, (contractive.Jμ μ) x ≤ contractive.Jstar x + ε` negates the right-hand inequality of (2.1). The infimum at state 0 is over the nonempty set `(0,1]`, bounded below; the division `ε / μ 0` has `μ 0 > 0`. The result is not an artefact.
- **Docstring citations** in the four Lean files: pages and equation numbers are right (exceptions in Finding 15).
- **`CLAIMS.md` L-1, L-2, L-3, L-5.** Declarations exist; `Inventory.lean` has 134 `inventory_check` lines and 10 `example`s. D-008 is true: `assert_exists` does not parse in the pinned Mathlib.
- **P-1, P-2, P-3, P-5.** Re-derived by hand; correct.
- **P-4 (LQ7).** By hand, for symmetric `K = [[a,b],[b,d]]`: `BᵀKA = (0, b)`, `L⁺(K) = (0, −b/(1+d))`, `A + BL⁺(K) = [[0,1],[0,−b/(1+d)]]`, `F(K) = diag(1, 1 + a − b²/(1+d))`. So `K* = diag(1,2)` is the **only** symmetric fixed point of `F` with `1 + d ≠ 0`; it is positive definite and its closed loop is nilpotent. `K_t = K* + t(2,1)(2,1)ᵀ ⪰ K* ≻ 0` gives `−2t/(3+t)`, of modulus `≥ 1` exactly for `t ≥ 3`. `(A,B)` is controllable, `Q = I`, `R = 1`. `python3 py/lq7_counterexample.py` exits 0 and prints the same values. The refutation stands; `[PROOF-DRAFT]` is the right label.
- **Hygiene.** `scripts/hygiene.sh`, run from the repository root, exit code 0:
  ```
  == lake build ==
  Build completed successfully (18459 jobs).
  == #print axioms -> AXIOMS.txt ==
  == forbidden tokens / axioms ==
  hygiene: scanned 5 files, 11 axiom reports, 0 violation(s)
  ```
  `AXIOMS.txt` is unchanged by the run. Fresh `#print axioms` of `Counterexample.Prop212.not_exists_uniformly_eps_optimal` and `Model.Contractive.norm_T_sub_le` match the file; four declarations that are not in the file (`Prop212.Jμ_apply`, `Prop212.Jstar_nonpos`, `WBdd.norm_weight`, `Model.exists_policy_apply_eq`) show the same three axioms. The whole-package audit of Appendix A.3 covers all 227 constants of modules `AbstractDP.*`: no `sorryAx`, no other axiom.
- **`DESIGN.md`.** D1 (`⊤ + ⊥ = ⊥` in `EReal` confirmed; the sums in Assumptions I(c), 4.2.2 and Prop. 4.3.8 are extended real plus real), D2, D3, D4 (decision sound; I did not reproduce the topology clash), D7–D11, D13, D15, D17, §8: no objection. S-1 to S-7 are supported by the evidence (S-7 verified, Finding 12); S-9 is supported but for a different reason than the one given (Finding 5); S-8 rests on `definitions/LQ.md`, not reviewed.
- **Provenance.** `AGENTS.md` is byte-identical to `Program/01_ABSTRACT_DP_LEAN_1.md` (D-001).
- **The claim "none invalidates a main theorem".** I found no later use of (2.1), of the "if" direction of Prop. 2.1.3, or of Prop. 4.4.3(a); the later uses of Prop. 4.4.4(d) are in settings where the dropped bound holds. This is a search of the text, not a proof.

---

## Not reviewed

- `definitions/N.md`, `definitions/SC.md`, `definitions/LQ.md` entry by entry (frozen at later gates), including the derivations behind P-6 and S-8, and the 44 items of A-012.
- A-011.
- `LITERATURE.md`, `MATHLIB_INVENTORY.md`, and every external claim of `notes/P0_literature_recheck_2026-12-27.md` (no web access). Finding 1 is about the inconsistency inside the repository, not about whether those libraries are what the note says.
- The non-Bertsekas sources (RP17, SOC17, AM16, NM22, LfA); Hewer, Kleinman and Lesner–Scherrer are not in the local library.
- ADP3 pages outside those listed in the header; in particular §2.5.2–2.6, §3.2–3.3, §4.5–4.6.
- Whether the CI workflow runs on GitHub (no remote exists).
- The claim in D4 that a `Submodule` realization makes `Tendsto` elaborate to pointwise convergence.
- My own hand arguments (Findings 5, 12, 16) have not been checked by anyone else.

---

## Appendix — Reviewer's Lean sources

All files were compiled with `lake env lean <file>` from `lean/` at commit `dd40848`. They are reproduced here because the scratch directory is not durable.

### A.1 Redundancy of `T_mem`; the A-001 model on all of `R(X)`

```lean
import AbstractDP
open AbstractDP AbstractDP.Model Filter

namespace Review

theorem T_mem_of {X U : Type*} (M : Model X U ℝ) (v : Weight X)
    (Tμ_mem : ∀ (μ : M.Policy) {J : X → ℝ}, IsWBdd v J → IsWBdd v (M.Tμ μ J))
    (bddBelow_H : ∀ {J : X → ℝ}, IsWBdd v J →
      ∀ x, BddBelow (Set.range fun u : M.ctrl x => M.H x u J))
    {J : X → ℝ} (hJ : IsWBdd v J) : IsWBdd v (M.T J) := by
  classical
  have hex : ∀ x, ∃ u : M.ctrl x, M.H x u J < M.T J x + v x := by
    intro x
    have : Nonempty (M.ctrl x) := (M.ctrl_nonempty x).to_subtype
    exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (v.pos x))
  choose f hf using hex
  let μ : M.Policy := ⟨fun x => (f x : U), fun x => (f x).2⟩
  obtain ⟨c, hc⟩ := Tμ_mem μ hJ
  refine IsWBdd.of_le_of_le (c := c + 1) (c' := c) (fun x => ?_) (fun x => ?_)
  · have h1 := (abs_le.1 (hc x)).1
    have h2 := hf x
    have h3 : M.Tμ μ J x = M.H x (f x) J := rfl
    rw [h3] at h1
    nlinarith [v.pos x]
  · have h1 := (abs_le.1 (hc x)).2
    have h2 : M.T J x ≤ M.H x (f x) J := ciInf_le (bddBelow_H hJ x) (f x)
    have h3 : M.Tμ μ J x = M.H x (f x) J := rfl
    rw [h3] at h1
    linarith

open Counterexample.Prop212 in
theorem prop212_bddBelow_all (J : ℕ → ℝ) (x : ℕ) :
    BddBelow (Set.range fun u : Counterexample.Prop212.M.ctrl x =>
      Counterexample.Prop212.M.H x u J) := by
  cases x with
  | zero =>
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    have : (u : ℝ) ∈ Set.Ioc (0:ℝ) 1 := u.2
    simpa using this.1.le
  | succ x =>
    refine ⟨3 / 2 * J x, ?_⟩
    rintro _ ⟨u, rfl⟩
    simp

open Counterexample.Prop212 in
theorem prop212_Jstar_eq_zero (x : ℕ) : contractive.Jstar x = 0 := by
  have hfix : ∀ y, contractive.T contractive.Jstar y = contractive.Jstar y := fun y => by
    rw [contractive.T_Jstar]
  induction x with
  | zero =>
    refine le_antisymm (Jstar_nonpos 0) ?_
    rw [← hfix 0]
    refine contractive.le_T fun u hu => ?_
    have : u ∈ Set.Ioc (0:ℝ) 1 := hu
    simpa using this.1.le
  | succ x ih =>
    refine le_antisymm (Jstar_nonpos _) ?_
    rw [← hfix (x+1)]
    refine contractive.le_T fun u hu => ?_
    simp [ih]

/-- The first assertion of Prop. 2.1.2 holds in the model: `inf_μ J_μ(x) = J*(x)`. -/
open Counterexample.Prop212 in
theorem prop212_inf (x : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ μ : M.Policy, contractive.Jμ μ x < contractive.Jstar x + η := by
  rw [prop212_Jstar_eq_zero]
  have hp : (0:ℝ) < (3/2:ℝ)^x := by positivity
  let u : ℝ := min 1 (η / (2 * (3/2:ℝ)^x))
  have hu : u ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hmem : ∀ y : ℕ, (fun _ : ℕ => u) y ∈ M.ctrl y := fun _ => hu
  refine ⟨⟨fun _ => u, hmem⟩, ?_⟩
  rw [Jμ_apply ⟨fun _ => u, hmem⟩ x]
  have h1 : u ≤ η / (2 * (3/2:ℝ)^x) := min_le_right _ _
  have h2 : (3/2:ℝ)^x * u ≤ (3/2:ℝ)^x * (η / (2 * (3/2:ℝ)^x)) :=
    mul_le_mul_of_nonneg_left h1 hp.le
  have h3 : (3/2:ℝ)^x * (η / (2 * (3/2:ℝ)^x)) = η / 2 := by field_simp
  show (3/2:ℝ)^x * u < 0 + η
  linarith

end Review
```

### A.2 `Jopt ≠ Jstar` for `V = ℝ` (Finding 2); also the unweighted sanity instance

```lean
import AbstractDP
open AbstractDP AbstractDP.Model Filter

namespace Review2

/-- One state, controls `ℕ`, `H(x,u,J) = 1 + u + J(x)/2`. -/
noncomputable def M : Model Unit ℕ ℝ where
  ctrl := fun _ => Set.univ
  ctrl_nonempty := fun _ => ⟨0, trivial⟩
  H := fun _ u J => 1 + (u : ℝ) + 1 / 2 * J ()

@[simp] theorem H_apply (x : Unit) (u : ℕ) (J : Unit → ℝ) :
    M.H x u J = 1 + (u : ℝ) + 1 / 2 * J () := rfl

theorem monotone : M.Monotone := by
  intro J J' h x u _
  have := h ()
  simp only [H_apply]
  linarith

theorem isWBdd_all (J : Unit → ℝ) : IsWBdd (Weight.one Unit) J :=
  ⟨|J ()|, fun x => by cases x; simp⟩

theorem bddBelow_all (J : Unit → ℝ) (x : Unit) :
    BddBelow (Set.range fun u : M.ctrl x => M.H x u J) := by
  refine ⟨1 + 1 / 2 * J (), ?_⟩
  rintro _ ⟨u, rfl⟩
  have : (0:ℝ) ≤ ((u : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [H_apply]
  linarith

theorem contractive : M.Contractive (Weight.one Unit) (1 / 2) where
  α_nonneg := by norm_num
  α_lt_one := by norm_num
  Tμ_mem := fun _ _ _ => isWBdd_all _
  bddBelow_H := fun _ x => bddBelow_all _ x
  T_mem := fun _ => isWBdd_all _
  contraction := by
    intro μ J J'
    refine (WBdd.norm_sub_le_iff (by positivity)).2 fun x => ?_
    have h1 := WBdd.abs_sub_apply_le J J' ()
    simp only [WBdd.coe_mk, Model.Tμ_apply, H_apply, Weight.one_apply, mul_one] at h1 ⊢
    have : (1 + ((μ x : ℕ) : ℝ) + 1 / 2 * J ()) - (1 + ((μ x : ℕ) : ℝ) + 1 / 2 * J' ())
        = 1 / 2 * (J () - J' ()) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith

theorem Jstar_eq : contractive.Jstar () = 2 := by
  have hfix : contractive.T contractive.Jstar () = contractive.Jstar () := by
    rw [contractive.T_Jstar]
  have h1 : contractive.T contractive.Jstar () ≤ M.H () 0 contractive.Jstar :=
    contractive.T_le_H contractive.Jstar (x := ()) (u := 0) trivial
  have h2 : 1 + 1 / 2 * contractive.Jstar () ≤ contractive.T contractive.Jstar () :=
    contractive.le_T fun u _ => by
      have : (0:ℝ) ≤ (u : ℝ) := Nat.cast_nonneg _
      simp only [H_apply]; linarith
  simp only [H_apply, Nat.cast_zero] at h1
  linarith

/-- the nonstationary policy `μ_k ≡ 2^k`. -/
def π : M.NSPolicy := fun k => ⟨fun _ => 2 ^ k, fun _ => trivial⟩

theorem Tπ_ge (N : ℕ) (J : Unit → ℝ) : (N : ℝ) + (1 / 2) ^ N * J () ≤ M.Tπ π N J () := by
  induction N generalizing J with
  | zero => simp
  | succ N ih =>
    rw [Model.Tπ_succ]
    have h := ih (M.Tμ (π N) J)
    have hv : M.Tμ (π N) J () = 1 + (2:ℝ) ^ N + 1 / 2 * J () := by
      show M.H () ((π N) ()) J = _
      show (1 : ℝ) + ((2 ^ N : ℕ) : ℝ) + 1 / 2 * J () = _
      push_cast; ring
    rw [hv] at h
    have hp : (1 / 2 : ℝ) ^ N * (2:ℝ) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    have hpos : (0:ℝ) < (1 / 2 : ℝ) ^ N := by positivity
    push_cast
    have e : (1 / 2 : ℝ) ^ N * (1 + (2:ℝ) ^ N + 1 / 2 * J ()) =
        (1 / 2 : ℝ) ^ N + (1 / 2 : ℝ) ^ N * (2:ℝ) ^ N + (1 / 2 : ℝ) ^ (N + 1) * J () := by
      rw [pow_succ]; ring
    rw [e, hp] at h
    linarith

/-- Lean's real-valued `Jπ` returns the junk value `0`; the true value is `+∞`. -/
theorem Jπ_junk : M.Jπ 0 π () = 0 := by
  unfold Model.Jπ
  rw [Filter.limsup_eq]
  have : {a : ℝ | ∀ᶠ n : ℕ in atTop, M.Tπ π n 0 () ≤ a} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, eventually_atTop,
      not_exists]
    intro N hN
    obtain ⟨m, hm⟩ := exists_nat_gt a
    have h1 := hN (max N m) (le_max_left _ _)
    have h2 : (m : ℝ) ≤ ((max N m : ℕ) : ℝ) := by exact_mod_cast le_max_right N m
    have h3 := Tπ_ge (max N m) 0
    simp only [Pi.zero_apply, mul_zero, add_zero] at h3
    linarith
  rw [this, Real.sInf_empty]

theorem not_Jstar_le_Jπ : ¬ ∀ π' : M.NSPolicy, contractive.Jstar () ≤ M.Jπ 0 π' () := by
  intro h
  have := h π
  rw [Jπ_junk, Jstar_eq] at this
  norm_num at this

theorem Jopt_ne_Jstar : M.Jopt 0 () ≠ contractive.Jstar () := by
  have h : M.Jopt 0 () ≤ 0 := by
    unfold Model.Jopt
    by_cases hb : BddBelow (Set.range fun π' : M.NSPolicy => M.Jπ 0 π' ())
    · exact (ciInf_le hb π).trans (le_of_eq Jπ_junk)
    · exact le_of_eq (Real.iInf_of_not_bddBelow hb)
  rw [Jstar_eq]
  linarith

end Review2
```

### A.3 Whole-package axiom audit (prototype for Finding 3)

```lean
import AbstractDP
open Lean Elab Command

/-- Audit every declaration defined in a module `AbstractDP.*` and fail on any axiom outside
the allowed set. -/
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
  logInfo m!"audited {cnt} constants from modules {pkg.getId}.*; {bad.size} violation(s)"
  unless bad.isEmpty do
    throwError "forbidden axioms: {bad}"

audit_axioms_of_package AbstractDP
-- output at dd40848: audited 227 constants from modules AbstractDP.*; 0 violation(s)
```

### A.4 Constructs that pass `scripts/hygiene.py` (Finding 3)

```lean
import Mathlib.Tactic

-- A: sorry without the token
theorem escA : (1 : Nat) = 2 := by
  stop
  rfl

-- B: native_decide without the token
theorem escB : 2 ^ 10 = 1024 := by decide +native

-- C: axiom not at line start
set_option autoImplicit false in axiom escC : False

-- D: a character literal confuses the string stripper
def escD_char : Char := '"'
theorem escD : (1 : Nat) = 2 := sorry
def escD_str : String := "x"

-- E: heartbeat limit switched off with a variant spelling
set_option maxHeartbeats 00
theorem escE : True := trivial

#print axioms escA   -- [sorryAx]
#print axioms escB   -- [propext, escB._native.decide.ax_1_1]
#print axioms escC   -- [escC]
#print axioms escD   -- [sorryAx]
```

Scanner result on a directory containing only this file: `hygiene: scanned 1 files, 11 axiom reports, 0 violation(s)`, exit code 0.

### A.5 Other one-line checks

```lean
-- Finding 4: definitions and statements over a sorried C1 compile (warnings only)
theorem contractingWith_T' (hC : M.Contractive v α) : ContractingWith hC.αNN hC.T := sorry
noncomputable def Jstar' (hC : M.Contractive v α) : WBdd v :=
  ContractingWith.fixedPoint hC.T (contractingWith_T' hC)
theorem T_Jstar' (hC : M.Contractive v α) : hC.T (Jstar' hC) = Jstar' hC := sorry

-- Finding 13
example (X : Type) (Jbar : X → EReal) : CompleteLattice (Set.Ici Jbar) := inferInstance  -- fails
noncomputable example (X : Type) (Jbar : X → EReal) : CompleteLattice (Set.Iic Jbar) :=
  inferInstance                                                                          -- ok

-- Finding 14
#check @gelfandRadius                            -- {A} → [SeminormedRing A] → A → ℝ
#check @norm_pow_le_mul_pow_of_gelfandRadius_lt  -- gelfandRadius a < r → ∃ C > 0, ∀ n, ‖a ^ n‖ ≤ C * r ^ n

-- D1, D2, R-1
noncomputable example {X U : Type} (M : Model X U EReal) (J : X → EReal) : X → EReal := M.T J
example : (⊤ : EReal) + ⊥ = ⊥ := by simp
example : (⨅ u ∈ (∅ : Set ℕ), (1 : ℝ)) = 0 := by simp
```
