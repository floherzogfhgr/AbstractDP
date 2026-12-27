# ASSUMPTIONS_LOG.md — Track T1 (`AbstractDP`)

> Every place where a source statement needs an extra or different hypothesis, or is false as written. Opened 2026-12-27 (P0). Severity scale (AGENTS.md §2.5): `cosmetic` / `implicit-but-standard` / `genuinely-missing` / `statement-false-as-written`.
>
> "Source statement" is a reference, not copied text. "Verification" says who checked what: **page** = the statement was read on the rendered PDF page by the Builder; **Lean** = machine-checked; **hand** = checked by hand by the Builder; **transcriber** = reported by a transcription agent and not yet re-checked. The column "Reviewer verdict" is filled only by the Reviewer.

## Summary

| ID | Source | Severity | Verification | Affects T1 target | Reviewer (P0) |
|---|---|---|---|---|---|
| A-001 | ADP3 Prop. 2.1.2, eq. (2.1), p. 57; remark p. 58 | **statement-false-as-written** | page + **Lean** | C3 | confirmed |
| A-002 | ADP3 footnote ‡ p. 5 (real-valued `T J`) | cosmetic | page | all of Layer C | confirmed with changes (applied) |
| A-003 | ADP3 Assumption 2.1.2, `α ∈ (0,1)` | cosmetic | page | all of Layer C | confirmed |
| A-004 | ADP3 Assumption 2.1.1 (monotone on `R(X)`) | cosmetic | page | Layer C | confirmed |
| A-005 | ADP3 Prop. 2.1.3, p. 59 ("if" direction) | **statement-false-as-written** | page + hand | C5 | confirmed with changes (applied) |
| A-006 | Misprints in ADP3 Ch. 1, 2 and 4 | cosmetic | page | C8, N0 | confirmed with changes (applied) |
| A-007 | ADP3 Prop. 4.4.4(d), p. 272 | **statement-false-as-written** | page + hand | none (I3 uses Prop. 4.3.14) | confirmed |
| A-008 | ADP3 Prop. 4.4.3(a), remark p. 271, §4.3.2 intro p. 256 | **statement-false-as-written** | page + hand | none (I1, D1 use Props. 4.3.3, 4.3.6) | confirmed |
| A-009 | ADP3 Prop. 3.5.4(b), p. 184 ("converges linearly") | **statement-false-as-written** (infinite `U(x)`) | page + hand (Builder and Reviewer independently) + numerical | none (IM2 uses the strong SSP conditions) | confirmed, upgraded |
| A-010 | ADP3 Prop. 3.4.1, pp. 172–174, condition (4) | genuinely-missing (candidate) | transcriber; proof gap seen by the Reviewer | SC4 | confirmed as a proof gap |
| A-011 | LQ sources: "stable" = finite cost; differing hypothesis sets; matrix PI theorem only asserted | implicit-but-standard | transcriber | LQ1–LQ3, LQ7 | not reviewed |
| A-012 | Further candidate findings of the transcription pass (44 items) | mixed, mostly cosmetic | transcriber | SC, N, LQ | not reviewed |
| A-013 | ADP3 p. 58: `J_π` can be `+∞` under Assumption 2.1.2 | implicit-but-standard | page + hand; Lean in the review appendix | C3 | found by Builder and Reviewer independently |
| A-014 | Results of ADP3 that hold under weaker hypotheses than printed, or with a sharper constant | cosmetic | **Lean** (each item is a proved theorem) | C6, IM1, SC1, N | reviews R2, R3 |

**Five** entries carry the label `statement-false-as-written` (A-001, A-005, A-007, A-008, A-009). Under AGENTS.md §8 each is **escalated to the PI** (see `STATUS.md`). All five are repairable by a small change of the statement, none invalidates a main theorem of ADP3, and for A-007 and A-008 the correct statement appears elsewhere in the book. A-005 is the weakest of the five: it concerns only the "if" direction of an equivalence whose "only if" direction is the one the book uses.

---

## A-001 — ADP3 Prop. 2.1.2: the `ε`-optimal stationary policy is uniform only in the weighted sense

- **Source statement.** ADP3 Prop. 2.1.2, second sentence, eq. (2.1), p. 57 (PDF p. 73); repeated in words on p. 58 ("uniformly for all `x ∈ X`, as Eq. (2.1) shows"). Hypotheses: Assumptions 2.1.1 and 2.1.2. Claim: for every `ε > 0` there is `μ_ε` with `J*(x) ≤ J_{μ_ε}(x) ≤ J*(x) + ε` for all `x`.
- **Gap.** The proof cites the remark after Prop. 2.1.1 (p. 56), which yields `‖J_{μ_ε} − J*‖ ≤ ε` in the weighted norm, i.e. `J_{μ_ε}(x) ≤ J*(x) + ε v(x)`. This implies (2.1) only if `v` is bounded above (then use `ε / sup v`).
- **Counterexample.** `X = ℕ`, `U(x) = (0,1]`, `v(x) = 2^x`, `H(0,u,J) = u`, `H(x+1,u,J) = (3/2) J(x)`. Monotone; `T_μ J, T J ∈ B(X)`; contraction modulus `3/4`. `J* = 0`. For every policy, `J_μ(x) = (3/2)^x μ(0)` with `μ(0) > 0`, unbounded in `x`. So no policy satisfies (2.1) for any `ε`.
- **Lean statement.** `AbstractDP.Counterexample.Prop212.monotone`, `.contractive : M.Contractive v (3/4)`, `.not_exists_uniformly_eps_optimal : 0 < ε → ¬ ∃ μ, ∀ x, contractive.Jμ μ x ≤ contractive.Jstar x + ε` — `[LEAN]`, axioms `propext`, `Classical.choice`, `Quot.sound`.
- **The model satisfies the book's hypotheses in their full strength, not only T1's weaker encoding.** `Model.Contractive` is weaker than "Assumption 2.1.2 + footnote ‡" (A-002, A-003), which is the wrong direction for a counterexample. Therefore also `[LEAN]`: `bddBelow_H_all` (`T J` is real-valued for *every* real-valued `J`), modulus `3/4 ∈ (0,1)`, `monotone` on all of `R(X)`, `Jstar_eq_zero` (`J* = 0`), `Jμ_apply` (`J_μ(x) = (3/2)^x μ(0)`), and `exists_Jμ_lt` (the first assertion of Prop. 2.1.2 does hold in the model). The first, fourth and last lemma are the Reviewer's.
- **Extra hypothesis / repaired statement.** Either replace `+ ε` by `+ ε v(x)` (T1's choice, proposal S-1), or assume `sup_x v(x) < ∞`, or assume `H(x,u,J + c e) ≤ H(x,u,J) + αc` for `c ≥ 0`.
- **Where (2.1) is correct as printed** (the last item is the Reviewer's, `[PROOF-DRAFT]`): for `v ≡ 1` — the classical discounted case; for any bounded `v`; and, with unbounded `v`, for models of discounted-MDP form such as the countable-state problem of ADP3 Exercise 2.4 (p. 116), because there `T_μ(J + c e) = T_μ J + αc e`. The counterexample necessarily uses an `H` that is not of that form (the factor `3/2`, compensated by the weight `2^x`).
- **What is not affected.** The first assertion `J*(x) = inf_μ J_μ(x)`; the claim `J* = inf_π J_π` on p. 58.
- **Severity.** `statement-false-as-written`.
- **Reviewer verdict.** CONFIRMED WITH CHANGES (P0 review: counterexample and Lean theorem sound, severity right; asked for the lemmas on the book's full hypotheses and for the scope note — both added).

## A-002 — Real-valuedness of `T J` is needed only on `B(X)`; "`T J ∈ B(X)`" is redundant

- **Source statement.** ADP3 footnote ‡, p. 5: `H`, `T_μ J`, `T J` are real-valued for all `J ∈ R(X)` (Ch. 1–2). Assumption 2.1.2, first sentence: `T_μ J` and `T J` belong to `B(X)` for `J ∈ B(X)`.
- **Lean statement.** Field `bddBelow_H` of `Model.Contractive`: for `J ∈ B(X)` and every `x`, `{H(x,u,J) : u ∈ U(x)}` is bounded below. There is no field for "`T J ∈ B(X)`": it is the theorem `Model.Contractive.T_mem`, derived from `Tμ_mem` and `bddBelow_H` by `Model.isWBdd_T_of_isWBdd_Tμ` — `[LEAN]`.
- **Extra hypotheses.** None; the Lean hypothesis is weaker than the book's (only `J ∈ B(X)`).
- **Gap.** None in the source: the assumption is stated explicitly. Recorded because (i) in Lean the hypothesis cannot stay implicit — without it the real infimum is a junk value and "`T J ∈ B(X)`" would be a statement about junk values; (ii) one of the two memberships listed in Assumption 2.1.2 is implied by the other given real-valuedness (the Reviewer's observation; an earlier remark of the Builder in `DEFINITIONS.md` claimed the opposite and was wrong).
- **Severity.** `cosmetic`. **Reviewer verdict.** CONFIRMED WITH CHANGES (label changed from `implicit-but-standard`; redundant field removed).

## A-003 — `α = 0` is admitted

- **Source statement.** Assumption 2.1.2: "for some `α ∈ (0,1)`". **Lean:** `0 ≤ α`, `α < 1`.
- **Gap.** None; no argument in Ch. 2 uses `α > 0`. **Severity.** `cosmetic`. **Reviewer verdict.** CONFIRMED.

## A-004 — Monotonicity is used only on `B(X)`

- **Source statement.** Assumption 2.1.1 quantifies over `J, J′ ∈ R(X)`. **Lean:** Layer C theorems will assume `M.MonotoneOn {J | IsWBdd v J}`; `Model.Monotone` implies it.
- **Gap.** None in the direct results. It matters for Prop. 2.1.3 (A-005). **Severity.** `cosmetic`. **Reviewer verdict.** CONFIRMED.

## A-005 — ADP3 Prop. 2.1.3: condition (2.2) does not give back all of Assumptions 2.1.1–2.1.2

- **Source statement.** ADP3 Prop. 2.1.3, p. 59 (PDF p. 75): Assumptions 2.1.1 and 2.1.2 hold **if and only if** `J ≤ J′ + c v ⇒ T_μ J ≤ T_μ J′ + α c v` for all `J, J′ ∈ B(X)`, `μ`, `c ≥ 0` (2.2).
- **Gap ("if" direction).** (2.2) yields monotonicity on `B(X)` (`c = 0`) and the inequality (1.8) (`c = ‖J′ − J‖`). It does not yield (i) `T_μ J ∈ B(X)` and `T J ∈ B(X)` — the first sentence of Assumption 2.1.2 — nor (ii) monotonicity for `J, J′ ∉ B(X)`.
- **Counterexample to the literal "if".** `X = ℕ`, `v ≡ 1`, one control, `H(x,u,J) = x + αJ(x)`: (2.2) holds, `T_μ 0 = (x ↦ x) ∉ B(X)`. `[PROOF-DRAFT]` (hand).
- **Extra hypothesis / repaired statement.** Assume `T_μ` and `T` map `B(X)` into `B(X)` (with `T J` real-valued); then [monotonicity on `B(X)` ∧ (1.8)] ⇔ (2.2). Proposal S-2.
- **Also implicit.** The "only if" proof uses `‖v‖ = 1`, which needs `X ≠ ∅` (ADP3 App. A.2 makes this a convention), and a policy through each `(x,u)` (choice).
- **What is not affected.** Only the "only if" direction is used later (Props. 2.1.4, 2.4.4; Lemmas 2.5.1–2.5.4).
- **Lean statement.** `Model.Contractive.Tμ_le_Tμ_add` ("only if") and the constructor `Model.Contractive.of_one_sided` ("if", in the repaired form) — `[LEAN]`, not frozen. The Reviewer checked that the two combine into a single equivalence.
- **Severity.** `statement-false-as-written`. It concerns the "if" direction only and is the weakest of the five findings with this label: the missing hypothesis (`T_μ` maps `B(X)` into itself, and `T J` is real-valued) is one a reader would supply. **Reviewer verdict.** CONFIRMED WITH CHANGES (counterexample valid; asked for a single severity label).

## A-006 — Misprints (no mathematical consequence)

| Where | Printed | Should read | Verification |
|---|---|---|---|
| ADP3 p. 75, first display (proof of Prop. 2.4.4) | `… + (ε + αδ) e` | `… + (ε + 2αδ) v` | page |
| ADP3 p. 54, first sentence of §2.1 | assumptions "of Section 1.3" | Section 1.2.2 | page |
| ADP3 Example 4.3.3, p. 259 | `(T^k J̄)(x) = min{1, (1 + 2^{k−1}) x}` | `min{1, (2^k − 1) x}` (`k = 1`: `min{1,x}`; `k = 3`: `min{1,7x}`) | hand (recursion `c ↦ 1 + 2c`) |
| ADP3 Example 1.2.6, p. 16 | `ρ_μ = max_x P{x_n ≠ 0 | …}` | `x_n ≠ t` | transcriber |
| ADP3 p. 185 | "the first variant of the blackmailer Example 3.4.2" | Example 3.4.2 is the third variant with `c = 0` | page (Reviewer) |
| ADP3 p. 253, proof of Prop. 4.3.10 | cites Prop. 4.3.4 for `J_μ = T_μ J_μ` under D | Prop. 4.3.7 (or 4.3.1) | page (transcriber, Reviewer) |

Not a misprint but a notational trap: NDP Example 6.4 and ADP3 Prop. 2.4.3 use the letters `ε` and `δ` with swapped roles (`DEFINITIONS.md` C8).

**Severity.** `cosmetic`. **Reviewer verdict.** CONFIRMED WITH CHANGES (four misprints confirmed on the pages; the `ε`/`δ` row moved out of the table).

## A-007 — ADP3 Prop. 4.4.4(d) drops `J̄ ≤ J`

- **Source statement.** ADP3 Prop. 4.4.4(d), p. 272 (PDF p. 288), a summary of Prop. 4.3.14: under Assumption I and compact level sets, "`T^k J → J*` for all `J ∈ E(X)` with `J ≤ J*`".
- **Gap.** Prop. 4.3.14 (p. 257) has `J̄ ≤ J_0 ≤ J*`. Without the lower bound the claim fails.
- **Counterexample.** `X = {0}`, `U = {0}`, `H(0,0,J) = J(0)`, `J̄ = 0`. Assumption I holds (`α = 1` in part (c)); all level sets are finite; `J* = 0`. For `J ≡ −1 ≤ J*`: `T^k J = −1` for all `k`. `[PROOF-DRAFT]` (hand).
- **Extra hypothesis.** `J̄ ≤ J`. (The restatement also says "for all `k`" where Prop. 4.3.14 has "for all `k` greater than some `k̄`"; that is a strengthening of the hypothesis and harmless.)
- **T1 consequence.** I3 is formalized from Prop. 4.3.14.
- **Severity.** `statement-false-as-written` (of the restatement). **Reviewer verdict.** CONFIRMED.

## A-008 — ADP3 Prop. 4.4.3(a) and two remarks drop `J′ ≤ J̄`

- **Source statements.** (i) Prop. 4.4.3(a), p. 271 (PDF p. 287): for an `S`-regular collection `C` with `J*_C ≤ J̄`, "for all `J′ ∈ E(X)` with `J′ ≤ T J′`: `J′ ≤ liminf_k T^k J̄ ≤ limsup_k T^k J̄ ≤ J*_C`". (ii) The remark after it: if `J* ≤ J̄` and `J*` is a fixed point of `T`, "for every other fixed point `J′` of `T` we have `J′ ≤ J*`". (iii) §4.3.2, p. 256, a similar unrestricted sentence about fixed points.
- **Gap.** The proof of (i) applies Prop. 4.4.1(b) with `J = J̃ = J̄`, which requires `J′ ≤ J̄`.
- **Counterexample.** Same model as A-007 (`T` = identity), `S = {J̄}`, `C` = all policy-state pairs: `C` is `S`-regular, `J*_C = J* = 0 ≤ J̄`. `J′ ≡ 1` satisfies `J′ ≤ T J′` and is a fixed point, but `J′ > 0 = lim T^k J̄ = J*`. `[PROOF-DRAFT]` (hand).
- **Extra hypothesis.** `J′ ≤ J̄`.
- **T1 consequence.** None for the targets: Props. 4.3.3 and 4.3.6 carry the restriction.
- **Severity.** `statement-false-as-written`. **Reviewer verdict.** CONFIRMED. (Note: Prop. 4.4.3 is a new proposition about `S`-regular collections, not a restatement of §4.3.)

## A-009 — ADP3 Prop. 3.5.4(b): value iteration under the weak SSP conditions need not converge linearly

- **Source statement.** ADP3 Prop. 3.5.4(b), p. 184 (PDF p. 200): under the weak SSP conditions (Assumptions 3.5.1, 3.5.2, 3.5.4), "the VI sequence `{T^k J}` converges linearly to `Ĵ`" from any real `J ≥ Ĵ`. "Linear" is the rate of Prop. 3.2.2, eq. (3.11): `‖T J − J*_S‖ ≤ β‖J − J*_S‖` with `β < 1`.
- **Gap (verified on the page by Builder and Reviewer).** The proof obtains the rate from Prop. 3.2.2 "and the existence of an optimal proper policy to be shown in part (c)". Part (c) is an "if and only if" characterization and shows no existence; p. 185 itself states that under the weak conditions an optimal proper policy may fail to exist when the control space is infinite.
- **Counterexample: the book's own Example 3.4.2** (pp. 176–177; third variant of the blackmailer problem with `c = 0`). One non-terminal state, `U(1) = [0,1]`, `H(1,u,J) = −u + u² + (1−u)J`, so `T J = min_{0≤u≤1} {−u + u² + (1−u)J}`. Assumption 3.5.1: every `u > 0` is proper. Assumption 3.5.2: `[0,1]` compact, `g(1,u) = −u + u²` and `p₁₁(u) = 1−u` continuous. Assumption 3.5.4: `J* = −1`. `Ĵ = −1`, not attained (`J_μ = u − 1` for `μ ≡ u > 0`). For `J ∈ [−1,1]` the minimizer is `u = (1+J)/2` and `T J = J − (1+J)²/4`; with `e_k = T^k J + 1`: **`e_{k+1} = e_k − e_k²/4`**, hence `e_{k+1}/e_k → 1` and `k e_k → 4`. No `β < 1` works. `[PROOF-DRAFT]` (hand: Builder and Reviewer independently); `[NUMERICAL]`: `k e_k = 3.9997` at `k = 2·10⁵`, grid evaluation of `T` agrees with the closed form to 6 digits.
- **Charitable reading.** None found: the statement has no proviso, and the book's own remark on p. 185 places this example under the weak SSP conditions.
- **Extra hypothesis.** Existence of a proper policy that is optimal within the class of proper policies. This is automatic when every `U(x)` is finite (short argument through the `δ`-perturbed problems; not written out).
- **T1 consequence.** None for the targets: IM2 in `AGENTS.md` is stated under the *strong* SSP conditions (Prop. 3.5.2), which A-009 does not touch.
- **Severity.** `statement-false-as-written` (for infinite `U(x)`). **Reviewer verdict.** CONFIRMED WITH CHANGES (upgraded from "candidate / genuinely-missing"; the identification with Example 3.4.2 and the check of the three assumptions are in the review, Finding 5).

## A-010 — ADP3 Prop. 3.4.1: continuity condition applied outside its stated scope (candidate)

- **Source statement.** ADP3 Prop. 3.4.1, pp. 172–174; same step in the SIAM 2017 paper, Prop. 6.5(b).
- **Gap (transcriber).** Condition (4) is assumed for sequences in `S`, but the proof applies it to `{Ĵ_{δ_m}}`, which is not assumed to lie in `S`. In the book's applications (`S = R(X)` for SSP; quadratic `S` for LQ) the missing membership holds.
- **Severity.** `genuinely-missing` (candidate; it is not known whether the statement fails without it). To be settled at G4. **Reviewer verdict.** CONFIRMED as a proof gap (seen on pp. 172–174).

## A-011 — LQ: what "stable" means, and which hypotheses the classical results carry

- **Sources.** *Lessons from AlphaZero* §3.3, §4; the Newton paper §3.2; DPOC Vol. II Ch. 4 §4.3; the 1987 DP book §2.1; ADP3 §3.5.4; arXiv:1712.06659 Example 1.1 (details in `definitions/LQ.md`).
- **Findings (transcriber).** (i) "Stable policy" is defined by finite cost; this coincides with Schur stability of `A + BL` only if `Q ≻ 0` (or under a detectability condition). (ii) The Riccati/PI results are stated under three different hypothesis sets (controllable + observable; stabilizable + detectable; `Q ≻ 0` and a stabilizing gain exists). The only fully proved local version is the first. (iii) For matrix policy iteration, stability of every iterate, convergence of the gains and the quadratic rate are asserted or cited, not proved, in the local sources. (iv) The identity LQ4 does not occur in the Bertsekas sources.
- **T1 consequence.** T1's standing hypotheses `Q ≻ 0`, `R ≻ 0` make (i) harmless; LQ1–LQ4 are to be proved directly (risk R-3 in DESIGN.md).
- **Severity.** `implicit-but-standard`. **Reviewer verdict.** NOT REVIEWED.

## A-012 — Remaining candidate findings from the transcription pass

Not yet re-checked by the Builder or the Reviewer; each will be processed when its layer reaches the statement-freeze gate. Full text, with confidence levels, at the end of each file.

| File | Items | Nature |
|---|---|---|
| `definitions/N.md`, "Candidate assumption findings" | F1–F14 (F4, F5, F7 are promoted above as A-007, A-008, A-006) | Example 4.2.3 does not violate Assumption 4.2.1 as literally stated (F1); proofs by reference whose hypotheses do not literally match (F3, F9); wrong cross-references in the proof of Prop. 4.3.10 (F8); a D-pathology quoted with parameters that do not satisfy D (F6); λ-PI operator applied outside its domain (F11); Assumption D permits `J̄ = +∞` (F12); silent use of choice (F13) |
| `definitions/SC.md`, "Candidate assumption findings" | 1–19 (1 and 2 are promoted above as A-009, A-010) | Book vs. SIAM-paper discrepancies in hypothesis lists and in the definition of `R_b(X)` (5–8); proof of Prop. 3.5.6 incomplete when `b_μ` has zero components (9); `J̄` unspecified for the affine monotonic model (10); two versions of the SSP model (13); results quoted without proof (14); `S`-regularity of terminating policies argued only on `X*` (15) |
| `definitions/LQ.md`, "Candidate assumption findings" | 1–11 (1 is the LQ7 refutation, see `CLAIMS.md`; 2–4, 6 are summarized in A-011) | Scalar quadratic-rate claim rests on a statement the book says it does not prove (5); domain of the Newton-step identity (7); region of stability vs. region of convergence (8); uniqueness of the nonnegative Riccati solution needs `q > 0` (9) |

## A-013 — The cost `J_π` of a nonstationary policy can be `+∞` under the contraction assumption

- **Source statement.** ADP3 p. 58 (PDF p. 74): `J_π(x) = limsup_k (T_{μ₀} ⋯ T_{μ_k} J̄)(x)` with `J̄ ∈ B(X)`, and the claim `J*(x) = inf_{π∈Π} J_π(x)`.
- **Observation.** Assumption 2.1.2 gives `T_μ J ∈ B(X)` for each `μ` but no bound on `‖T_μ J‖` that is uniform in `μ`. For a nonstationary `π` the sequence can therefore be unbounded above and `J_π(x) = +∞`. Example (Reviewer): one state, `U = ℕ`, `H(x,u,J) = 1 + u + J(x)/2`, `v ≡ 1`, `α = 1/2`, `π = (μ_k ≡ 2^k)`: `(T_{μ₀} ⋯ T_{μ_{N−1}} 0)(x) ≥ N`, while `J* = 2`.
- **Is the source wrong?** No. The book's `limsup` lives in `[−∞, ∞]` and an infimum ignores `+∞`. But nothing in Ch. 2 says that `J_π` may be infinite, and `DEFINITIONS.md` (CONV-4) had wrongly recorded that Ch. 1–2 are purely real-valued.
- **Why it is logged.** A real-valued `Filter.limsup` returns the junk value `0` for a sequence that is unbounded above. With the first design (`Model.Jπ` at `V = ℝ`) the planned statement "`J* = inf_π J_π`" was **false in Lean**: in the example above the junk value `0` lies below `J* = 2`. Found independently by the Builder (while drafting the C3 statements) and by the Reviewer, who machine-checked `Jopt ≠ Jstar` for the old definitions (`REVIEWS/P0_review.md`, Appendix A.2). Nothing had been frozen.
- **Lean statement.** `Model.JπE`, `Model.JoptE` take the `limsup` in `EReal`; `Model.Jπ`, `Model.Jopt` now require a complete lattice and can no longer be instantiated at `ℝ`.
- **Extra hypotheses.** None. **Severity.** `implicit-but-standard`. **Reviewer verdict.** Raised by the Reviewer as Finding 2 (major, against the old design); the fix follows its recommendation.

## A-014 — Results that hold under weaker hypotheses than printed, or with a sharper constant

None of these is an error in the source: the printed statements are true. They are recorded because the Lean theorems are stated in the stronger form, and because they show which hypotheses each result really uses. Each item is a proved theorem (`[LEAN]`) unless marked otherwise; the observations come from the proof agents. Review R2 confirmed the rows on (2.7), on `δ, ε`, on Example 2.2.1 and on the two LQ rows. Review R3 confirmed the rows on Chapters 3 and 4; it found that three of them were not yet theorems of the library (the reductions were visible only in the proofs), and supplied the lemmas that now state them.

| Source | What the Lean theorem shows | Lean |
|---|---|---|
| ADP3 Prop. 2.2.1, eq. (2.7): `‖J_μ̄ − J*‖ ≤ (2/(1−α))‖T J̃ − J̃‖` | The proof through (2.5) and Prop. 2.1.1(d) gives the constant `2α/(1−α)`, smaller by the factor `α` | `Contractive.norm_Jμ_sub_Jstar_le_of_greedy'` (stated with the book's constant; the sharper one is `norm_Jμ_sub_Jstar_le_of_greedy''`) |
| ADP3 Props. 2.3.2, 2.4.3, 2.4.4: "`δ` and `ε` are some scalars" | No sign condition is needed; `δ, ε ≥ 0` follow from the hypotheses | `Contractive.approxVI_*`, `approxPI_*` |
| ADP3 Example 1.2.2: `|g(x,u,y)| ≤ B` | The sign of `B` is irrelevant; `X` may be empty. (That only the averaged form `Σ_y p_xy(u)|g(x,u,y)| ≤ B` is needed is `[PROOF-DRAFT]`: `FiniteMDP` assumes the pointwise bound and no theorem states the weaker form) | `FiniteMDP.contractive` |
| ADP3 Example 2.2.1: `ε > 0` | `ε ≥ 0` suffices | `LookaheadTight.norm_Jμ_stay_sub_Jstar` |
| ADP3 Def. 3.2.2 | `S ≠ ∅` (stated in the text, not in the box) is forced by regularity; `J̄ ∈ S` is never needed | `Model.IsRegular.nonempty` |
| ADP3 Prop. 3.2.1(a) | The bound `J′ ≤ J*_S` needs only `J′ ≤ T J′` (not a fixed point) and does not use the standing hypothesis that `J*_S` is a fixed point of `T`; uniqueness in `W_S` uses neither that hypothesis nor `W_S ≠ ∅`. Prop. 3.2.9 is the special case `J̃ = J`. **Not a discovery of the formalization:** the book prints these stronger forms itself, for collections of policy-state pairs, as Props. 4.4.1(b) and 4.4.2(a) (pp. 266–268) | `Model.le_JstarS_of_le_T`, `eq_JstarS_of_isFixedPt_of_mem_wellBehavedRegion` |
| ADP3 Prop. 3.2.1(c) | Monotonicity is not used in either direction | `Model.isRegularOptimal_iff_Tμ_eq_T` |
| ADP3 Prop. 4.3.1 (case I) | Uses only parts (a) (the inequality) and (b) of Assumption I; neither `J̄ > −∞` nor I(c) | `Model.Jμ_eq_Tμ_Jμ_of_le_of_tendsto` (the Reviewer's lemma; `AssumptionI.Jμ_eq_Tμ_Jμ` is the printed form) |
| ADP3 Prop. 4.3.4 (derived in the book from Prop. 4.3.3, which needs I(c)) | The first assertion needs no I(c) (`Model.Jμ_eq_Tμ_Jμ_of_le_of_tendsto`); the comparison half needs only monotonicity. Likewise the comparison halves of Props. 4.3.6, 4.3.7 need no part of Assumption D | `Monotone.Jμ_le_of_Tμ_le`, `Monotone.le_Jopt_of_le_T`, `Monotone.le_Jμ_of_le_Tμ` |
| ADP3 p. 247: `J* ≥ T J*` | Holds under I(a) (the inequality) and I(b) alone; and under Assumption D by a different route than the book's (directly from `J_π = T_{μ₀} J_{π₁}`, without Prop. 4.3.5) | `Model.T_Jopt_le_of_le_of_tendsto`, `AssumptionD.T_Jopt_le` |
| ADP3 Prop. 4.3.10, proof p. 253 | Uses `J_μ ≤ J̄` without saying so (true under D(a)) | `AssumptionD.Jμ_le_Jbar` |
| LQ: completion of squares | Needs `K` symmetric and `R + BᵀKB` invertible; neither `K ⪰ 0` nor stability. (With a singular `R + BᵀKB`, Mathlib's matrix inverse is `0` and the formulas for the gain and the Riccati map are junk values — the hypothesis is not optional) | `LQ.Data.policyOp_eq_riccati_add` |
| LQ: Lyapunov test | `P ⪰ 0` suffices in "`P − MᵀPM ≻ 0` ⇒ `M` Schur stable" (`P ≻ 0` is then automatic) | `LQ.schurStable_of_lyapunov` |

**Severity.** `cosmetic`. **Reviewer verdict.** R2: rows in its scope confirmed, except the Example 1.2.2 row (relabelled). R3: all seven rows on Chapters 3–4 confirmed as mathematics; three were not Lean statements (now added); the Prop. 3.2.1(a) row is not an observation about the book (now said).
