# R3 review — extended-real foundations (`Basic/Order.lean`, `Semicontractive/Regular.lean`, `Noncontractive/Assumptions.lean`)

| | |
|---|---|
| Date | 2026-12-27 |
| Reviewer | Fresh-context sub-agent (Claude Code, model `claude-fable-5-2`). Wrote none of the reviewed material. No web access used |
| State reviewed | Working tree on top of commit `7a9d8bc`. The three files were **untracked** at review time (`git status`: `??`). SHA-256 prefixes, unchanged from my first to my last check: `Order.lean` `2b95175f0675da18`, `Regular.lean` `1ac54dabcf23dec5`, `Assumptions.lean` `525a63c4f8f92f10` |
| Concurrent edits | Other processes edited the tree while I worked. `Basic/Model.lean` changed at 13:20 (one docstring of `JoptE`, outside what I compared; prefix `12a361a6e16e3363` → `4cf1173cb1a9a226`). `ASSUMPTIONS_LOG.md` and `CLAIMS.md` changed at 13:20; the quotations and line numbers below were re-read after that. `REVIEWS/R2_statements_review.md` appeared during the review; I read only its header and its remark on A-014 |
| Toolchain | Lean 4.37.1, Mathlib `58f6e1a` (as pinned). Library was already built; the `.olean` files of the three modules are newer than their sources. `lake build`, `lake update`, `lake clean` and `scripts/hygiene.sh` (it runs `lake build`) were **not** run |
| Files changed by this review | Only this file |

**Subject.** Statement fidelity of the three files against Bertsekas, *Abstract Dynamic Programming*, 3rd ed. 2022 ("ADP3"). According to my brief the statements were written by the proof agent itself and no human has approved them.

**What I did.**

- Read `Order.lean`, `Regular.lean`, `Assumptions.lean` and `Basic/Model.lean` in full.
- Read the following pages of the book **on the rendered PDF page** (printed page = PDF page − 16): pp. 5–7, 55–58, 142–148, 153–155, 158, 164, 172–173, 222–223, 233–235, 241–253, 257, 266–268, 377–380. Every definition and every theorem that cites a numbered result was compared with the page, not with the transcriptions. `definitions/N.md` (all) and `definitions/SC.md` (lines 1–625 of 760) were read as secondary material only.
- Lean: `lake env lean` on each of the three files; `#print axioms` for 23 declarations; `#lint in AbstractDP`; nine scratch files of my own (signature and axiom queries, lint, sanity instances, equivalence checks, one counterexample, re-proofs under weaker hypotheses, a test of a proposed fix). The scratch directory is `<session scratch directory>`; because it is not durable, the five files that carry evidence are reproduced in the Appendix.
- Looked at how the results are summarized elsewhere: `CLAIMS.md` L-18 to L-21, `ASSUMPTIONS_LOG.md` A-014, `docs/BOOK_MAP.md` rows SC0–SC3 and N, `paper/abstractdp.tex` (one paragraph). Only these rows.

**Labels used below.** **[PAGE]** = read by me on the rendered page. **[LEAN-scratch]** = compiled by me against the built library with exit code 0 and no `sorry` warning; for the named theorems `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. **[PROOF-DRAFT]** = hand argument of mine, not machine-checked.

---

## Verdict

**ACCEPT WITH REQUIRED CHANGES.**

The Lean content is accepted as it stands: I found **no definition and no theorem in the three files that misstates the book**, none that is vacuous, none that is weaker than its source, and none that depends on a junk value or on `EReal`'s `⊤ + ⊥ = ⊥`. Ten theorem groups are stronger than the printed statements; each of them is a real strengthening (nothing was dropped or re-read) and each is declared as such in its docstring or in the comment that heads its section.

The required changes are about what is **claimed about** these theorems.

Required before the statements are frozen or advertised:

1. **(major, Finding 1)** `ASSUMPTIONS_LOG.md` A-014 labels three hypothesis reductions as `[LEAN]` and "stated in the stronger form", and refers them to this review: Prop. 4.3.1, the first assertion of Prop. 4.3.4, and `T J* ≤ J*` (p. 247), each without `J̄ > −∞` and without I(c). The cited Lean theorems take the full bundle `AssumptionI`. The reductions are true (I proved them, Appendix A.1) but no statement in the repository says so. Add the three unbundled lemmas, or relabel the rows `[PROOF-DRAFT]` as was done for the Example 1.2.2 row.
2. **(major, Finding 2)** `CLAIMS.md` L-19(c) omits the hypothesis `J*_S ∈ S` and L-20 omits the continuity condition (3.16). Both hypotheses are in the Lean theorems and in the book, and both informal claims are false without them (machine-checked counterexample for the first, hand counterexample for the second). Reword.

Recommended (minor): Findings 3–6. Notes: Findings 7–9.

There is no blocking finding.

---

## Findings

### Finding 1 — major — three `[LEAN]` hypothesis reductions have no Lean statement

- **Location.** `ASSUMPTIONS_LOG.md` A-014, rows "ADP3 Prop. 4.3.1", "ADP3 Prop. 4.3.4", "ADP3 p. 247" (lines 160–162) and the paragraph above the table (line 149). Docstrings in `Noncontractive/Assumptions.lean`: `AssumptionI.Jμ_eq_Tμ_Jμ` (367–375), `AssumptionI.T_Jopt_le` (377–385), `AssumptionI.Jμ_eq_Tμ_Jμ_and_forall_Jμ_le` (387–398), `Jμ_eq_Tμ_Jμ_of_assumptionI_or_assumptionD` (559–567).
- **What is wrong.** A-014 says: "They are recorded because the Lean theorems are stated in the stronger form … Each item is a proved theorem (`[LEAN]`) unless marked otherwise … the rows on Chapters 3 and 4 are the subject of review R3." For the three rows above this is not so, and they are not marked otherwise. The row for Prop. 4.3.1 reads "Uses only parts (a) (the inequality) and (b) of Assumption I, resp. D; neither `J̄ > −∞` nor I(c)" and cites `AssumptionI.Jμ_eq_Tμ_Jμ`, whose signature is `(hI : M.AssumptionI Jbar) (hM : M.Monotone) (μ : M.Policy)`. `AssumptionI` contains `bot_lt_Jbar` and `exists_alpha`. So the Lean *statement* is Prop. 4.3.1 exactly as printed (FAITHFUL, not STRONGER); that two fields are unused can only be seen by reading the proof. The same holds for `AssumptionI.isLeast_Jμ` (first half) and `AssumptionI.T_Jopt_le`. The docstrings in the Lean file are worded correctly ("only parts (a), (b) … are used"); the over-claim is in the log.
  Also, "resp. D; neither `J̄ > −∞` nor I(c)" is empty for D: Assumption D has no such parts.
- **Evidence.** Signatures (source). The fields `bot_lt_Jbar` and `exists_alpha` occur only in `bot_lt_Jπ`, `bot_lt_Jopt`, `bot_lt_T_of_le` (hence `AssumptionI.exists_policy_Tμ_le_T_add`) and `exists_alpha_Tμ_T` (grep). **The reductions themselves are true:** [LEAN-scratch] `R3w.Jπ_eq_Tμ_Jπ_tail_weak`, `R3w.Jμ_eq_Tμ_Jμ_weak`, `R3w.T_Jopt_le_weak` (Appendix A.1) prove `J_π = T_{μ₀} J_{π₁}`, `J_μ = T_μ J_μ` and `T J* ≤ J*` from monotonicity, `J̄(x) ≤ H(x,u,J̄)` and I(b) alone.
- **Fix.** Add the three lemmas of Appendix A.1 to the library (they are the existing proofs with the bundle replaced by the two hypotheses used), make the `AssumptionI.*` versions one-line corollaries, and cite the new names in A-014. Alternatively split the structure (`AssumptionI` extending a two-field structure). If neither is done, mark the three rows `[PROOF-DRAFT]` ("no theorem states the weaker form"), as the Example 1.2.2 row of the same table now is. Delete "resp. D" from the Prop. 4.3.1 row.
- **R3 verdict on the seven A-014 rows about Chapters 3 and 4.**

  | Row | Verdict |
  |---|---|
  | Def. 3.2.2 | Confirmed. `IsRegular.nonempty` is the statement; `J̄ ∈ S` is a hypothesis of nothing in `Regular.lean` |
  | Prop. 3.2.1(a) | Confirmed as Lean statements (`le_JstarS_of_le_T`, `eq_JstarS_of_isFixedPt_of_mem_wellBehavedRegion`). Not an observation about the book: it prints these forms as Props. 4.4.1(b), 4.4.2(a) (Finding 4) |
  | Prop. 3.2.1(c) | Confirmed. `isRegularOptimal_iff_Tμ_eq_T` and both implications have no `hM` |
  | Prop. 4.3.1 | True [LEAN-scratch A.1]; **not a Lean statement of the repository**. "resp. D" is empty |
  | Prop. 4.3.4 | Comparison halves of 4.3.4, 4.3.6, 4.3.7: confirmed (`Monotone.Jμ_le_of_Tμ_le`, `le_Jopt_of_le_T`, `le_Jμ_of_le_Tμ` assume only `hM`). "A direct proof needs no I(c)" for the first assertion: true [LEAN-scratch A.1]; **not a Lean statement** (`AssumptionI.isLeast_Jμ` takes the whole bundle) |
  | p. 247, `J* ≥ T J*` | Under I(a),(b): true [LEAN-scratch A.1]; **not a Lean statement**. Under D(a),(b): that is all of Assumption D, so `AssumptionD.T_Jopt_le` is the statement; the observation is the route (no Prop. 4.3.5). Confirmed |
  | Prop. 4.3.10, proof p. 253 | Confirmed [PAGE]: the step "it follows that `J_μ ≤ J*`" applies the comparison assertion to `J′ = J_μ` and needs `J_μ ≤ J̄`, which the proof does not mention; `AssumptionD.Jμ_le_Jbar` supplies it |

### Finding 2 — major — `CLAIMS.md` L-19(c) and L-20 drop hypotheses that the Lean theorems have

- **Location.** `CLAIMS.md` lines 31–32.
- **What is wrong.**
  - L-19(c): "an `S`-regular `μ` is optimal among the `S`-regular policies iff `T_μ J*_S = T J*_S` (given that `J*_S` is a fixed point)". The Lean theorem `isRegularOptimal_iff_Tμ_eq_T` has the additional hypothesis `hS : M.JstarS S Jbar ∈ S`, and so has the book (Prop. 3.2.1(c), p. 147 [PAGE]: "If μ is S-regular, `J*_S ∈ S`, and `T_μ J*_S = T J*_S`, then …"). Without it the "if" direction is false, also for monotone models.
  - L-20: "under the weak PI property `J*_S` is a fixed point of `T` and `J_{μ^k} ↓ J*_S`; finitely many `S`-regular policies give an optimal one". The Lean theorems (`HasWeakPIProperty.isFixedPt_JstarS`, `IsPISeq.tendsto_Jμ_JstarS`, `IsPISeq.exists_isRegularOptimal`) all take `hcont : M.IsContinuousFromAboveOn S`, hypothesis (2) of Prop. 3.2.4 (eq. (3.16), p. 154 [PAGE]). Without it the first conclusion is false.
- **Evidence.**
  - [LEAN-scratch] `R3e.necessity_of_JstarS_mem` (Appendix A.2): one state, controls `ℕ`, `S = R(X)`, `J̄ = 0`; `H(x,0,J) = −∞` if `J(x) = −∞` and `0` otherwise; `H(x,n,J) = −n` for `n ≥ 1`. The model is monotone, the policies `μ ≡ n` are S-regular for all `n`, `J*_S ≡ −∞ ∉ S`, `T J ≡ −∞` so `J*_S` is a fixed point of `T`, the policy `μ ≡ 0` satisfies `T_μ J*_S = T J*_S`, and `J_μ = 0 ≠ J*_S`.
  - [PROOF-DRAFT] One state, `U = {1, 2, …}`, `J̄ = 1`, `S` = positive reals, `H(x,n,J) = max{1/n, J/2}` if `J > 0` and `−1` if `J ≤ 0` (monotone). Then `T_n^k J = max{1/n, J/2^k} → 1/n` for `J ∈ S`, so every policy is S-regular with `J_n = 1/n`; `T J = J/2` on `S`, attained by every `n ≥ 2/J`; `μ^k = 2^k` is a PI sequence of S-regular policies (weak PI property). `J*_S = inf_n 1/n = 0` and `(T J*_S) = −1 ≠ J*_S`. Condition (3.16) fails along `J_m = 2^{−m} ↓ 0`.
- **Fix.** L-19(c): "if `J*_S` is a fixed point of `T` and `J*_S ∈ S`, an `S`-regular `μ` is `𝓜_S`-optimal iff `T_μ J*_S = T J*_S` (`J*_S ∈ S` is needed only for 'if')". L-20: insert "and the continuity condition (3.16) (`IsContinuousFromAboveOn S`)" after "weak PI property"; say "every PI sequence of S-regular policies satisfies `J_{μ^k} ↓ J*_S`".

### Finding 3 — minor — the definitions of `Regular.lean` accept an arbitrary topology on the value type

- **Location.** `Semicontractive/Regular.lean`, header lines 12–18; `variable` line 77; `IsRegular` (89), `regularPolicies` (103), `JstarS` (111), `IsRegularOptimal` (115), `wellBehavedRegion` (124), `HasWeakPIProperty` (419), `IsContinuousFromAboveOn` (430). `[OrderTopology V]` is introduced only at line 198.
- **What is wrong.** The header says "everything in this file uses only that `V` is a complete linear order carrying its order topology, so the file is stated for such a `V`". The definitions are stated for a complete linear order with *any* `TopologicalSpace V`; `#check @Model.IsRegular` shows `[CompleteLinearOrder V] → [TopologicalSpace V] → …` and no `OrderTopology`. With a topology that is not the order topology `IsRegular` is not the book's notion.
- **Evidence.** [LEAN-scratch] Appendix A.4: with the indiscrete topology on `EReal`, the policy with `T_μ = id` (the S-irregular policy `μ′` of ADP3 Example 3.2.1, `S = R(X)`, `J̄ = 0`) satisfies `@Model.IsRegular Unit Unit EReal _ ⊤ …`. With the instance topology the same policy is proved irregular (Appendix A.3, `irreg_stay`).
- **Impact.** None for `EReal` and `ENNReal`: instance resolution supplies the order topology, and every theorem that uses convergence assumes `[OrderTopology V]`. The theorems proved before line 198 or under `omit [OrderTopology V]` (`IsRegular.T_Jμ_le`, `JstarS_le_Jμ`, `T_JstarS_le`, `isFixedPt_JstarS_iff`, `IsRegularOptimal.Tμ_eq_T`, …) are correct for any topology because they use only Definition 3.2.2(a).
- **Fix.** Either write `[OrderTopology V]` as an explicit instance binder in the signatures of `IsRegular` and `IsContinuousFromAboveOn` (a `variable [OrderTopology V]` line alone is not enough: Lean does not include an unused instance variable in a structure — I checked both variants; the explicit binder compiles and passes `#lint`), or correct the header: "the definitions take an arbitrary topology on `V`; they are the book's definitions when it is the order topology, which all theorems about convergence assume".

### Finding 4 — minor — the "weaker hypotheses" of Prop. 3.2.1(a) are printed in the book (Props. 4.4.1(b), 4.4.2(a))

- **Location.** `Regular.lean` lines 223–231 and docstrings of `le_JstarS_of_le_T` (252–257), `eq_JstarS_of_isFixedPt_of_mem_wellBehavedRegion` (275–278); `ASSUMPTIONS_LOG.md` A-014 row "ADP3 Prop. 3.2.1(a)" (line 158).
- **What is wrong.** These are presented as hypothesis reductions found by the formalization. The book states them itself for S-regular collections of policy–state pairs: Prop. 4.4.1(b), p. 266 [PAGE] (`J′ ≤ T J′`, `J′ ≤ J ≤ J̃ ∈ S` ⇒ `J′ ≤ liminf T^k J ≤ limsup T^k J ≤ J*_C`) and Prop. 4.4.2(a), p. 268 [PAGE] ("`J*_C` is the only possible fixed point of `T` within `W_{S,C}`", with no assumption that `J*_C` is a fixed point). Page 268 says that Prop. 4.4.2 "should be compared to Prop. 3.2.1, the stationary special case where `C = {(μ, x) | μ ∈ 𝓜_S, x ∈ X}`", and p. 266 that then `J*_C = J*_S`. Prop. 3.2.9 is the same fact for `J ∈ S`.
- **Evidence.** [PAGE] pp. 266–268. The Lean statements are correct; only the attribution is off. (`limsup_iterate_T_le_JstarS` already cites Prop. 4.4.1(a).)
- **Fix.** In the two docstrings and in the A-014 row, cite Props. 4.4.1(b) and 4.4.2(a) as the source of the stronger form; replace "in its strongest form" by "in the form of Prop. 4.4.1(b)". What remains an observation of the formalization is that Prop. 3.2.1(c) does not use monotonicity.

### Finding 5 — minor — docstring and naming imprecisions

1. `Regular.lean` 385–397, `IsRegular.Jμ_le_T_Jμ_of_Tμ_eq_T`. The docstring says "then `J_μ ≥ T J_μ ≥ J_ν`"; the theorem proves only `J_ν ≤ T J_μ` (the first inequality is `IsRegular.T_Jμ_le`). The name reads as "`J_μ ≤ T J_μ`", which is the opposite of what holds. Rename so that the two policies are distinguishable (e.g. `IsRegular.Jμ_le_T_Jμ_of_Tμ_eq_T` → `IsRegular.Jμ_improved_le_T_Jμ`); docstring: "then `J_ν ≤ T J_μ` (second inequality of (3.15))".
2. `Regular.lean` 223–225: "**Deviation from the source: none.**" is followed by three deviations (all strengthenings). Say "No hypothesis was added. Three parts are stated under weaker hypotheses than printed:".
3. `Order.lean` 415–420, `Monotone.le_Jopt_of_le_T`: "Its proof uses only the monotonicity assumption (neither part of Assumption D)". The *printed* proof (p. 250 [PAGE]) writes `J* = inf_π lim_N T_{μ₀}⋯T_{μ_{N−1}} J̄`, i.e. it uses D(a) to replace `limsup` by `lim`. The Lean proof bounds every term of the sequence instead. Say "the argument goes through with `limsup` in place of `lim`, using only monotonicity".
4. `Regular.lean` 187–190, `JstarS_mem_wellBehavedRegion_iff`: the docstring lists a third equivalent ("iff `J*_S ≤ J̃` for some `J̃ ∈ S`") that is not in the statement.
5. `Order.lean` 135–136, `Monotone.monotone_Tπ`: "(ADP3 p. 6, p. 58)". Neither page states that the composition is monotone; p. 58 uses it tacitly. Cosmetic.

### Finding 6 — minor — the in-file sanity examples are degenerate

- **Location.** `Regular.lean` 526–547; `Assumptions.lean` 571–586.
- **What is wrong.** Both use the one-state model with `H(x,u,J) = J(x)`. In `Regular.lean` the set is the singleton `S = {J̄}`. This shows that `IsRegular` and `AssumptionI ∧ AssumptionD` are inhabited, and nothing more: no S-irregular policy, no `S` with two elements, no computed `J*_S` or `W_S`, the hypotheses of Prop. 3.2.1 and of Prop. 3.2.4 are never instantiated together, and Assumption I is never checked for a model with a stage cost. (A policy with `T_μ = id` is S-regular for `S = {J̄}` and for no other `S`.)
- **Evidence / replacement.** [LEAN-scratch] Appendix A.3 formalizes ADP3 Example 3.2.1 (p. 148) and reproduces every value printed there: `μ` S-regular, `μ′` S-irregular, `𝓜_S = {μ}`, `J*_S = b`, `T J = min{b, J}`, `J*_S` a fixed point of `T`, `J* = min{b, 0}`; Props. 3.2.1(b), 3.2.4(a), 3.2.4(b) apply to it. Appendix A.5 proves `AssumptionI` for `H(x,u,J) = g(x,u) + J(f(x,u))` with real `g ≥ 0` (`α = 1`) and `AssumptionD` for `g ≤ 0`.
- **Fix.** Add these two as instances or tests (e.g. `Instances/ShortestPathOneState.lean`, `Instances/Deterministic.lean`).

### Finding 7 — note — process

`DECISIONS.md` D-020 keeps the purpose of the statement-freeze rule by having statements transcribed from `definitions/*.md` before they are proved and by forbidding proof agents to alter statements. For these three files the statements were written by the proof agent (my brief), so this review is the only independent check they have had. Its result is in the fidelity table. The statements are not frozen, and the files were not yet under version control when reviewed.

### Finding 8 — note — `EReal` addition and future instances

No sum of two extended reals occurs in the three files: every `+` on `EReal` has a coerced real summand (`J y + r`, `H x u J + α r`, `T J x + ε`; list obtained by stripping comments and searching for operators). For those, `EReal` and ADP3 App. A (p. 378 [PAGE]) agree: [LEAN-scratch] `⊤ + r = ⊤`, `⊥ + r = ⊥`. The conventions differ at `⊤ + ⊥` ([LEAN-scratch] `(⊤ : EReal) + ⊥ = ⊥`; the book has `∞ − ∞ = ∞`). This will matter when instances are built with an extended-valued stage cost or with expectations: such an `H`, written with Mathlib's `+`, is a different mapping from the book's on arguments where `∞ − ∞` occurs. For `H(x,u,J) = g(x,u) + J(f(x,u))` it is still monotone, so the abstract theorems apply to it, but statements comparing its `J*` with the book's need care. Worth one paragraph in `DESIGN.md` before IM2/IM3.

### Finding 9 — note — two results under Assumption D are not in the book in this form

`AssumptionD.Jπ_eq_Tμ_Jπ_tail` and the proof of `AssumptionD.T_Jopt_le` through it have no counterpart in ADP3, which obtains `J* ≥ T J*` under D from Prop. 4.3.5 (p. 250 [PAGE]). The docstrings say so. Both are true (machine-checked) and are marked NOT IN SOURCE / "different route" in the table.

---

## Fidelity table

Verdicts refer to the **Lean statement** against the printed statement, for `V = EReal`. "STRONGER" = fewer hypotheses or a stronger conclusion than printed, with nothing dropped. Monotonicity (Assumption 3.2.1 = 4.1.1) is a standing assumption of the book; where the Lean statement has no `hM`, that is noted.

### Definitions

| # | Lean | Source | Verdict | Note |
|---|---|---|---|---|
| 1 | `Model.Jπ` (`Model.lean`) | p. 6; Def. 3.2.1, p. 143; §4.1, p. 234 | FAITHFUL | `limsup` over `N` of `T_{μ₀}⋯T_{μ_{N−1}} J̄`; the book's index `k` (`k+1` maps) gives the same `limsup` (`Jπ_apply_eq_limsup_succ`). Composition order checked by unfolding `Tπ` |
| 2 | `Model.Jμ` | display after Def. 3.2.1, p. 143 | FAITHFUL | `limsup_k (T_μ^k J̄)(x)`; `J̄ ∈ E(X)` arbitrary |
| 3 | `Model.Jopt` | p. 143; p. 234 | FAITHFUL | infimum over all nonstationary policies |
| 4 | `Model.Monotone` | Assumption 3.2.1, p. 142; 4.1.1, p. 233 | FAITHFUL | |
| 5 | `Model.tail` | `π₁`, pp. 222, 247 | FAITHFUL | |
| 6 | `Model.THom`, `TμHom` | — | NOT IN SOURCE | bundling for `OrderHom`; no claim attached |
| 7 | `IsRegular` | Def. 3.2.2, p. 144 | FAITHFUL | three fields = (a) `J_μ ∈ S`, (a) `J_μ = T_μ J_μ`, (b) pointwise convergence for all `J ∈ S`. `J_μ = T_μ J_μ` is part of the definition in the book too. `S ≠ ∅` not required (as in the box). See Finding 3 for the topology |
| 8 | `IsIrregular` | Def. 3.2.2 | FAITHFUL | |
| 9 | `regularPolicies` | `𝓜_S`, p. 146 | FAITHFUL | the text says "nonempty `S`"; for `S = ∅` the set is empty |
| 10 | `JstarS` | eq. (3.9), footnote p. 146 | FAITHFUL | `⨅` over the empty family is `⊤`, the book's `J*_S ≡ ∞` |
| 11 | `IsRegularOptimal` | p. 146 | FAITHFUL | |
| 12 | `wellBehavedRegion` | eq. (3.10), p. 147 | FAITHFUL | |
| 13 | `IsPISeq` | eq. (3.13), p. 153 | FAITHFUL | property of a given sequence, as in Def. 3.2.3 ("a sequence `{μ^k}` that satisfies Eq. (3.13)") |
| 14 | `HasWeakPIProperty` | Def. 3.2.3, p. 154 | FAITHFUL | |
| 15 | `IsContinuousFromAboveOn` | eq. (3.16), p. 154 | FAITHFUL | "`J_m ↓ J` for some `J ∈ E(X)`" = antitone with `J = ⨅ m, J_m`; limit not required in `S` |
| 16 | `AssumptionI` | pp. 241–242 | FAITHFUL | (a) split into two fields, equivalent because `U(x) ≠ ∅` [LEAN-scratch A.6]; (b) with `J = ⨆ m, J_m`, equivalent to the printed form in both directions (`AssumptionI.tendsto_H`; converse [LEAN-scratch A.6]); side condition `J̄ ≤ J_m` for all `m`; (c) `∃ α > 0, ∀ r > 0, ∀ J ≥ J̄, ∀ x, ∀ u ∈ U(x)`, real `α`, `r`. Monotonicity not bundled (documented) |
| 17 | `AssumptionD` | p. 242 | FAITHFUL | (a), (b) only; no finiteness of `J̄`; side condition `J_m ≤ J̄` |

### Theorems

| # | Lean | Source | Verdict | Note |
|---|---|---|---|---|
| 18 | `T_apply_eq_iInf_Tμ`, `T_eq_iInf_Tμ` | p. 7 | FAITHFUL | |
| 19 | `Monotone.monotone_Tμ`, `T_mono`, `iterate_T_mono`, `iterate_Tμ_mono`, `iterate_T_le_succ`, `iterate_Tμ_le_succ_of_le_T` and duals | pp. 7, 55, 143 | FAITHFUL | |
| 20 | `Monotone.iterate_T_le_Tπ`, `iterate_T_le_iterate_Tμ` | p. 58; eq. (4.4), p. 235; pp. 148, 164 | FAITHFUL | |
| 21 | `Jμ_eq_Jπ_stationary`, `Jπ_apply_eq_limsup_succ` | pp. 143, 234 | FAITHFUL | |
| 22 | `limsup_eq_iSup_of_monotone`, `limsup_eq_iInf_of_antitone` | App. A.2, p. 380 | FAITHFUL | general lattice fact |
| 23 | `Monotone.Tπ_le_succ`, `monotone_Tπ_of_le`, `Jπ_eq_iSup`, `Jμ_eq_iSup` and duals | p. 242 (chains), p. 243 | STRONGER | only `J̄ ≤ T_μ J̄` (resp. `≥`), not `J̄ > −∞` |
| 24 | `Monotone.le_Jπ_of_le_T`, `le_Jopt_of_le_T` | Prop. 4.3.6, second assertion, p. 250 | STRONGER | no part of Assumption D. True: `J′ ≤ T^N J′ ≤ T^N J̄ ≤ T_{μ₀}⋯T_{μ_{N−1}} J̄` for all `N` |
| 25 | `Monotone.le_Jμ_of_le_Tμ` | Prop. 4.3.7, second assertion, p. 251 | STRONGER | no part of Assumption D |
| 26 | `Monotone.Jμ_le_of_Tμ_le` | Prop. 4.3.4, second assertion, p. 249 | STRONGER | no part of Assumption I. Consistent with Example 4.3.1, which concerns `T`, not `T_μ` |
| 27 | `IsRegular.nonempty`, `JstarS_eq_top`, `IsRegular.Jμ_mem_wellBehavedRegion` | p. 146 (footnote), p. 147 | FAITHFUL | |
| 28 | `IsRegular.T_Jμ_le` | eq. (3.14), p. 153 | FAITHFUL | no `hM` needed |
| 29 | `le_JstarS_of_isFixedPt` | Prop. 3.2.1(a), first sentence | STRONGER | standing hypothesis "`J*_S` is a fixed point of `T`" not assumed. Real strengthening; = Prop. 4.4.2(a), first sentence |
| 30 | `le_JstarS_of_le_T` | Prop. 3.2.1(a), first sentence | STRONGER | `J′ ≤ T J′` instead of `J′ = T J′`, no fixed-point hypothesis; = Prop. 4.4.1(b) (Finding 4) |
| 31 | `eq_JstarS_of_isFixedPt_of_mem_wellBehavedRegion` | Prop. 3.2.1(a), uniqueness | STRONGER | neither `J*_S = T J*_S` nor `W_S ≠ ∅`; = Prop. 4.4.2(a), second sentence |
| 32 | `isFixedPt_mem_wellBehavedRegion_iff`, `existsUnique_isFixedPt_mem_wellBehavedRegion` | Prop. 3.2.1(a), second sentence | FAITHFUL | hypotheses `hM`, `hfix`, `W_S ≠ ∅` |
| 33 | `IsRegular.limsup_iterate_T_le`, `limsup_iterate_T_le_JstarS` | proof of Prop. 3.2.1(b), p. 148; Prop. 4.4.1(a), p. 266 | FAITHFUL | stationary case of 4.4.1(a) |
| 34 | `tendsto_iterate_T_JstarS`, `tendsto_iterate_T_JstarS_pi` | Prop. 3.2.1(b) | FAITHFUL | pointwise convergence |
| 35 | `isRegularOptimal_of_Tμ_eq_T` | Prop. 3.2.1(c), first sentence | STRONGER | no `hM`. Hypothesis `J*_S ∈ S` kept; it is necessary [LEAN-scratch A.2] |
| 36 | `IsRegularOptimal.Tμ_eq_T` | Prop. 3.2.1(c), converse | STRONGER | no `hM` |
| 37 | `isRegularOptimal_iff_Tμ_eq_T` | Prop. 3.2.1(c) | STRONGER | no `hM` |
| 38 | `le_JstarS_of_mem_of_le_T` | Prop. 3.2.9, p. 164 | FAITHFUL | |
| 39 | `T_JstarS_le`, `isFixedPt_JstarS_iff` | footnote p. 164 | FAITHFUL | |
| 40 | `IsRegular.Jμ_le_T_Jμ_of_Tμ_eq_T` | eq. (3.15), p. 153 | FAITHFUL | statement is `J_ν ≤ T J_μ`; docstring and name imprecise (Finding 5.1) |
| 41 | `IsPISeq.Jμ_succ_le`, `IsPISeq.antitone_Jμ` | Prop. 3.2.3, p. 153 | FAITHFUL | |
| 42 | `IsPISeq.iInf_Jμ_eq_JstarS` | proof of Prop. 3.2.4, pp. 154–155 | FAITHFUL | |
| 43 | `HasWeakPIProperty.isFixedPt_JstarS` | Prop. 3.2.4(a) | FAITHFUL | hypotheses (1) and (2) |
| 44 | `IsPISeq.tendsto_Jμ_JstarS` | Prop. 3.2.4(b), first sentence | FAITHFUL | (1) is implied by the given sequence; conclusion = antitone and pointwise limit |
| 45 | `IsPISeq.exists_isRegularOptimal` | Prop. 3.2.4(b), second sentence | FAITHFUL | |
| 46 | `tendsto_iff_eq_iSup_of_monotone`, `tendsto_iff_eq_iInf_of_antitone` | App. A.2, p. 380 | FAITHFUL | |
| 47 | `exists_policy_Tμ_le`, `exists_policy_Tμ_le_T_add` | §4.1, pp. 233–234 | FAITHFUL | quantifier order `∀ J ε, ∃ μ, ∀ x`; both cases of the display |
| 48 | `Monotone.tendsto_H_iSup_iff`, `tendsto_H_iInf_iff` | — | NOT IN SOURCE | limit form ⇔ supremum form under monotonicity |
| 49 | `AssumptionI.tendsto_H`, `AssumptionD.tendsto_H` | I(b), p. 241; D(b), p. 242 | FAITHFUL | the printed form with a separate limit function |
| 50 | `AssumptionI.H_iSup`, `AssumptionD.H_iInf` | — | NOT IN SOURCE | supremum / infimum form |
| 51 | `AssumptionI.Jbar_le_Tμ`, `Jbar_le_T`, `monotone_Tπ`, `Jπ_eq_iSup`, `tendsto_Tπ`, `Tπ_le_Jπ`, `Jbar_le_Jπ`, `Jbar_le_Jμ`, `monotone_iterate_Tμ`, `Jμ_eq_iSup`, `tendsto_iterate_Tμ`, `monotone_iterate_T` | pp. 242, 243, 257 | FAITHFUL | |
| 52 | `AssumptionI.Jbar_le_Jopt`, `iterate_T_le_Jopt`, `bot_lt_Jπ`, `bot_lt_Jopt`, `bot_lt_T_of_le`, `exists_policy_Tμ_le_T_add` | p. 244 | FAITHFUL | |
| 53 | `AssumptionI.exists_alpha_Tμ_T` | I(c) as used on pp. 246–247 | FAITHFUL | the `T_μ` form is the book's use; the `T` form is an immediate consequence not printed |
| 54 | `AssumptionI.Jπ_eq_Tμ_Jπ_tail` | proof of Prop. 4.3.3, first display, p. 247; Exercise 3.1(2), p. 222 | FAITHFUL | |
| 55 | `AssumptionI.Jμ_eq_Tμ_Jμ`, `AssumptionD.Jμ_eq_Tμ_Jμ`, `Jμ_eq_Tμ_Jμ_of_assumptionI_or_assumptionD` | Prop. 4.3.1, p. 243 | FAITHFUL | **not** STRONGER: the statement takes the whole `AssumptionI` (Finding 1) |
| 56 | `AssumptionI.T_Jopt_le` | Prop. 4.3.3, first half of the proof, p. 247 | FAITHFUL | partial result (`J* ≥ T J*` only), declared as such; takes the whole `AssumptionI` |
| 57 | `AssumptionI.Jμ_eq_Tμ_Jμ_and_forall_Jμ_le` | Prop. 4.3.4, p. 249 | FAITHFUL | both assertions |
| 58 | `AssumptionI.isLeast_Jμ` | Prop. 4.3.4 restated | FAITHFUL | adds `J̄ ≤ J_μ` (p. 242) |
| 59 | `AssumptionD.Tμ_Jbar_le`, `T_Jbar_le`, `antitone_Tπ`, `Jπ_eq_iInf`, `tendsto_Tπ`, `Jπ_le_Tπ`, `Jπ_le_Jbar`, `Jopt_le_Jbar`, `antitone_iterate_Tμ`, `Jμ_eq_iInf`, `tendsto_iterate_Tμ`, `Jμ_le_Jbar`, `antitone_iterate_T` | p. 242; p. 249 | FAITHFUL | |
| 60 | `AssumptionD.Jπ_eq_Tμ_Jπ_tail` | — | NOT IN SOURCE | true; D-analogue of row 54 (Finding 9) |
| 61 | `AssumptionD.T_Jopt_le` | Prop. 4.3.6, `J* ≥ T J*`, p. 250 | FAITHFUL | partial result, declared; proof route differs from the book's (no Prop. 4.3.5) |
| 62 | `AssumptionD.Jμ_eq_Tμ_Jμ_and_forall_le_Jμ` | Prop. 4.3.7, p. 251 | FAITHFUL | both assertions |
| 63 | `AssumptionD.isGreatest_Jμ` | Prop. 4.3.7 restated | FAITHFUL | adds `J_μ ≤ J̄` |

**Counts (63 rows).** FAITHFUL 49 · STRONGER 10 · WEAKER 0 · WRONG 0 · NOT IN SOURCE 4.

**On the three "weaker hypotheses" claims named in my brief.**

- *Prop. 3.2.1(a) without "`J*_S` is a fixed point of `T`"*: the Lean statements (rows 29–31) really are strengthenings; nothing was dropped. They coincide with Props. 4.4.1(b)/4.4.2(a) of the book (Finding 4).
- *Prop. 4.3.1 without `J̄ > −∞` and without I(c)*: true as mathematics [LEAN-scratch A.1], but the Lean statement is the printed one (row 55). The claim lives in docstrings and in A-014 only (Finding 1).
- *Prop. 4.3.4 without I(c)*: second assertion — real strengthening, stated (row 26). First assertion — as for Prop. 4.3.1.

---

## Checks performed that found nothing

1. **Definitions against the rendered pages**, symbol by symbol: rows 1–17. In particular: `limsup` (not `lim`); `J̄` an arbitrary element of `E(X)`, not required in `S`; `J_μ = T_μ J_μ` is part of Definition 3.2.2 in the book and in Lean; `inf ∅ = ∞` (p. 378) = `⨅` over the empty family ([LEAN-scratch] `sInf ∅ = ⊤`); Assumption I: `−∞ < J̄(x)`, direction `↑`, side condition `J̄ ≤ J_m`, `α ∈ (0,∞)`, `r ∈ (0,∞)`, `J ≥ J̄` in (c); Assumption D: direction `↓`, side condition `J_m ≤ J̄`, no part (c).
2. **Pointwise convergence.** `∀ x, Tendsto (fun k => … x) atTop (𝓝 (… x))` in the order topology of `EReal` is the book's `J_k → J` (p. 142, p. 380), including limits `±∞`.
3. **Equivalence of the reformulations.** I(a) split in two fields; I(b) and D(b) with `⨆`/`⨅` in place of a separate limit function — both directions (`AssumptionI.tendsto_H`, `AssumptionD.tendsto_H` in the file; converses [LEAN-scratch A.6]).
4. **Junk values.** None: `T` is an infimum in a complete lattice over a nonempty subtype; `Jπ`, `Jμ` are `limsup`s in a complete lattice; `Jopt` is over a nonempty type; no real-valued `sInf`/`limsup`; no division except `1/ε` with `ε > 0` real.
5. **`EReal` arithmetic.** Finding 8: no sum of two extended reals anywhere in the three files.
6. **Vacuity.** [LEAN-scratch A.3] Book Example 3.2.1 with `S = R(X)`: one S-regular and one S-irregular policy, `𝓜_S`, `J*_S`, `T`, the fixed-point hypothesis and `W_S ∋ b+1` computed; Prop. 3.2.1(b) applied; the fixed point `b − 1 ≠ J*_S` of `T` below `J*_S` shows that the restriction to `W_S` is doing work; the weak PI property and (3.16) hold and Prop. 3.2.4(a), (b) apply; `J* = min{b, 0}` as printed on p. 148, and `J* < J*_S` for `b > 0`. [LEAN-scratch A.5] Assumption I for positive-cost and Assumption D for negative-cost deterministic models; Prop. 4.3.1 applies. [LEAN-scratch] under Assumption I every policy `μ` is S-regular for `S = {J | J̄ ≤ J ≤ J_μ}` — the generic file and the `EReal` file use the same instances; `tendsto_iterate_T_JstarS` also elaborates for `V = ENNReal`.
7. **Necessity of a kept hypothesis.** `J*_S ∈ S` in Prop. 3.2.1(c) cannot be dropped [LEAN-scratch A.2].
8. **Monotonicity.** `hM` is absent from: (`Order.lean`) the facts that hold by definition of `T`, `J_π`, `J_μ`, `J*` — `T ≤ T_μ`, `T = inf_μ T_μ`, `J* ≤ J_π`, `J_μ = J_{(μ,μ,…)}`, the index shift, the `limsup` lemmas, and the lemmas whose hypothesis is that a given sequence is monotone; (`Regular.lean`) the unfolding lemmas for `JstarS` and `W_S`, `IsRegular.T_Jμ_le`, `IsRegular.le_Jμ_of_forall_le`, and Prop. 3.2.1(c) (three theorems); (`Assumptions.lean`) the `ε`-minimizing policy of §4.1, `AssumptionI.tendsto_H`, `Jbar_le_Tμ`, `Jbar_le_T`, `exists_alpha_Tμ_T`, `AssumptionD.tendsto_H`, `Tμ_Jbar_le`, `T_Jbar_le`. Each of these is proved without it, and the corresponding step of the book does not use it either. Everywhere else `hM` is present and used (an unused hypothesis would produce a linter warning; there is none).
9. **Strengthened statements.** Rows 23–26, 29–31, 35–37: in each case the Lean hypotheses are a subset of the printed ones (plus the standing monotonicity where kept) and the conclusion is the printed one or implies it.
10. **Generalized value type.** For `V = EReal` every statement of `Regular.lean` specializes to the book's; the proofs use only a complete linear order with the order topology. Harmless, with the caveat of Finding 3.
11. **Citations.** The page citations of the three files were extracted mechanically; every cited page is among the pages I read, and I compared each citation with its page: all correct (pp. 5–7, 55, 57, 58, 142–148, 153–155, 164, 222, 233–235, 241–244, 246–251, 253, 257, 266, 377–380; eqs. (3.9), (3.10), (3.13)–(3.16), (4.4); Fig. 3.2.3; Example 4.3.1; the recurrence of (3.16) in Props. 3.2.6(c) and 3.4.1). Exceptions: Finding 5.3 and 5.5. Not checked on the page: the reference to §3.5.2 (`[0, ∞]`-valued models) in the header of `Regular.lean`.
12. **Hygiene.** `lake env lean` on each of the three files: exit code 0 and **no output** (no warnings, no linter messages). `#print axioms` for 23 declarations (`le_JstarS_of_le_T`, `isFixedPt_mem_wellBehavedRegion_iff`, `tendsto_iterate_T_JstarS`, `isRegularOptimal_of_Tμ_eq_T`, `IsRegularOptimal.Tμ_eq_T`, `IsPISeq.Jμ_succ_le`, `HasWeakPIProperty.isFixedPt_JstarS`, `IsPISeq.tendsto_Jμ_JstarS`, `IsPISeq.exists_isRegularOptimal`, `le_JstarS_of_mem_of_le_T`, `T_JstarS_le`, `Jμ_eq_Tμ_Jμ_of_assumptionI_or_assumptionD`, `AssumptionI.Jμ_eq_Tμ_Jμ_and_forall_Jμ_le`, `AssumptionD.Jμ_eq_Tμ_Jμ_and_forall_le_Jμ`, `AssumptionI.T_Jopt_le`, `AssumptionD.T_Jopt_le`, `Monotone.le_Jopt_of_le_T`, `Monotone.Jμ_le_of_Tμ_le`, `exists_policy_Tμ_le`, `AssumptionI.exists_alpha_Tμ_T`, `T_eq_iInf_Tμ`, `Jπ_apply_eq_limsup_succ`, `limsup_eq_iSup_of_monotone`): each `[propext, Classical.choice, Quot.sound]`. `#lint in AbstractDP`: "0 errors in 614 declarations … with 14 linters". No `sorry`, `admit`, `axiom`, `native_decide`, `set_option` in the three files (grep). `AXIOMS.txt` lists the headline theorems of the three files with the allowed axioms only.
13. **`paper/abstractdp.tex`**, paragraph "Semicontractive and noncontractive foundations": accurate.

---

## Not reviewed

- **Proofs.** Not read line by line; they are machine-checked. I relied on the kernel for correctness and on my own reading only for what each *statement* says.
- `Basic/Model.lean` beyond `Model`, `Policy`, `Tμ`, `T`, `Tπ`, `Jπ`, `Jopt`, `Monotone` (the real-valued `JπE`, `JoptE`, `MonotoneOn` were read but not compared with the book here).
- All other Lean files of the library.
- `definitions/SC.md` lines 626–760 (rest of Part G and the findings list) and the entries of `definitions/N.md`, `definitions/SC.md` as transcriptions (I used the book instead).
- `CLAIMS.md`, `ASSUMPTIONS_LOG.md`, `docs/BOOK_MAP.md`, `README.md`, `STATUS.md`, the paper: only the rows named in the header. `DEFINITIONS.md`, `DESIGN.md`: not read.
- Props. 3.2.2, 3.2.5–3.2.8, 4.3.2, 4.3.3 (second half and second assertion), 4.3.5, 4.3.8–4.3.16: not formalized in these files, so not compared.
- The SIAM 2017 paper and the other primary sources: not consulted.
- The hand counterexample of Finding 2 (L-20) is not machine-checked.
- `scripts/hygiene.sh` and CI: not run (the script calls `lake build`, which my brief forbids). The whole-package axiom audit in `AXIOMS.txt` was read, not regenerated.
- Whether the two unbundling options of Finding 1 fit the planned API of Layer N: a design question, not examined.

---

## Appendix — reviewer scratch files (all compile against the built library; `import AbstractDP`)

Run from `lean/` with `lake env lean <file>`. Declarations live in namespaces `R3*` and are not part of the library.

### A.1 Results of §4.3 from I(a) (inequality) and I(b) only — `weak.lean`

```lean
import AbstractDP
open Filter Topology AbstractDP AbstractDP.Model

/-! Reviewer check of the A-014 rows for Props. 4.3.1, 4.3.4 and p. 247: the results from
I(a) (inequality only) + I(b) + monotonicity, with NO `J̄ > -∞` and NO I(c).  These unbundled
statements do not exist in the repository; the proofs below are the repository's proofs with the
bundle `AssumptionI` replaced by the two hypotheses actually used. -/
namespace R3w
universe u v
variable {X : Type u} {U : Type v} {M : Model X U EReal} {Jbar : X → EReal}

theorem Jπ_eq_Tμ_Jπ_tail_weak (hM : M.Monotone)
    (ha : ∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar)
    (hb : ∀ Jm : ℕ → X → EReal, Monotone Jm → (∀ m, Jbar ≤ Jm m) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m))))
    (π : M.NSPolicy) : M.Jπ Jbar π = M.Tμ (π 0) (M.Jπ Jbar (M.tail π)) := by
  have hle : ∀ μ : M.Policy, Jbar ≤ M.Tμ μ Jbar := fun μ x => ha x (μ x) (μ.mem x)
  have hmono' := hM.monotone_Tπ_of_le (M.tail π) hle
  have hge : ∀ N, Jbar ≤ M.Tπ (M.tail π) N Jbar := fun N => hmono' (Nat.zero_le N)
  funext x
  rw [hM.Jπ_eq_iSup hle π, hM.Jπ_eq_iSup hle (M.tail π), Tμ_apply,
    (hM.tendsto_H_iSup_iff hmono' ((π 0).mem x)).1 (hb _ hmono' hge x _ ((π 0).mem x)),
    iSup_apply]
  have hstep : ∀ m, M.H x ((π 0) x) (M.Tπ (M.tail π) m Jbar) = M.Tπ π (m + 1) Jbar x :=
    fun m => by rw [Tπ_succ']; rfl
  simp only [hstep]
  exact (_root_.Monotone.iSup_nat_add (f := fun N => M.Tπ π N Jbar x)
    (fun _ _ hab => hM.monotone_Tπ_of_le π hle hab x) 1).symm

/-- Prop. 4.3.1 (case I) / first assertion of Prop. 4.3.4 without `J̄ > -∞` and without I(c). -/
theorem Jμ_eq_Tμ_Jμ_weak (hM : M.Monotone)
    (ha : ∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar)
    (hb : ∀ Jm : ℕ → X → EReal, Monotone Jm → (∀ m, Jbar ≤ Jm m) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m))))
    (μ : M.Policy) : M.Jμ Jbar μ = M.Tμ μ (M.Jμ Jbar μ) := by
  rw [Jμ_eq_Jπ_stationary]
  exact Jπ_eq_Tμ_Jπ_tail_weak hM ha hb (M.stationary μ)

/-- `T J* ≤ J*` (p. 247) without `J̄ > -∞` and without I(c). -/
theorem T_Jopt_le_weak (hM : M.Monotone)
    (ha : ∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar)
    (hb : ∀ Jm : ℕ → X → EReal, Monotone Jm → (∀ m, Jbar ≤ Jm m) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m)))) :
    M.T (M.Jopt Jbar) ≤ M.Jopt Jbar :=
  M.le_Jopt fun π => by
    rw [Jπ_eq_Tμ_Jπ_tail_weak hM ha hb π]
    exact (M.T_le_Tμ (π 0) _).trans (hM.Tμ_mono (π 0) (M.Jopt_le_Jπ Jbar (M.tail π)))

#print axioms Jμ_eq_Tμ_Jμ_weak
#print axioms T_Jopt_le_weak
end R3w
```

### A.2 `J*_S ∈ S` is necessary in Prop. 3.2.1(c) — `cex_c.lean`

```lean
import AbstractDP
open Filter Topology AbstractDP AbstractDP.Model

/-! Reviewer check: the hypothesis `J*_S ∈ S` of Prop. 3.2.1(c) (first sentence) cannot be
dropped, even under monotonicity.  One state, controls ℕ, S = R(X), J̄ = 0.
Control 0:  H = -∞ if J = -∞, else 0     (T_μ⁰ has the two fixed points 0 and -∞)
Control n≥1: H = -n. -/
namespace R3e

noncomputable def M : Model Unit ℕ EReal where
  ctrl := fun _ => Set.univ
  ctrl_nonempty := fun _ => ⟨0, trivial⟩
  H := fun x u J => if u = 0 then (if J x = ⊥ then ⊥ else 0) else ((-(u : ℝ) : ℝ) : EReal)

def pol (n : ℕ) : M.Policy := ⟨fun _ => n, fun _ => trivial⟩
def S : Set (Unit → EReal) := {J | ∀ x, J x ≠ ⊥ ∧ J x ≠ ⊤}
noncomputable def Jbar : Unit → EReal := fun _ => 0

theorem mono : M.Monotone := by
  intro J J' h x u _
  by_cases hu : u = 0
  · by_cases h1 : J x = ⊥
    · simp [M, hu, h1]
    · have h2 : J' x ≠ ⊥ := fun h2 => h1 (le_bot_iff.1 (h2 ▸ h x))
      simp [M, hu, h1, h2]
  · simp [M, hu]

theorem T0 (J : Unit → EReal) (hJ : ∀ x, J x ≠ ⊥) : M.Tμ (pol 0) J = fun _ => 0 := by
  funext x; simp [Tμ, M, pol, hJ x]

theorem T0_iter (J : Unit → EReal) (hJ : ∀ x, J x ≠ ⊥) (k : ℕ) :
    (M.Tμ (pol 0))^[k+1] J = fun _ => 0 := by
  induction k with
  | zero => simpa using T0 J hJ
  | succ k ih => rw [Function.iterate_succ_apply', ih]; exact T0 _ (fun _ => by simp)

theorem tendsto0 (J : Unit → EReal) (hJ : ∀ x, J x ≠ ⊥) (x : Unit) :
    Tendsto (fun k => (M.Tμ (pol 0))^[k] J x) atTop (𝓝 (0 : EReal)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [T0_iter J hJ k]

theorem Jμ0 : M.Jμ Jbar (pol 0) = fun _ => 0 := by
  funext x; rw [Jμ_apply]
  exact (tendsto0 Jbar (fun _ => by simp [Jbar]) x).limsup_eq

theorem reg0 : M.IsRegular S Jbar (pol 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Jμ0]; intro x; exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩
  · rw [Jμ0]; exact (T0 _ (fun _ => by simp)).symm
  · intro J hJ x; rw [Jμ0]; exact tendsto0 J (fun x => (hJ x).1) x

theorem H_succ (n : ℕ) (J : Unit → EReal) (x : Unit) :
    M.H x (n+1) J = ((-((n+1 : ℕ) : ℝ) : ℝ) : EReal) := by
  show (if n + 1 = 0 then (if J x = ⊥ then (⊥ : EReal) else 0)
    else ((-((n+1 : ℕ) : ℝ) : ℝ) : EReal)) = _
  exact ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero n))

theorem Tn (n : ℕ) (J : Unit → EReal) :
    M.Tμ (pol (n+1)) J = fun _ => ((-((n+1 : ℕ) : ℝ) : ℝ) : EReal) := by
  funext x; exact H_succ n J x

theorem tendston (n : ℕ) (J : Unit → EReal) (x : Unit) :
    Tendsto (fun k => (M.Tμ (pol (n+1)))^[k] J x) atTop (𝓝 ((-((n+1 : ℕ) : ℝ) : ℝ) : EReal)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Function.iterate_succ_apply', Tn]

theorem Jμn (n : ℕ) : M.Jμ Jbar (pol (n+1)) = fun _ => ((-((n+1 : ℕ) : ℝ) : ℝ) : EReal) := by
  funext x; rw [Jμ_apply]; exact (tendston n Jbar x).limsup_eq

theorem regn (n : ℕ) : M.IsRegular S Jbar (pol (n+1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Jμn]; intro x; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · rw [Jμn]; exact (Tn n _).symm
  · intro J _ x; rw [Jμn]; exact tendston n J x

theorem eq_bot_of_le (a : EReal) (h : ∀ n : ℕ, a ≤ ((-((n+1 : ℕ) : ℝ) : ℝ) : EReal)) : a = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt (-y)
  refine (h n).trans_lt (EReal.coe_lt_coe_iff.2 ?_)
  push_cast; linarith

/-- `J*_S ≡ -∞` (so `J*_S ∉ S`). -/
theorem JstarS_eq : M.JstarS S Jbar = fun _ => ⊥ := by
  funext x
  refine eq_bot_of_le _ fun n => ?_
  have := JstarS_le_Jμ (regn n) x
  rwa [Jμn] at this

theorem T_eq (J : Unit → EReal) : M.T J = fun _ => ⊥ := by
  funext x
  refine eq_bot_of_le _ fun n => ?_
  have h1 : M.T J x ≤ M.H x (n+1) J := M.T_le_H J trivial
  rwa [H_succ] at h1

/-- Monotone model, `J*_S` a fixed point of `T`, `μ` S-regular with `T_μ J*_S = T J*_S`,
and yet `μ` is not `𝓜_S`-optimal: `J_μ = 0 ≠ -∞ = J*_S`. The missing hypothesis is `J*_S ∈ S`. -/
theorem necessity_of_JstarS_mem :
    M.Monotone ∧ Function.IsFixedPt M.T (M.JstarS S Jbar) ∧ M.IsRegular S Jbar (pol 0) ∧
      M.Tμ (pol 0) (M.JstarS S Jbar) = M.T (M.JstarS S Jbar) ∧
      ¬ M.IsRegularOptimal S Jbar (pol 0) ∧ M.JstarS S Jbar ∉ S := by
  refine ⟨mono, ?_, reg0, ?_, ?_, ?_⟩
  · show M.T (M.JstarS S Jbar) = M.JstarS S Jbar
    rw [T_eq, JstarS_eq]
  · rw [T_eq, JstarS_eq]; funext x; simp [Tμ, M, pol]
  · intro h
    have := congrFun h.Jμ_eq ()
    rw [Jμ0, JstarS_eq] at this
    exact absurd this (by simp)
  · intro h
    have := (h ()).1
    rw [JstarS_eq] at this
    exact this rfl

#print axioms necessity_of_JstarS_mem
end R3e
```

### A.3 ADP3 Example 3.2.1 as a sanity instance — `ex321.lean`

```lean
import AbstractDP
open Filter Topology AbstractDP AbstractDP.Model

/-! Reviewer sanity instance: ADP3 Example 3.2.1 (p. 148), one state, two controls.
`true`  = move to the destination at cost `b` (policy μ of the book, S-regular);
`false` = stay at cost 0 (policy μ' of the book, S-irregular).  S = R(X), J̄ = 0. -/
namespace R3

def M (b : ℝ) : Model Unit Bool EReal where
  ctrl := fun _ => Set.univ
  ctrl_nonempty := fun _ => ⟨true, trivial⟩
  H := fun x u J => if u then (b : EReal) else J x

def go (b : ℝ) : (M b).Policy := ⟨fun _ => true, fun _ => trivial⟩
def stay (b : ℝ) : (M b).Policy := ⟨fun _ => false, fun _ => trivial⟩

/-- `R(X)`: the real-valued functions. -/
def S : Set (Unit → EReal) := {J | ∀ x, J x ≠ ⊥ ∧ J x ≠ ⊤}
noncomputable def Jbar : Unit → EReal := fun _ => 0

theorem mono (b : ℝ) : (M b).Monotone := by
  intro J J' h x u _
  cases u
  · exact h x
  · exact le_rfl

theorem iter_go (b : ℝ) (J : Unit → EReal) (k : ℕ) (x : Unit) :
    ((M b).Tμ (go b))^[k+1] J x = (b : EReal) := by
  rw [Function.iterate_succ_apply']; rfl

theorem tendsto_go (b : ℝ) (J : Unit → EReal) (x : Unit) :
    Tendsto (fun k => ((M b).Tμ (go b))^[k] J x) atTop (𝓝 (b : EReal)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (iter_go b J k x).symm

theorem Jμ_go (b : ℝ) : (M b).Jμ Jbar (go b) = fun _ => (b : EReal) := by
  funext x
  rw [Jμ_apply]
  exact (tendsto_go b Jbar x).limsup_eq

/-- The book: "μ is S-regular". -/
theorem reg_go (b : ℝ) : (M b).IsRegular S Jbar (go b) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Jμ_go]; intro x; exact ⟨EReal.coe_ne_bot b, EReal.coe_ne_top b⟩
  · rw [Jμ_go]; funext x; rfl
  · intro J _ x; rw [Jμ_go]; exact tendsto_go b J x

theorem Tstay (b : ℝ) (J : Unit → EReal) : (M b).Tμ (stay b) J = J := rfl

theorem Jμ_stay (b : ℝ) : (M b).Jμ Jbar (stay b) = Jbar := by
  funext x
  rw [Jμ_apply]
  have : ∀ k, ((M b).Tμ (stay b))^[k] Jbar = Jbar := fun k => Function.iterate_fixed (Tstay b Jbar) k
  simp only [this]
  exact limsup_const _

/-- The book: "while the policy μ' is not". -/
theorem irreg_stay (b : ℝ) : ¬ (M b).IsRegular S Jbar (stay b) := by
  intro h
  have hJ : (fun _ : Unit => (1 : EReal)) ∈ S := fun _ => ⟨EReal.coe_ne_bot 1, EReal.coe_ne_top 1⟩
  have h1 := h.tendsto_iterate _ hJ ()
  have : ∀ k, ((M b).Tμ (stay b))^[k] (fun _ : Unit => (1 : EReal)) = fun _ => 1 :=
    fun k => Function.iterate_fixed (Tstay b _) k
  simp only [this, Jμ_stay] at h1
  have := tendsto_nhds_unique h1 tendsto_const_nhds
  simp [Jbar] at this

theorem policy_cases (b : ℝ) (μ : (M b).Policy) : μ = go b ∨ μ = stay b := by
  rcases hμ : μ () with _ | _
  · right; ext x; cases x; exact hμ
  · left; ext x; cases x; exact hμ

/-- The book: "𝓜_S = {μ}". -/
theorem regularPolicies_eq (b : ℝ) : (M b).regularPolicies S Jbar = {go b} := by
  ext μ
  simp only [mem_regularPolicies, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases policy_cases b μ with rfl | rfl
    · rfl
    · exact absurd h (irreg_stay b)
  · rintro rfl; exact reg_go b

/-- The book: "J*_S = J_μ = b". -/
theorem JstarS_eq (b : ℝ) : (M b).JstarS S Jbar = fun _ => (b : EReal) := by
  funext x
  rw [JstarS_apply, regularPolicies_eq]
  simp [Jμ_go]

/-- The book: "T J = min{b, J}". -/
theorem T_eq (b : ℝ) (J : Unit → EReal) (x : Unit) : (M b).T J x = min (b : EReal) (J x) := by
  rw [T_apply]
  apply le_antisymm
  · exact le_min (iInf_le (fun u : (M b).ctrl x => (M b).H x u J) ⟨true, trivial⟩)
      (iInf_le (fun u : (M b).ctrl x => (M b).H x u J) ⟨false, trivial⟩)
  · refine le_iInf ?_
    rintro ⟨u, -⟩
    cases u
    · exact min_le_right _ _
    · exact min_le_left _ _

/-- The book: "so J*_S is a fixed point of T and Prop. 3.2.1 applies". -/
theorem fix (b : ℝ) : Function.IsFixedPt (M b).T ((M b).JstarS S Jbar) := by
  funext x
  rw [T_eq, JstarS_eq]
  exact min_self _

/-- W_S = {J | b ≤ J ≤ some real-valued function}; e.g. the constant b + 1. -/
theorem mem_W (b : ℝ) : (fun _ : Unit => ((b + 1 : ℝ) : EReal)) ∈ (M b).wellBehavedRegion S Jbar := by
  refine ⟨?_, _, fun _ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, le_rfl⟩
  rw [JstarS_eq]; intro x; exact EReal.coe_le_coe_iff.2 (by linarith)

/-- Prop. 3.2.1(b) applied: VI from b + 1 converges to b. -/
example (b : ℝ) : Tendsto (fun k => ((M b).T^[k] (fun _ => ((b + 1 : ℝ) : EReal))) ())
    atTop (𝓝 (b : EReal)) := by
  have := tendsto_iterate_T_JstarS (mono b) (fix b) (mem_W b) ()
  rwa [JstarS_eq] at this

/-- Independent check that the hypothesis `J ∈ W_S` of Prop. 3.2.1(b) cannot be dropped in
this instance: `b - 1` is a fixed point of `T` different from `J*_S` (it lies below `J*_S`,
hence outside `W_S`), as the book says: fixed points of T within S are (-∞, b]. -/
example (b : ℝ) : Function.IsFixedPt (M b).T (fun _ => ((b - 1 : ℝ) : EReal)) ∧
    (fun _ : Unit => ((b - 1 : ℝ) : EReal)) ≠ (M b).JstarS S Jbar := by
  constructor
  · funext x; rw [T_eq]; exact min_eq_right (by exact_mod_cast (by linarith : b - 1 ≤ b))
  · rw [JstarS_eq]; intro h
    have := congrFun h ()
    have h' : (b - 1 : ℝ) = b := by exact_mod_cast this
    linarith

/-- Hypotheses of Prop. 3.2.4 are jointly satisfiable here: the constant sequence `go, go, …`
is a PI sequence of S-regular policies (weak PI property), and (3.16) holds. -/
theorem piseq (b : ℝ) : (M b).IsPISeq Jbar (fun _ => go b) := by
  intro k
  funext x
  rw [T_eq, Jμ_go]
  exact (min_self _).symm

theorem weakPI (b : ℝ) : (M b).HasWeakPIProperty S Jbar := ⟨fun _ => go b, piseq b, fun _ => reg_go b⟩

theorem contAbove (b : ℝ) : (M b).IsContinuousFromAboveOn S := by
  intro Jm _ hanti x u _
  cases u
  · change Tendsto (fun m => Jm m x) atTop (𝓝 ((⨅ m, Jm m) x))
    rw [iInf_apply]
    exact tendsto_atTop_iInf fun _ _ hab => hanti hab x
  · exact tendsto_const_nhds

example (b : ℝ) : Function.IsFixedPt (M b).T ((M b).JstarS S Jbar) :=
  (weakPI b).isFixedPt_JstarS (mono b) (contAbove b)

example (b : ℝ) : ∃ k, (M b).IsRegularOptimal S Jbar ((fun _ : ℕ => go b) k) :=
  (piseq b).exists_isRegularOptimal (mono b) (contAbove b) (fun _ => reg_go b)
    (by rw [regularPolicies_eq]; exact Set.finite_singleton _)

/-- The book (p. 148): "J* = min{b, 0}".  Checks `Model.Jπ` / `Model.Jopt` (infimum over ALL
nonstationary policies of a limsup) against the value printed in the book, using the library's
`Monotone.le_Jopt_of_le_T` (second assertion of Prop. 4.3.6, monotonicity only). -/
theorem Jopt_eq (b : ℝ) : (M b).Jopt Jbar = fun _ => min (b : EReal) 0 := by
  apply le_antisymm
  · intro x
    refine le_min ?_ ?_
    · have := (M b).Jopt_le_Jμ Jbar (go b) x
      rwa [Jμ_go] at this
    · have := (M b).Jopt_le_Jμ Jbar (stay b) x
      rwa [Jμ_stay] at this
  · refine (mono b).le_Jopt_of_le_T (fun x => min_le_right _ _) (fun x => ?_)
    rw [T_eq]
    exact le_min (min_le_left _ _) le_rfl

/-- For b > 0: J* = 0 < b = J*_S, as in the book (J* is not J*_S; VI from W_S goes to J*_S). -/
example (b : ℝ) (hb : 0 < b) : (M b).Jopt Jbar () < (M b).JstarS S Jbar () := by
  rw [Jopt_eq, JstarS_eq]
  have h0 : ((0 : ℝ) : EReal) < (b : EReal) := EReal.coe_lt_coe_iff.2 hb
  simpa [min_eq_right h0.le] using h0

-- EReal conventions relevant to I(c): real added to ±∞ agrees with ADP3 App. A; ⊤ + ⊥ does not.
example (r : ℝ) : (⊤ : EReal) + (r : EReal) = ⊤ := EReal.top_add_coe r
example (r : ℝ) : (⊥ : EReal) + (r : EReal) = ⊥ := EReal.bot_add _
example : (⊤ : EReal) + ⊥ = ⊥ := by simp
example : sInf (∅ : Set EReal) = ⊤ := sInf_empty

#print axioms Jopt_eq
#print axioms reg_go
#print axioms JstarS_eq
end R3
```

### A.4, A.5, A.6 Topology remark, deterministic models under I and D, equivalence of formulations — `asmI.lean`

(`R3d`: A.4; `R3b`: A.5; `R3c`: A.6.)

```lean
import AbstractDP
open Filter Topology AbstractDP AbstractDP.Model

namespace R3b
universe u v
variable {X : Type u} {U : Type v}

/-- Deterministic model `H(x,u,J) = g(x,u) + J(f(x,u))` with real stage cost (ADP3 eq. (3.60)). -/
noncomputable def detModel (ctrl : X → Set U) (hne : ∀ x, (ctrl x).Nonempty) (g : X → U → ℝ)
    (f : X → U → X) : Model X U EReal where
  ctrl := ctrl
  ctrl_nonempty := hne
  H := fun x u J => (g x u : EReal) + J (f x u)

variable (ctrl : X → Set U) (hne : ∀ x, (ctrl x).Nonempty) (g : X → U → ℝ) (f : X → U → X)

theorem det_mono : (detModel ctrl hne g f).Monotone := by
  intro J J' h x u _
  exact add_le_add_right (h (f x u)) _

theorem tendsto_coe_add (c : ℝ) {a : ℕ → EReal} {l : EReal} (h : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun m => (c : EReal) + a m) atTop (𝓝 ((c : EReal) + l)) := by
  have hc : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) ((c : EReal), l) :=
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top c)) (Or.inl (EReal.coe_ne_bot c))
  exact hc.tendsto.comp (tendsto_const_nhds.prodMk_nhds h)

/-- Positive-cost deterministic DP satisfies Assumption I with `J̄ = 0`, `α = 1`. -/
theorem det_assumptionI (hg : ∀ x u, 0 ≤ g x u) : (detModel ctrl hne g f).AssumptionI 0 := by
  refine ⟨fun _ => EReal.bot_lt_zero, ?_, ?_, ?_⟩
  · intro x u _
    change (0 : EReal) ≤ (g x u : EReal) + (0 : EReal)
    rw [add_zero]; exact_mod_cast hg x u
  · intro Jm hmono _ x u _
    change Tendsto (fun m => (g x u : EReal) + Jm m (f x u)) atTop
      (𝓝 ((g x u : EReal) + (⨆ m, Jm m) (f x u)))
    rw [iSup_apply]
    exact tendsto_coe_add _ (tendsto_atTop_iSup fun _ _ hab => hmono hab _)
  · refine ⟨1, one_pos, fun r _ J _ x u _ => ?_⟩
    change (g x u : EReal) + (J (f x u) + (r : EReal)) ≤ (g x u : EReal) + J (f x u) + ((1 * r : ℝ) : EReal)
    rw [one_mul, add_assoc]

/-- Negative-cost deterministic DP satisfies Assumption D with `J̄ = 0`. -/
theorem det_assumptionD (hg : ∀ x u, g x u ≤ 0) : (detModel ctrl hne g f).AssumptionD 0 := by
  refine ⟨?_, ?_⟩
  · intro x u _
    change (g x u : EReal) + (0 : EReal) ≤ 0
    rw [add_zero]; exact_mod_cast hg x u
  · intro Jm hanti _ x u _
    change Tendsto (fun m => (g x u : EReal) + Jm m (f x u)) atTop
      (𝓝 ((g x u : EReal) + (⨅ m, Jm m) (f x u)))
    rw [iInf_apply]
    exact tendsto_coe_add _ (tendsto_atTop_iInf fun _ _ hab => hanti hab _)

/-- Prop. 4.3.1 / 4.3.4 apply. -/
example (hg : ∀ x u, 0 ≤ g x u) (μ : (detModel ctrl hne g f).Policy) :
    (detModel ctrl hne g f).Jμ 0 μ = (detModel ctrl hne g f).Tμ μ ((detModel ctrl hne g f).Jμ 0 μ) :=
  (det_assumptionI ctrl hne g f hg).Jμ_eq_Tμ_Jμ (det_mono ctrl hne g f) μ

end R3b

namespace R3c
universe u v
variable {X : Type u} {U : Type v} {M : Model X U EReal} {Jbar : X → EReal}

/-- Literal form of I(b) as printed (separate limit function) implies the structure field. -/
example
    (hlit : ∀ (Jm : ℕ → X → EReal) (J : X → EReal), Monotone Jm →
      (∀ x, Tendsto (fun m => Jm m x) atTop (𝓝 (J x))) → (∀ m, Jbar ≤ Jm m) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u J))) :
    ∀ Jm : ℕ → X → EReal, Monotone Jm → (∀ m, Jbar ≤ Jm m) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m))) :=
  fun Jm hmono hge x u hu =>
    hlit Jm (⨆ m, Jm m) hmono ((tendsto_iff_eq_iSup_of_monotone hmono).2 rfl) hge x u hu

/-- Literal form of D(b) implies the structure field. -/
example
    (hlit : ∀ (Jm : ℕ → X → EReal) (J : X → EReal), Antitone Jm →
      (∀ x, Tendsto (fun m => Jm m x) atTop (𝓝 (J x))) → (∀ m, Jm m ≤ Jbar) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u J))) :
    ∀ Jm : ℕ → X → EReal, Antitone Jm → (∀ m, Jm m ≤ Jbar) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨅ m, Jm m))) :=
  fun Jm hanti hle x u hu =>
    hlit Jm (⨅ m, Jm m) hanti ((tendsto_iff_eq_iInf_of_antitone hanti).2 rfl) hle x u hu

/-- Book's display of I(a), `-∞ < J̄(x) ≤ H(x,u,J̄) ∀ x, u ∈ U(x)`, is equivalent to the two fields. -/
example : (∀ x, ∀ u ∈ M.ctrl x, ⊥ < Jbar x ∧ Jbar x ≤ M.H x u Jbar) ↔
    (∀ x, ⊥ < Jbar x) ∧ (∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar) :=
  ⟨fun h => ⟨fun x => let ⟨u, hu⟩ := M.ctrl_nonempty x; (h x u hu).1, fun x u hu => (h x u hu).2⟩,
   fun h x u hu => ⟨h.1 x, h.2 x u hu⟩⟩

/-- Prop. 4.3.1 (case I) from I(a) second inequality + I(b) + monotonicity only:
neither `J̄ > -∞` nor I(c). Confirms the docstring's claim about unused parts. -/
theorem Jμ_eq_Tμ_Jμ_weak (hM : M.Monotone)
    (ha : ∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar)
    (hb : ∀ Jm : ℕ → X → EReal, Monotone Jm → (∀ m, Jbar ≤ Jm m) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m))))
    (μ : M.Policy) : M.Jμ Jbar μ = M.Tμ μ (M.Jμ Jbar μ) := by
  have hle : Jbar ≤ M.Tμ μ Jbar := fun x => ha x (μ x) (μ.mem x)
  have hmono := hM.monotone_iterate_Tμ_of_le μ hle
  have hsup := hM.Jμ_eq_iSup hle
  funext x
  have h1 := hb _ hmono (fun m => hmono (Nat.zero_le m)) x (μ x) (μ.mem x)
  have h2 : Tendsto (fun m => ((M.Tμ μ)^[m+1] Jbar) x) atTop (𝓝 (M.Jμ Jbar μ x)) := by
    rw [hsup, iSup_apply]
    exact (tendsto_add_atTop_iff_nat 1).2 (tendsto_atTop_iSup fun _ _ hab => hmono hab x)
  have h3 : (fun m => ((M.Tμ μ)^[m+1] Jbar) x) = fun m => M.H x (μ x) ((M.Tμ μ)^[m] Jbar) := by
    funext m; rw [Function.iterate_succ_apply']; rfl
  rw [h3] at h2
  rw [Tμ_apply, hsup]
  rw [hsup] at h2
  exact tendsto_nhds_unique h2 h1

end R3c

namespace R3d
/-- The definitions of Regular.lean accept ANY topology on the value type. With the indiscrete
topology on EReal, the book's S-irregular policy `stay` of Example 3.2.1 (T_μ = id, J̄ = 0,
S = R(X)) satisfies `IsRegular`.  (Not reachable through instance resolution for `EReal`.) -/
def Mid : Model Unit Unit EReal := ⟨fun _ => Set.univ, fun _ => ⟨(), trivial⟩, fun x _ J => J x⟩

example : ∃ μ : Mid.Policy,
    @Model.IsRegular Unit Unit EReal _ ⊤ Mid {J | ∀ x, J x ≠ ⊥ ∧ J x ≠ ⊤} (fun _ => 0) μ := by
  obtain ⟨μ⟩ := (inferInstance : Nonempty Mid.Policy)
  have hit : ∀ (J : Unit → EReal) (k : ℕ), (Mid.Tμ μ)^[k] J = J :=
    fun J k => Function.iterate_fixed rfl k
  have hJμ : Mid.Jμ (fun _ => 0) μ = fun _ => 0 := by
    funext x
    simp only [Jμ_apply, hit]
    exact limsup_const 0
  refine ⟨μ, @Model.IsRegular.mk Unit Unit EReal _ ⊤ Mid _ _ μ ?_ ?_ ?_⟩
  · rw [hJμ]; intro x; exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0⟩
  · rw [hJμ]; rfl
  · intro J _ x
    have h : @nhds EReal ⊤ (Mid.Jμ (fun _ => 0) μ x) = ⊤ := nhds_top
    change Tendsto _ atTop (@nhds EReal ⊤ (Mid.Jμ (fun _ => 0) μ x))
    rw [h]
    exact tendsto_top
end R3d

#print axioms R3b.det_assumptionI
#print axioms R3b.det_assumptionD
#print axioms R3c.Jμ_eq_Tμ_Jμ_weak
```

### A.7 Interoperation of the generic and the `EReal` file — `interop.lean`

```lean
import AbstractDP
open Filter Topology AbstractDP AbstractDP.Model
universe u v
variable {X : Type u} {U : Type v}

-- Regular.lean (generic V) and Assumptions.lean (V = EReal) use the same instances for EReal.
example (M : Model X U EReal) (Jbar : X → EReal) (hI : M.AssumptionI Jbar) (hM : M.Monotone)
    (μ : M.Policy) (S : Set (X → EReal)) (h1 : M.Jμ Jbar μ ∈ S)
    (h3 : ∀ J ∈ S, ∀ x, Tendsto (fun k => ((M.Tμ μ)^[k] J) x) atTop (𝓝 (M.Jμ Jbar μ x))) :
    M.IsRegular S Jbar μ := ⟨h1, hI.Jμ_eq_Tμ_Jμ hM μ, h3⟩

-- Under Assumption I and monotonicity every policy μ is S-regular for S = {J | J̄ ≤ J ≤ J_μ}:
example (M : Model X U EReal) (Jbar : X → EReal) (hI : M.AssumptionI Jbar) (hM : M.Monotone)
    (μ : M.Policy) : M.IsRegular {J | Jbar ≤ J ∧ J ≤ M.Jμ Jbar μ} Jbar μ := by
  refine ⟨⟨hI.Jbar_le_Jμ hM μ, le_rfl⟩, hI.Jμ_eq_Tμ_Jμ hM μ, ?_⟩
  rintro J ⟨h1, h2⟩ x
  have hfix : ∀ k, (M.Tμ μ)^[k] (M.Jμ Jbar μ) = M.Jμ Jbar μ :=
    fun k => Function.iterate_fixed (hI.Jμ_eq_Tμ_Jμ hM μ).symm k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hI.tendsto_iterate_Tμ hM μ x)
    tendsto_const_nhds (fun k => hM.iterate_Tμ_mono μ k h1 x) (fun k => ?_)
  have := hM.iterate_Tμ_mono μ k h2 x
  rwa [hfix k] at this

-- ENNReal instance resolution for Regular.lean
example (M : Model X U ENNReal) (hM : M.Monotone) (S : Set (X → ENNReal)) (Jbar : X → ENNReal)
    (hfix : Function.IsFixedPt M.T (M.JstarS S Jbar)) {J : X → ENNReal}
    (hJ : J ∈ M.wellBehavedRegion S Jbar) (x : X) :
    Tendsto (fun k => (M.T^[k] J) x) atTop (𝓝 (M.JstarS S Jbar x)) :=
  tendsto_iterate_T_JstarS hM hfix hJ x
```
