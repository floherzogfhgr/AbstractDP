# DEFINITIONS.md — Track T1 (`AbstractDP`)

> Phase P0, step 4 · transcribed 2026-12-27 · Status: **for PI approval at gate G0** (not approved)
>
> Exact transcriptions of the source definitions, hypotheses and targeted propositions, with page and equation references. Mathematics is reproduced exactly; prose is paraphrased. Items under **Statement**, **Hypotheses** and **Where** carry the truth label `[PAPER]` (they are what the source states and proves). Items under **Remark(s)**, **Proof ingredients**, **Remarks for the formalizer** and everything marked ⚠ are the Builder's own and carry `[PROOF-DRAFT]` unless a Lean name is given. Places where the source statement itself is doubtful are flagged **⚠** and logged in `ASSUMPTIONS_LOG.md`.
>
> Revised after the P0 review (`REVIEWS/P0_review.md`, Findings 2, 7–10, 12): DEF-1.3, DEF-1.4, DEF-1.6, CONV-4, C3, §4, §7.

## 0. Sources and conventions

| Short name | Source | Local file |
|---|---|---|
| **ADP3** | D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd ed., Athena Scientific 2022 (the author's posted text, file dated 2021) | `Bertsekas/Abstract Dynamic Programming/Abstract_DP_3rd_edition.pdf` (422 PDF pages; **printed page = PDF page − 16**) |
| **NDP** | Bertsekas & Tsitsiklis, *Neuro-Dynamic Programming*, 1996 | `Bertsekas/Neuro-Dynamic Programming/Neuro-Dynamic_Programming.pdf` |
| **RP17** | Bertsekas, *Regular Policies in Abstract Dynamic Programming*, SIAM J. Optim. 27(3), 2017 | `Bertsekas/_MIT_archive/Regular_policies_in_ADP.pdf` |
| **SOC17** | Bertsekas, *Stable Optimal Control and Semicontractive DP* (arXiv:1712.06659) | `Bertsekas/_MIT_archive/Stable_Opt_Control.pdf` |
| **AM16** | Bertsekas, *Affine Monotonic and Risk-Sensitive Models in DP* (arXiv:1608.01393) | `Bertsekas/_MIT_archive/Risk_Sensitive_Affine_Monotonic.pdf` |
| **NM22** | Bertsekas, *Newton's method for RL and MPC*, Results in Control and Optimization 7 (2022) | `Bertsekas/_MIT_archive/Newton'sMethodforRLMPC.pdf` |
| **LfA** | Bertsekas, *Lessons from AlphaZero…*, 2022 | `Bertsekas/Lessons from AlphaZero/Lessons_from_AlphaZero.pdf` |

Structure of this file:

- §1–§3: **Layer C** (contractive models) and instance IM1, transcribed in full by the Builder from the rendered pages of ADP3 Ch. 1–2 and Appendices A–B.
- §4: **Layer N** — key assumptions and target mapping; full entries in [`definitions/N.md`](definitions/N.md).
- §5: **Layer SC**, IM2–IM4 — target mapping; full entries in [`definitions/SC.md`](definitions/SC.md).
- §6: **Layer LQ** — target mapping; full entries in [`definitions/LQ.md`](definitions/LQ.md).
- §7: discrepancies between `AGENTS.md` (the track file) and the sources ("book wins").

Notational conventions of ADP3 that the formalization must respect (App. A, pp. 377–380):

- **(CONV-1)** Inequalities between functions, infima of families of functions and limits of sequences of functions are **pointwise** (footnote p. 7; A.2 p. 379). `J_k → J` denotes pointwise convergence; norm convergence is written `‖J_k − J‖ → 0` (p. 380).
- **(CONV-2)** `R(X)` = real-valued functions on `X`; `E(X)` = extended-real-valued functions on `X`; `e` = the unit function `e(x) ≡ 1` (p. 379).
- **(CONV-3)** A function `f : X ↦ Y` is defined on a **nonempty** set `X` (p. 379). So the state space is implicitly nonempty.
- **(CONV-4)** Extended arithmetic: `∞ − ∞ = −∞ + ∞ = ∞`, `0 · ∞ = 0` (pp. 377–378). `sup ∅ = −∞`, `inf ∅ = ∞`. In Ch. 1–2 `H`, `T_μ J`, `T J` are real-valued, but extended reals still occur: the cost `J_π` of a nonstationary policy can be `+∞` under Assumption 2.1.2 (see DEF-1.3), and the footnote on p. 11 uses `∞ − ∞ = ∞` for Example 1.2.1.

---

## 1. The abstract model (ADP3 §1.2.1, pp. 5–6; restated §2.1, p. 54)

### DEF-1.1 — Sets, policies, `H`, `T_μ`, `T`   (T1: §3.1 of AGENTS.md)
- **Where:** ADP3 §1.2.1, p. 5 (PDF p. 21); restated §2.1 p. 54 (PDF p. 70).
- **Statement.**
  - `X`, `U` are sets ("states", "controls"). For each `x ∈ X`, `U(x) ⊂ U` is a **nonempty** subset.
  - `𝓜` = the set of all functions `μ : X → U` with `μ(x) ∈ U(x)` for all `x ∈ X` (policies; "stationary policies").
  - Nonstationary policies: sequences `π = {μ₀, μ₁, …}` with `μ_k ∈ 𝓜`; the set of these is `Π` (p. 58).
  - `H : X × U × R(X) → ℝ` is a given mapping.
  - `(T_μ J)(x) = H(x, μ(x), J)` for all `x ∈ X`, `J ∈ R(X)`.
  - `(T J)(x) = inf_{u ∈ U(x)} H(x, u, J)` for all `x ∈ X`, `J ∈ R(X)`.
- **Standing assumption (footnote ‡, p. 5).** In Ch. 1 and Ch. 2, `H`, `T_μ J` and `T J` are **real-valued** for `J ∈ R(X)`. In particular the infimum defining `(T J)(x)` is finite. Chapters 3–4 allow the values `±∞`.
- **Remark.** `H` is only ever evaluated at `u ∈ U(x)`.
- **Lean:** `AbstractDP.Model`, `Model.Policy`, `Model.Tμ`, `Model.T`, `Model.NSPolicy` (`Basic/Model.lean`). The value type is a parameter `V` (`ℝ` for Layer C, `EReal` for Layers N/SC).

### DEF-1.2 — `T J = inf_μ T_μ J`   (support)
- **Where:** p. 7 (PDF p. 23); p. 54.
- **Statement.** `inf_{u ∈ U(x)} H(x,u,J) = inf_{μ ∈ 𝓜} (T_μ J)(x)` for all `x`, `J`, "because `𝓜` can be viewed as the Cartesian product `Π_{x∈X} U(x)`".
- **Proof ingredients.** For each `x` and `u ∈ U(x)` there is a policy with `μ(x) = u`; this needs every `U(y)` nonempty and the axiom of choice.
- **Lean:** `Model.exists_policy_apply_eq`.

### DEF-1.3 — Cost functions `J_{π,N}`, `J_π`, `J*`   (T1: §3.1)
- **Where:** p. 6 (PDF p. 22); p. 58 (PDF p. 74).
- **Statement.** For some function `J̄ ∈ R(X)` and `π = {μ₀, μ₁, …}`:
  - `J_{π,N}(x) = (T_{μ₀} T_{μ₁} ⋯ T_{μ_{N−1}} J̄)(x)`, `N ≥ 1`, where `T_{μ₀} ⋯ T_{μ_{N−1}} J = T_{μ₀}(T_{μ₁}(⋯(T_{μ_{N−1}} J)))`.
  - `J_π(x) = limsup_{N→∞} J_{π,N}(x)`.
  - `J*(x) = inf_π J_π(x)`.
  - (p. 58, Ch. 2 version) `J_π(x) = limsup_{k→∞} (T_{μ₀} ⋯ T_{μ_k} J̄)(x)` "with `J̄` being some function in `B(X)`".
- **Remarks.** The two displays differ by an index shift, which does not change the `limsup`. In Ch. 2 the symbol `J*` **denotes the unique fixed point of `T`** (Prop. 2.1.1(a)); its equality with `inf_π J_π` is a claim proved on p. 58 (see C3 below).
- **⚠ `J_π` is extended-real-valued, also in Ch. 2 (ASSUMPTIONS_LOG A-013).** Under Assumptions 2.1.1–2.1.2 the numbers `(T_{μ₀} ⋯ T_{μ_k} J̄)(x)` need not be bounded in `k`, because `‖T_μ J‖ < ∞` is not uniform in `μ`. Example (the Reviewer's, machine-checked in the review's appendix): one state, `U = ℕ`, `H(x,u,J) = 1 + u + J(x)/2`, `π = (μ_k ≡ 2^k)`: `J_π = +∞`, `J* = 2`. The book's claim `J* = inf_π J_π` is unaffected (an infimum ignores `+∞`), but a formalization must take the `limsup` in `[−∞, ∞]`.
- **Lean:** `Model.Tπ`; `Model.JπE`, `Model.JoptE` (`EReal`-valued, for real-valued models); `Model.Jπ`, `Model.Jopt` (for complete-lattice value types such as `EReal`); `Model.Contractive.Jstar` (the fixed point).

### DEF-1.4 — Monotonicity   (A-MON)
- **Where:** Assumption 1.2.1, p. 7 (PDF p. 23) = Assumption 2.1.1, p. 54 (PDF p. 70).
- **Statement.** If `J, J′ ∈ R(X)` and `J ≤ J′`, then `H(x,u,J) ≤ H(x,u,J′)` for all `x ∈ X`, `u ∈ U(x)`.
- **Consequences stated (p. 55):** for all `J, J′ ∈ R(X)`, `k = 0,1,…`: `J ≤ J′ ⇒ T^k J ≤ T^k J′, T_μ^k J ≤ T_μ^k J′, ∀ μ ∈ 𝓜`; and `J ≤ T J ⇒ T^k J ≤ T^{k+1} J, T_μ^k J ≤ T_μ^{k+1} J, ∀ μ ∈ 𝓜` (one hypothesis, `J ≤ T J`, for both conclusions).
- **Remark.** The second conclusion also holds under the weaker hypothesis `J ≤ T_μ J` (since `T J ≤ T_μ J`); the book does not state this variant.
- **Remark.** The assumption is over all of `R(X)`; every proof in Ch. 2 uses it only on `B(X)` (ASSUMPTIONS_LOG A-004).
- **Lean:** `Model.Monotone`, `Model.MonotoneOn`.

### DEF-1.5 — Weighted sup-norm and `B(X)`
- **Where:** pp. 7–8 (PDF pp. 23–24); p. 55; App. B.2, pp. 385–386 (PDF pp. 401–402), eq. (B.3).
- **Statement.** `v : X → ℝ` with `v(x) > 0` for all `x`. `B(X)` = the real-valued `J` on `X` such that `J(x)/v(x)` is bounded as `x` ranges over `X`. Norm: `‖J‖ = sup_{x∈X} |J(x)|/v(x)`. `B(X)` is a complete normed space (proof on pp. 385–386 via pointwise limits of Cauchy sequences). Unweighted case: `v ≡ 1`.
- **Lean:** `Weight`, `IsWBdd`, `WBdd`, `WBdd.norm_def`, `WBdd.norm_le_iff`, `WBdd.instCompleteSpace` (`Contractive/Space.lean`) — `[LEAN]`.

### DEF-1.6 — Contraction   (A-CON)
- **Where:** Assumption 1.2.2, p. 8 (PDF p. 24), eq. (1.8) = Assumption 2.1.2, p. 55 (PDF p. 71).
- **Statement.** For all `J ∈ B(X)` and `μ ∈ 𝓜`, the functions `T_μ J` and `T J` belong to `B(X)`. Furthermore, for some `α ∈ (0,1)`:
  `‖T_μ J − T_μ J′‖ ≤ α ‖J − J′‖` for all `J, J′ ∈ B(X)`, `μ ∈ 𝓜`.   (1.8)
- **Remarks.**
  - Given the standing assumption that `T J` is real-valued (DEF-1.1), the requirement "`T J ∈ B(X)`" **follows** from "`T_μ J ∈ B(X)` for all `μ`": choose `μ(x)` within `v(x)` of the infimum; then `T_μ J − v ≤ T J ≤ T_μ J`. Machine-checked: `Model.isWBdd_T_of_isWBdd_Tμ` — `[LEAN]` (found by the Reviewer; an earlier version of this remark claimed the opposite). What is independent is the real-valuedness itself: for `X = {x}`, `U = ℕ`, `H(x,u,J) = −u + αJ(x)`, every `T_μ` is a contraction of `B(X)` but `inf_u H = −∞`.
  - `AGENTS.md` §3.2 lists "(a) `J̄ ∈ B(X)`" as part of A-CON. In ADP3 this is not part of Assumption 2.1.2; it is the choice made on p. 58 when `J_π` is defined. See §7.
- **Lean:** `Model.Contractive` (fields `α_nonneg`, `α_lt_one`, `Tμ_mem`, `bddBelow_H`, `contraction`; `T_mem` is a derived theorem) — see DESIGN.md D2, D4, D11.

---

## 2. Layer C — targeted results (ADP3 Ch. 2)

### C1 — `T` is a contraction
- **Where:** eq. (1.9), pp. 8–9 (PDF pp. 24–25); Prop. 2.1.1(a), p. 55.
- **Hypotheses:** Assumption 2.1.2 only.
- **Statement.** `‖T J − T J′‖ ≤ α ‖J − J′‖` for all `J, J′ ∈ B(X)`. `T_μ` and `T` are contraction mappings with modulus `α` over `B(X)`.
- **Proof ingredients (pp. 8–9).** From (1.8): `(T_μ J)(x) ≤ (T_μ J′)(x) + α‖J − J′‖ v(x)`; take the infimum over `μ ∈ 𝓜`, exchange `J`, `J′`, take the supremum over `x`. Uses DEF-1.2.
- **Lean:** `Model.Contractive.norm_T_sub_le`, `contractingWith_T`, `contractingWith_Tμ` — `[LEAN]`.

### C2 — `J_μ`: unique fixed point of `T_μ`; VI for a policy
- **Where:** Prop. 2.1.1(a),(b), pp. 55–56 (PDF pp. 71–72); rate on p. 66; Prop. B.1, p. 383.
- **Hypotheses:** Assumption 2.1.2 only.
- **Statement.** `T_μ` has a unique fixed point in `B(X)`, denoted `J_μ`. For any `J ∈ B(X)`: `lim_{k→∞} ‖J_μ − T_μ^k J‖ = 0`, and `‖T_μ^k J − J_μ‖ ≤ α^k ‖J − J_μ‖`, `k = 0,1,…` (p. 66).
- **Identification with the policy cost (p. 58).** `J_μ(x) = lim_{k→∞} (T_μ^k J)(x)` for all `J ∈ B(X)`, so `J_μ` is the cost function `J_π` of the stationary policy `π = {μ, μ, …}`, for any `J̄ ∈ B(X)`.
- **Lean:** `Tμ_Jμ`, `eq_Jμ_of_Tμ_eq`, `tendsto_iterate_Tμ`, `norm_iterate_Tμ_sub_Jμ_le`, `tendsto_Tπ_stationary`, `JπE_stationary` — `[LEAN]`, not frozen.

### C3 — `J*`: unique fixed point of `T`; VI; `J* = inf_μ J_μ = inf_π J_π`
- **Where:** Prop. 2.1.1(a),(b), pp. 55–56; rate p. 66; Prop. 2.1.2, p. 57 (PDF p. 73), eq. (2.1); unnumbered claim p. 58 (PDF p. 74).
- **Hypotheses.** Fixed point, uniqueness, VI convergence and rate: Assumption 2.1.2 only. The two infimum characterizations: Assumptions 2.1.1 **and** 2.1.2.
- **Statement.**
  1. `T` has a unique fixed point in `B(X)`, denoted `J*`. For any `J ∈ B(X)`: `lim_{k→∞} ‖J* − T^k J‖ = 0` and `‖T^k J − J*‖ ≤ α^k ‖J − J*‖`.
  2. (Prop. 2.1.2) `J*(x) = inf_{μ∈𝓜} J_μ(x)` for all `x ∈ X`.
  3. (Prop. 2.1.2, second sentence) "for every `ε > 0`, there exists `μ_ε ∈ 𝓜` such that `J*(x) ≤ J_{μ_ε}(x) ≤ J*(x) + ε`, `∀ x ∈ X`" (2.1). **⚠ False as written when `v` is unbounded** — see below.
  4. (p. 58) For any `J̄ ∈ B(X)`: `J*(x) = inf_{π∈Π} J_π(x)` for all `x ∈ X`; the value of `J_π` does not depend on the choice of `J̄ ∈ B(X)`, because `‖T_{μ₀} ⋯ T_{μ_k} J − T_{μ₀} ⋯ T_{μ_k} J′‖ ≤ α^{k+1} ‖J − J′‖`. Here `J_π(x) ∈ (−∞, ∞]` (DEF-1.3).
- **Proof ingredients.** (2) `J* ≤ T_μ J*` and monotonicity give `J* ≤ T_μ^k J* → J_μ`; the other inequality from (3). (3) Remark after Prop. 2.1.1 (p. 56): Prop. 2.1.1(e) with `J = J*` gives `‖J_{μ_ε} − J*‖ ≤ ε` if `μ_ε(x)` minimizes `H(x,u,J*)` over `U(x)` within `(1−α) ε v(x)`. (4) `T_{μ₀} ⋯ T_{μ_k} J̄ ≥ T^{k+1} J̄` by monotonicity, and `T^{k+1} J̄ → J*`.
- **⚠ Finding (ASSUMPTIONS_LOG A-001).** The proof of (3) gives `J_{μ_ε}(x) ≤ J*(x) + ε v(x)` (weighted), not `≤ J*(x) + ε`. If `sup_x v(x) = ∞` the unweighted form (2.1) can fail: `X = ℕ`, `U(x) = (0,1]`, `v(x) = 2^x`, `H(0,u,J) = u`, `H(x+1,u,J) = (3/2) J(x)` satisfies Assumptions 2.1.1–2.1.2 with `α = 3/4`, has `J* = 0`, and `J_μ(x) = (3/2)^x μ(0)` for every policy. Machine-checked: `AbstractDP.Counterexample.Prop212.not_exists_uniformly_eps_optimal` — `[LEAN]`. **Correct form** (what the proof shows, and what T1 formalizes): `J* ≤ J_{μ_ε} ≤ J* + ε v`, i.e. `‖J_{μ_ε} − J*‖ ≤ ε`. (2.1) as written holds when `v` is bounded above, in particular for `v ≡ 1`. The parenthetical "uniformly for all `x ∈ X`, as Eq. (2.1) shows" on p. 58 inherits the same qualification. Item (2) is unaffected.
- **Scope of the failure of (2.1)** (Reviewer, `[PROOF-DRAFT]`). (2.1) does hold as printed, even for unbounded `v`, whenever `H(x,u,J + c e) ≤ H(x,u,J) + αc` — in particular for the countable-state discounted MDP of ADP3 Exercise 2.4 (p. 116), the book's main unbounded-weight application. The counterexample needs an `H` that is not of discounted-MDP form.
- **Lean:** `T_Jstar`, `eq_Jstar_of_T_eq`, `tendsto_iterate_T`, `norm_iterate_T_sub_Jstar_le`, `Jstar_le_Jμ`, `exists_norm_Jμ_sub_Jstar_le`, `exists_Jμ_le_Jstar_add`, `isGLB_Jμ`, `Jstar_apply_eq_iInf_Jμ`, `JπE_eq_of_isWBdd`, `Jstar_le_JπE`, `Jstar_eq_JoptE` — `[LEAN]`, not frozen.

### C4 — Optimality condition; existence of an optimal stationary policy
- **Where:** Prop. 2.1.1(c), p. 56 (PDF p. 72); remark after the proof, p. 56.
- **Hypotheses:** Assumption 2.1.2 only.
- **Statement.** `T_μ J* = T J*` if and only if `J_μ = J*`. Consequently there exists `μ ∈ 𝓜` with `J_μ = J*` if and only if the minimum of `H(x,u,J*)` over `U(x)` is attained for all `x ∈ X` (e.g. if every `U(x)` is finite).
- **Proof ingredients.** Uniqueness of the fixed point of `T_μ`; `T J* = J*`. The "consequently" direction (⇐) selects a minimizer for each `x` (choice).

### C5 — Error bounds
- **Where:** Prop. 2.1.1(d),(e), p. 56; Prop. 2.1.3, p. 59 (PDF p. 75), eqs. (2.2)–(2.3); Prop. 2.1.4, p. 60 (PDF p. 76).
- **Statements.**
  - **Prop. 2.1.1(d)** [2.1.2 only]. For any `J ∈ B(X)`: `‖J* − J‖ ≤ ‖T J − J‖/(1−α)` and `‖J* − T J‖ ≤ α ‖T J − J‖/(1−α)`.
  - **Prop. 2.1.1(e)** [2.1.2 only]. For any `J ∈ B(X)`, `μ ∈ 𝓜`: `‖J_μ − J‖ ≤ ‖T_μ J − J‖/(1−α)` and `‖J_μ − T_μ J‖ ≤ α ‖T_μ J − J‖/(1−α)`.
  - **Prop. 2.1.3.** "The monotonicity and contraction Assumptions 2.1.1 and 2.1.2 hold if and only if for all `J, J′ ∈ B(X)`, `μ ∈ 𝓜`, and scalar `c ≥ 0`: `J ≤ J′ + c v ⇒ T_μ J ≤ T_μ J′ + α c v`" (2.2). **⚠ The "if" direction is false as written** — see below.
  - **Prop. 2.1.4** [2.1.1 and 2.1.2]. For `J ∈ B(X)`, `c ≥ 0`, `μ ∈ 𝓜`, `k = 0,1,…`:
    - (a) `T J ≤ J + c v ⇒ J* ≤ J + (c/(1−α)) v`; `J ≤ T J + c v ⇒ J ≤ J* + (c/(1−α)) v`.
    - (b) `T_μ J ≤ J + c v ⇒ J_μ ≤ J + (c/(1−α)) v`; `J ≤ T_μ J + c v ⇒ J ≤ J_μ + (c/(1−α)) v`.
    - (c) `T J ≤ J + c v ⇒ J* ≤ T^k J + (α^k c/(1−α)) v`; `J ≤ T J + c v ⇒ T^k J ≤ J* + (α^k c/(1−α)) v`.
- **Proof ingredients.** (d): `‖T^k J − J‖ ≤ Σ_{ℓ=1}^k α^{ℓ−1} ‖T J − J‖`, let `k → ∞`. 2.1.3 (⇒): monotonicity, then (1.8) applied to `J′ + c v` and `J′` with `‖v‖ = 1`, pointwise in `(x,u)` — uses DEF-1.2. 2.1.4(a): (2.2) and infimum over `μ` give `T^ℓ J ≤ T^{ℓ−1} J + α^{ℓ−1} c v`; telescoping; limit.
- **⚠ Finding (ASSUMPTIONS_LOG A-005).** Condition (2.2) does not imply the first sentence of Assumption 2.1.2 (`T_μ J, T J ∈ B(X)`), nor monotonicity outside `B(X)`. Example: `X = ℕ`, `v ≡ 1`, `U` a singleton, `H(x,u,J) = x + αJ(x)` satisfies (2.2) but `T_μ 0 ∉ B(X)`. **Correct form** (the one T1 formalizes): *assuming `T_μ` and `T` map `B(X)` into `B(X)`*, [monotonicity on `B(X)` and (1.8)] ⇔ (2.2). Only the "only if" direction is used later in ADP3 (proofs of Props. 2.1.4, 2.4.4, Lemmas 2.5.1–2.5.4); no later result is affected. `‖v‖ = 1` (used in the proof) needs `X ≠ ∅` (CONV-3).

### C6 — One-step lookahead
- **Where:** §2.2, p. 61 (PDF p. 77), eq. (2.4); Prop. 2.2.1, eqs. (2.5)–(2.7); proof pp. 61–62; Example 2.2.1 (tightness), pp. 62–63.
- **Hypotheses:** Assumption 2.1.2 only (ADP3 does **not** assume monotonicity here; `AGENTS.md` lists "A-MON + A-CON unless noted" — see §7). `J̃ ∈ B(X)` (implicit); `μ̄ ∈ 𝓜` with `T_μ̄ J̃ = T J̃`.
- **Statement.**
  `‖J_μ̄ − T J̃‖ ≤ (α/(1−α)) ‖T J̃ − J̃‖` (2.5);
  `‖J_μ̄ − J*‖ ≤ (2α/(1−α)) ‖J̃ − J*‖` (2.6);
  `‖J_μ̄ − J*‖ ≤ (2/(1−α)) ‖T J̃ − J̃‖` (2.7).
- **Proof ingredients.** (2.5): Prop. 2.1.1(e), second relation, with `J = J̃`. (2.6): Prop. 2.1.1(e), first relation, with `J = J*`, then `‖T_μ̄ J* − J*‖ ≤ ‖T_μ̄ J* − T_μ̄ J̃‖ + ‖T J̃ − T J*‖ ≤ 2α‖J̃ − J*‖`. (2.7): (2.5), (2.8) `‖J* − J̃‖ ≤ ‖T J̃ − J̃‖/(1−α)`, triangle inequality.
- **Tightness (Example 2.2.1, p. 62–63).** Two states `1, 2`, deterministic; state 2 absorbing at cost 0; at state 1: move to 2 at cost 0 (`μ*`) or stay at cost `2αε` (`μ`); discount `α ∈ [0,1)`. `J* = 0`; `J̃(1) = −ε`, `J̃(2) = ε`, `‖J̃ − J*‖ = ε`; `μ` is a one-step lookahead policy since `2αε + αJ̃(1) = αε = 0 + αJ̃(2)`; `J_μ(1) = 2αε/(1−α)`: (2.6) holds with equality. (Source: NDP §6.1.1.) Not on the T1 target list; candidate addition **C6-tight** (DESIGN.md §9).
- **Related.** Prop. 2.3.1 (finite `𝓜`: greedy policies w.r.t. `T^k J` are optimal for all large `k`) — not on the target list but formalized (`exists_forall_greedy_optimal`). Prop. 2.2.2 (multistep lookahead, periodic policy, eq. (2.11)) — not formalized.

### C7 — Policy iteration
- **Where:** §2.4, p. 70 (PDF p. 86); Prop. 2.4.1; proof pp. 70–72, eq. (2.22).
- **Algorithm.** Given `μ^k`: policy evaluation `J_{μ^k} = T_{μ^k} J_{μ^k}`; policy improvement: `μ^{k+1}` with `T_{μ^{k+1}} J_{μ^k} = T J_{μ^k}`. Standing assumption of all PI algorithms in ADP3 (p. 70): the minimum of `H(x,u,J_{μ^k})` over `u ∈ U(x)` is attained for all `x`, so that `μ^{k+1}` is defined.
- **Hypotheses:** Assumptions 2.1.1 and 2.1.2; `{μ^k}` generated by PI.
- **Statement.** For all `k`: `J_{μ^{k+1}} ≤ J_{μ^k}`, with equality if and only if `J_{μ^k} = J*`. Moreover `lim_{k→∞} ‖J_{μ^k} − J*‖ = 0`, and if the set of policies is finite, `J_{μ^k} = J*` for some `k`.
- **Intermediate facts proved.** `J_{μ^{k+1}} ≤ T J_{μ^k} ≤ J_{μ^k}` (2.22); `J_{μ^k} ≤ T^k J_{μ^0}`; hence (with `J* ≤ J_{μ^k}`) `‖J_{μ^k} − J*‖ ≤ α^k ‖J_{μ^0} − J*‖` (also stated on p. 75 from (2.25) with `δ = ε = 0`).
- **Proof ingredients.** Monotone iteration `T_{μ^{k+1}}^m J_{μ^k} ≤ T J_{μ^k} ≤ J_{μ^k}`, limit in `m` (norm limits preserve the pointwise order); `J* ≤ J_μ` (C3). Finite termination: a nonincreasing sequence in the finite set `{J_μ}` is eventually constant.
- **Related, not targeted.** Assumption 2.4.1 and Prop. 2.4.2 (finite `X`, compact `U(x) ⊂ ℝ^m`, `H(x,·,·)` continuous ⇒ every limit point of `{μ^k}` is optimal).

### C8 — Approximate policy iteration
- **Where:** §2.4.1, p. 73 (PDF p. 89), eq. (2.23); Prop. 2.4.3, eq. (2.24); Prop. 2.4.4, p. 74 (PDF p. 90), eqs. (2.25)–(2.28); proofs pp. 74–75.
- **Hypotheses:** Assumptions 2.1.1 and 2.1.2. Sequences `{μ^k} ⊂ 𝓜`, `{J_k} ⊂ B(X)` with
  `‖J_k − J_{μ^k}‖ ≤ δ`, `‖T_{μ^{k+1}} J_k − T J_k‖ ≤ ε`, `k = 0,1,…` (2.23), "where `δ` and `ε` are some scalars".
- **Statement.**
  - **Prop. 2.4.3.** `limsup_{k→∞} ‖J_{μ^k} − J*‖ ≤ (ε + 2αδ)/(1−α)²` (2.24).
  - **Prop. 2.4.4.** If `J`, `μ̄`, `μ` satisfy `‖J − J_μ‖ ≤ δ` and `‖T_μ̄ J − T J‖ ≤ ε`, then `‖J_μ̄ − J*‖ ≤ α ‖J_μ − J*‖ + (ε + 2αδ)/(1−α)` (2.25).
- **Proof ingredients (2.4.4).** `T_μ̄ J_μ ≤ T_μ̄ J + αδ v ≤ T J + (ε+αδ) v ≤ T J_μ + (ε+2αδ) v` (2.26); with `T J_μ ≤ J_μ`, Prop. 2.1.4(b) gives `J_μ̄ ≤ J_μ + ((ε+2αδ)/(1−α)) v` (2.27); Prop. 2.1.3 gives `J_μ̄ ≤ T_μ̄ J_μ + (α(ε+2αδ)/(1−α)) v`; subtract `J*`, use `T J_μ − J* ≤ α‖J_μ − J*‖ v`; finally `J_μ̄ ≥ J*` (C3, needs monotonicity) turns the one-sided bound into a norm bound.
- **Remarks.** (i) Misprint on p. 75, first display: the term printed as `(ε + αδ) e` must read `(ε + 2αδ) v` (cosmetic; ASSUMPTIONS_LOG A-006). (ii) `δ, ε ≥ 0` is forced by (2.23). (iii) The proof yields the non-asymptotic bound `‖J_{μ^k} − J*‖ ≤ α^k ‖J_{μ^0} − J*‖ + (ε+2αδ)/(1−α)²`, which is what T1 states first; the `limsup` form follows.
- **Notation clash.** NDP Prop. 6.2 / Example 6.4 use `ε` for the policy-**evaluation** error and `δ` for the policy-**update** error, giving `(δ + 2αε)/(1−α)²`; ADP3 uses the opposite letters. T1 follows ADP3.
- **Related, not targeted.** Prop. 2.4.5 (policies converge: `‖J_μ̄ − J*‖ ≤ (ε+2αδ)/(1−α)`).

### C9 — Optimistic policy iteration
- **Where:** §2.5, p. 77 (PDF p. 93), eq. (2.33); Prop. 2.5.1, p. 79 (PDF p. 95); Lemmas 2.5.1–2.5.4, pp. 79–83, eqs. (2.35)–(2.46); proof p. 83.
- **Algorithm.** `J_0 ∈ B(X)`; `T_{μ^k} J_k = T J_k`, `J_{k+1} = T_{μ^k}^{m_k} J_k`, `k = 0,1,…` (2.33), `{m_k}` positive integers.
- **Hypotheses:** Assumptions 2.1.1 and 2.1.2; `{(J_k, μ^k)}` generated by (2.33).
- **Statement (Prop. 2.5.1).** `lim_{k→∞} ‖J_k − J*‖ = 0`, and if the number of policies is finite, `J_{μ^k} = J*` for all `k` greater than some index `k̄`.
- **Quantitative form (Lemma 2.5.4).** If `‖J_0 − T J_0‖ ≤ c` (2.43), then for all `k ≥ 0`:
  `J_k + (α^k/(1−α)) c v ≥ J_k + (β_k/(1−α)) c v ≥ J* ≥ J_k − ((k+1)α^k/(1−α)) c v` (2.44),
  with `β_0 = 1`, `β_k = α^{m_0+⋯+m_{k−1}}` (2.42).
- **Supporting lemmas.** 2.5.1 (monotone contraction `W`: `J ≥ J′ − c v ⇒ W J ≥ W J′ − αc v`; (2.36), (2.37)); 2.5.2 (`J ≥ T J − c v`, `T_μ J = T J` ⇒ `T J ≥ T_μ^k J − (α/(1−α)) c v` (2.38), `T_μ^k J ≥ T(T_μ^k J) − α^k c v` (2.39)); 2.5.3 (2.41).
- **Related, not targeted.** Prop. 2.5.2 (compactness version), §2.5.2–2.5.3, λ-PI.

### C10 — Approximate value iteration
- **Where:** §2.3.1, p. 67 (PDF p. 83), eqs. (2.17)–(2.18); Prop. 2.3.2, p. 68 (PDF p. 84), eqs. (2.19)–(2.21); proof pp. 68–69.
- **Hypotheses:** Assumption 2.1.2 only. `{J_k} ⊂ B(X)` with `‖J_{k+1} − T J_k‖ ≤ δ` (2.17); `{μ^k}` with `‖T_{μ^k} J_k − T J_k‖ ≤ ε` (2.18), `k = 0,1,…`.
- **Statement.** `limsup_{k→∞} ‖J_k − J*‖ ≤ δ/(1−α)` (2.19) and `limsup_{k→∞} ‖J_{μ^k} − J*‖ ≤ ε/(1−α) + 2αδ/(1−α)²` (2.20).
- **Intermediate facts.** `‖J_k − T^k J_0‖ ≤ (1−α^k) δ/(1−α)` (2.21); `‖J_{μ^k} − J*‖ ≤ ε/(1−α) + (2α/(1−α)) ‖J_k − J*‖`.
- **Remark.** `AGENTS.md` C10 states the policy bound for exact greedy policies (`ε = 0`): `2αδ/(1−α)²`. ADP3 has the more general `ε`-greedy form; T1 formalizes ADP3's form.

### C11 — Tightness of the approximate-PI bound
- **Where:** ADP3 p. 75 (one sentence: the bound of Prop. 2.4.3 "is tight, as can be shown with an example from [BeT96], Section 6.2.3"); NDP §6.2.3, Example 6.4, pp. 282–284 (PDF pp. 297–299).
- **Set-up (NDP Ex. 6.4, in NDP's letters: `ε` = evaluation error, `δ` = update error).** States `1,…,n`, deterministic transitions, discount `α`. State 1: stay at cost 0 (only option). State `i ≥ 2`: stay at cost `g_i`, or move to `i−1` at cost 0, where `g_2 = δ + 2αε`, `g_{i+1} = α g_i + δ + 2αε`. `J* ≡ 0`.
- **Claim.** There is a run of approximate PI (evaluation errors `≤ ε`, update errors `≤ δ`) that, starting from the optimal policy, after `k−1` iterations produces the policy "stay at `k`, move down elsewhere", whose cost at state `k` is `g_k/(1−α)`; the sequence is periodic with period `n`. Since `g_n → (δ+2αε)/(1−α)` as `n → ∞`, the oscillation amplitude approaches `(δ+2αε)/(1−α)²`.
- **Remarks for the formalizer.** (i) For fixed `n` the bound is **not attained**: `g_n = (δ+2αε)(1−α^{n−1})/(1−α)`; tightness is "approached as `n → ∞`". (ii) The construction specifies the evaluation errors only at two states per iteration; a formal statement must exhibit the full sequences `J_k`, `μ^k` and verify (2.23) for all `k`, including the wrap-around step from "stay at `n`" back to the optimal policy. (iii) Lesner & Scherrer (arXiv:1304.5610) is the alternative source named in `AGENTS.md`; not available locally — to be fetched in P3.

### C12 — Asynchronous VI (stretch)
- **Where:** ADP3 §2.6.1, pp. 91–98: Assumption 2.6.1, Prop. 2.6.1 (asynchronous convergence theorem), Prop. 2.6.2. Not transcribed in P0 (priority P4); to be transcribed before P8.

---

## 3. Instance IM1 — finite-state discounted MDP

### IM1 — Model
- **Where:** ADP3 Example 1.2.2, p. 12 (PDF p. 28); the general stochastic model is Example 1.2.1, pp. 10–11, eqs. (1.10)–(1.12).
- **Statement.** Finite `X`; transition probabilities `p_xy(u)`, `x, y ∈ X`, `u ∈ U(x)`;
  `H(x,u,J) = Σ_{y∈X} p_xy(u) (g(x,u,y) + α J(y))`.
  "When `α < 1` and the boundedness condition `|g(x,u,y)| ≤ B` for all `x, y ∈ X`, `u ∈ U(x)` holds (or more simply, when `U` is a finite set), the mappings `T_μ` and `T` are contraction mappings with respect to the standard (unweighted) sup-norm."
- **Remarks.** (i) ADP3 uses a three-argument cost `g(x,u,y)`; `AGENTS.md` writes `g(x,u)`. T1 uses `g(x,u,y)`. (ii) ADP3 states only the contraction property; that `T_μ J, T J ∈ B(X)` (immediate from `|g| ≤ B`) and monotonicity (from `p ≥ 0`) are left to the reader. (iii) No measurability is involved (finite `X`; `U` arbitrary).
- **Targets.** A-MON and A-CON hold with `v ≡ 1`; C1–C10 as corollaries; with `U(x)` finite, an optimal stationary policy exists (C4).

---

## 4. Layer N — noncontractive models (ADP3 Ch. 4, §4.1–4.3)

Full transcription (48 entries, all key statements read on the rendered pages): [`definitions/N.md`](definitions/N.md). Summary of what the targets are:

- **Model (§4.1, p. 233 ff.; Assumption 4.1.1 on p. 233).** `H : X × U × E(X) → [−∞, ∞]`; `T_μ`, `T` as before; `J̄ ∈ E(X)`; `J_π = limsup_k T_{μ₀} ⋯ T_{μ_k} J̄`; `J* = inf_π J_π`. Monotonicity: Assumption 4.1.1 (over `E(X)`).
- **Assumption I (pp. 241–242).** (a) `−∞ < J̄(x) ≤ H(x,u,J̄)` for all `x`, `u ∈ U(x)`. (b) For each sequence `{J_m} ⊂ E(X)` with `J_m ↑ J` and `J̄ ≤ J_m` for all `m`: `lim_m H(x,u,J_m) = H(x,u,J)` for all `x`, `u ∈ U(x)`. (c) There is `α ∈ (0,∞)` such that for all `r ∈ (0,∞)` and `J ∈ E(X)` with `J̄ ≤ J`: `H(x,u,J + r e) ≤ H(x,u,J) + α r` for all `x`, `u ∈ U(x)`.
- **Assumption D (p. 242).** (a) `J̄(x) ≥ H(x,u,J̄)` for all `x`, `u ∈ U(x)`. (b) For each sequence `{J_m} ⊂ E(X)` with `J_m ↓ J` and `J_m ≤ J̄` for all `m`: `lim_m H(x,u,J_m) = H(x,u,J)`. (No part (c); no finiteness condition on `J̄`.)

| T1 ID | Source | Exact form |
|---|---|---|
| I1 | Prop. 4.3.3, p. 246 | Under I: `J* = T J*`; and if `J′ ∈ E(X)`, `J′ ≥ J̄`, `J′ ≥ T J′`, then `J′ ≥ J*` |
| I2 | Prop. 4.3.9, p. 252 | Under I: a stationary `μ` is optimal ⇔ `T_μ J* = T J*` |
| I3 | Prop. 4.3.14, p. 257 | Under I, `U` a metric space, the sets `U_k(x,λ) = {u ∈ U(x) : H(x,u,T^k J̄) ≤ λ}` compact for every `x`, `λ ∈ ℝ` and all `k` greater than some `k̄`, and `J̄ ≤ J_0 ≤ J*`: `T^k J_0 → J*`, and a stationary optimal policy exists |
| D1 | Prop. 4.3.6, p. 250 | Under D: `J* = T J*`; and if `J′ ≤ J̄`, `J′ ≤ T J′`, then `J′ ≤ J*` |
| D2 | Prop. 4.3.10, p. 253 | Under D: a stationary `μ` is optimal ⇔ `T_μ J_μ = T J_μ` |
| D3 | Prop. 4.3.5, p. 249; Prop. 4.3.13, p. 256 | Under D: `T^N J̄ = J*_N`, `J* = lim_N J*_N`; and `T^k J_0 → J*` whenever `J̄ ≥ J_0 ≥ J*` |
| N0 | Examples 4.2.1–4.2.4, 4.3.1–4.3.3; Exercises 4.1–4.3; §3.1.1 | Precise set-ups in `definitions/N.md` |

`AGENTS.md` states I1 as "smallest fixed point of `T` in `{J ≥ J̄}`"; the source statement is the stronger super-solution form above (and dually for D1). **⚠** Later passages of ADP3 that restate or extend these results — the summary Prop. 4.4.4(d) (p. 272), the §4.3.2 introduction (p. 256), and the new Prop. 4.4.3(a) on `S`-regular collections with the remark after it (p. 271) — drop the restrictions `J̄ ≤ J` / `J′ ≤ J̄` and are false as written (ASSUMPTIONS_LOG A-007, A-008). T1 formalizes Props. 4.3.3, 4.3.6, 4.3.14.

## 5. Layer SC — semicontractive models (ADP3 Ch. 3; RP17; SOC17; AM16)

Full transcription: [`definitions/SC.md`](definitions/SC.md). The exact hypotheses of SC0–SC4 and IM2–IM4 are frozen at gate G4, not at G0; the mapping table in that file is the working reference.

## 6. Layer LQ — discrete-time linear-quadratic control

Full transcription and per-target source status: [`definitions/LQ.md`](definitions/LQ.md). The LQ0–LQ6 statements are frozen at gate G2.

## 7. Discrepancies between `AGENTS.md` and the sources (rule 2.4: the source wins)

| # | `AGENTS.md` says | Source says | Resolution |
|---|---|---|---|
| X-1 | A-CON part (a): `J̄ ∈ B(X)` | Not part of Assumption 2.1.2; `J̄ ∈ B(X)` is chosen on p. 58 when defining `J_π` | `J̄` is an argument of the theorems that mention `J_π`, not a field of the assumption |
| X-3 | Layer C: "A-MON + A-CON unless noted" | Props. 2.1.1, 2.2.1, 2.2.2, 2.3.1, 2.3.2 assume the contraction only | C1, C2, C4, C5 (2.1.1(d),(e)), C6, C10 are stated without monotonicity |
| X-4 | C3: `J*` (defined as `inf_π J_π`) is the unique fixed point | In Ch. 2, `J*` is defined as the fixed point; `= inf_π J_π` is proved on p. 58, with `J_π` possibly `+∞` | Both objects exist in Lean (`Jstar`; `JoptE`, extended-real); the equality is part of C3 |
| X-6 | C10: bound `2αδ/(1−α)²` for greedy policies | Prop. 2.3.2: `ε/(1−α) + 2αδ/(1−α)²` for `ε`-greedy policies | ADP3 form |
| X-8 | IM1: `g(x,u)` | Example 1.2.2: `g(x,u,y)` | `g(x,u,y)` |
| X-9 | I1/D1: smallest/largest fixed point | Props. 4.3.3/4.3.6: least super-solution above `J̄` / greatest sub-solution below `J̄` | Source form (implies the fixed-point form) |
| **X-11** | **A-I lists two conditions (`J̄ > −∞`, `J̄ ≤ T_μ J̄`; continuity from below)** | **Assumption I has a third part (c): `∃ α ∈ (0,∞)` with `H(x,u,J + r e) ≤ H(x,u,J) + α r` for all `r > 0`, `J ≥ J̄`. Without it target I1 is false: ADP3 Example 4.3.1 (p. 248) satisfies (a), (b), violates (c), and has `J* ≠ T J*`** | **Assumption I with all three parts (§4). Found by the Reviewer** |
| X-12 | §3.1 states the model with `E(X)` and `[−∞, ∞]` throughout | Ch. 1–2 use `R(X)` and `ℝ` with the standing assumption of footnote ‡; Ch. 3–4 use `E(X)` | Value type is a parameter (DESIGN.md D1) |

Refinements rather than conflicts (the track file is vaguer than the source, not different from it):

| # | `AGENTS.md` says | Source says | Resolution |
|---|---|---|---|
| X-5 | C8 source "NDP §6.2" | ADP3 Props. 2.4.3–2.4.4; NDP uses the letters `ε`, `δ` with swapped roles | ADP3 letters |
| X-7 | C11: "attained or approached" | NDP Ex. 6.4: approached as `n → ∞`, not attained for fixed `n` | Statement shape "for every `η > 0` there is an instance within `η` of the bound" |

T1 deviations from the source that are *not* discrepancies between `AGENTS.md` and the source are recorded in `ASSUMPTIONS_LOG.md` (e.g. `α ∈ [0,1)`, A-003). The chapter numbering assumed in `AGENTS.md` (Ch. 3 = semicontractive, Ch. 4 = noncontractive) is correct.
