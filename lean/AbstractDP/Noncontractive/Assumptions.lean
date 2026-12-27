/-
Track T1 — AbstractDP.  Noncontractive/Assumptions.lean
Assumption I (monotone increase) and Assumption D (monotone decrease) for extended-real-valued
abstract DP models, the unnumbered monotone-limit facts of §4.3, Prop. 4.3.1
(`J_μ = T_μ J_μ`), Props. 4.3.4 and 4.3.7, and the inequality `J* ≥ T J*`.

Source: D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd ed., Athena Scientific 2022
("ADP3"), §4.1 (pp. 233–234), §4.3 (pp. 241–244: Assumptions I and D, Prop. 4.3.1),
§4.3.1 (p. 247: first step of the proof of Prop. 4.3.3; p. 249: Prop. 4.3.4;
p. 251: Prop. 4.3.7), App. A (pp. 377–380).

## Conventions

* The value type is `EReal = [-∞, ∞]`; functions are compared pointwise and limits of
  sequences of functions are pointwise (ADP3 App. A.2, pp. 379–380).
* "`J_m ↑ J`" means that `{J_m}` is monotonically nondecreasing with pointwise limit `J`
  (App. A.2, p. 380). The pointwise limit of a nondecreasing sequence is its pointwise
  supremum (`tendsto_iff_eq_iSup_of_monotone`), so in the structure fields the limit function
  is written `⨆ m, Jm m`; the literal form with a separate limit function `J` is derived
  (`AssumptionI.tendsto_H`, `AssumptionD.tendsto_H`). Dually for "`J_m ↓ J`" and `⨅`.
* ADP3 uses `∞ - ∞ = ∞` (App. A.1, p. 377) whereas `EReal` has `⊤ + ⊥ = ⊥`. No sum of two
  extended reals occurs in this file: the only sums are `J(y) + r`, `H(x,u,J) + α r` and
  `(T J)(x) + ε` with *real* `r`, `α r`, `ε`, for which the two conventions agree
  (`a + r` is `⊤`, `⊥`, or the real sum according as `a` is `⊤`, `⊥`, or real).
* The monotonicity Assumption 4.1.1 is used in ADP3 Chapter 4 "without mentioning it
  explicitly in various propositions" (p. 233). Here it is the explicit hypothesis
  `hM : M.Monotone`; it is **not** bundled into `AssumptionI` / `AssumptionD`.
-/
import AbstractDP.Basic.Order
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter Topology

namespace AbstractDP

universe u v w

/-! ### Monotone sequences of functions: "`J_m ↑ J`" and "`J_m ↓ J`" -/

section MonotoneLimit

variable {X : Type u} {V : Type w} [CompleteLinearOrder V] [TopologicalSpace V] [OrderTopology V]

/-- For a nondecreasing sequence of functions `{J_m}`: `J_m → J` pointwise if and only if `J`
is the pointwise supremum of the `J_m`. Hence "`J_m ↑ J`" (ADP3 App. A.2, p. 380) is
`Monotone Jm ∧ J = ⨆ m, Jm m`. -/
theorem tendsto_iff_eq_iSup_of_monotone {Jm : ℕ → X → V} (hmono : Monotone Jm) {J : X → V} :
    (∀ x, Tendsto (fun m => Jm m x) atTop (𝓝 (J x))) ↔ J = ⨆ m, Jm m := by
  constructor
  · intro h
    funext x
    rw [iSup_apply]
    exact (iSup_eq_of_tendsto (fun _ _ hab => hmono hab x) (h x)).symm
  · rintro rfl x
    rw [iSup_apply]
    exact tendsto_atTop_iSup fun _ _ hab => hmono hab x

/-- For a nonincreasing sequence of functions `{J_m}`: `J_m → J` pointwise if and only if `J`
is the pointwise infimum of the `J_m`. Hence "`J_m ↓ J`" (ADP3 App. A.2, p. 380) is
`Antitone Jm ∧ J = ⨅ m, Jm m`. -/
theorem tendsto_iff_eq_iInf_of_antitone {Jm : ℕ → X → V} (hanti : Antitone Jm) {J : X → V} :
    (∀ x, Tendsto (fun m => Jm m x) atTop (𝓝 (J x))) ↔ J = ⨅ m, Jm m := by
  constructor
  · intro h
    funext x
    rw [iInf_apply]
    exact (iInf_eq_of_tendsto (fun _ _ hab => hanti hab x) (h x)).symm
  · rintro rfl x
    rw [iInf_apply]
    exact tendsto_atTop_iInf fun _ _ hab => hanti hab x

end MonotoneLimit

namespace Model

variable {X : Type u} {U : Type v} (M : Model X U EReal)

/-! ### An `ε`-minimizing policy (ADP3 §4.1) -/

/-- ADP3 §4.1, p. 233 ("a fact that we will be using frequently"): for each `J ∈ E(X)` and
scalar `ε > 0`, there exists a `μ_ε ∈ 𝓜` such that for all `x ∈ X`,
`(T_{μ_ε} J)(x) ≤ (T J)(x) + ε` if `(T J)(x) > -∞`, and `(T_{μ_ε} J)(x) ≤ -(1/ε)` if
`(T J)(x) = -∞`. (Uses the axiom of choice; no monotonicity.) -/
theorem exists_policy_Tμ_le (J : X → EReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : M.Policy, ∀ x,
      (⊥ < M.T J x → M.Tμ μ J x ≤ M.T J x + (ε : EReal)) ∧
        (M.T J x = ⊥ → M.Tμ μ J x ≤ ((-(1 / ε) : ℝ) : EReal)) := by
  have key : ∀ x, ∃ u ∈ M.ctrl x,
      (⊥ < M.T J x → M.H x u J ≤ M.T J x + (ε : EReal)) ∧
        (M.T J x = ⊥ → M.H x u J ≤ ((-(1 / ε) : ℝ) : EReal)) := by
    intro x
    by_cases hbot : M.T J x = ⊥
    · have hlt : ⨅ u : M.ctrl x, M.H x u J < ((-(1 / ε) : ℝ) : EReal) := by
        rw [← M.T_apply J x, hbot]
        exact EReal.bot_lt_coe _
      obtain ⟨u, hu⟩ := iInf_lt_iff.1 hlt
      exact ⟨u, u.2, fun h => absurd hbot h.ne', fun _ => hu.le⟩
    · by_cases htop : M.T J x = ⊤
      · obtain ⟨u, hu⟩ := M.ctrl_nonempty x
        refine ⟨u, hu, fun _ => ?_, fun h => absurd h hbot⟩
        rw [htop, EReal.top_add_coe]
        exact le_top
      · have hlt : ⨅ u : M.ctrl x, M.H x u J < M.T J x + (ε : EReal) := by
          have h := EReal.add_lt_add_left_coe (EReal.coe_pos.2 hε) (M.T J x).toReal
          rwa [EReal.coe_toReal htop hbot, add_zero] at h
        obtain ⟨u, hu⟩ := iInf_lt_iff.1 hlt
        exact ⟨u, u.2, fun _ => hu.le, fun h => absurd h hbot⟩
  choose f hf hf' using key
  exact ⟨⟨f, hf⟩, hf'⟩

/-- ADP3 §4.1, pp. 233–234: if `(T J)(x) > -∞` for all `x ∈ X`, then for each `ε > 0` there
exists a `μ_ε ∈ 𝓜` such that `(T_{μ_ε} J)(x) ≤ (T J)(x) + ε` for all `x`
("`T_{μ_ε} J ≤ T J + ε e`"). -/
theorem exists_policy_Tμ_le_T_add {J : X → EReal} (hJ : ∀ x, ⊥ < M.T J x) {ε : ℝ}
    (hε : 0 < ε) : ∃ μ : M.Policy, ∀ x, M.Tμ μ J x ≤ M.T J x + (ε : EReal) := by
  obtain ⟨μ, hμ⟩ := M.exists_policy_Tμ_le J hε
  exact ⟨μ, fun x => (hμ x).1 (hJ x)⟩

/-! ### Continuity of `H` along monotone sequences: limit form and supremum form -/

variable {M}

/-- Under the monotonicity assumption, for a nondecreasing sequence `{J_m}` the limit form
`lim_m H(x,u,J_m) = H(x,u,sup_m J_m)` of the continuity condition in Assumption I(b) is
equivalent to the supremum form `H(x,u,sup_m J_m) = sup_m H(x,u,J_m)`. -/
theorem Monotone.tendsto_H_iSup_iff (hM : M.Monotone) {Jm : ℕ → X → EReal}
    (hmono : _root_.Monotone Jm) {x : X} {u : U} (hu : u ∈ M.ctrl x) :
    Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m))) ↔
      M.H x u (⨆ m, Jm m) = ⨆ m, M.H x u (Jm m) := by
  have hlim : Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (⨆ m, M.H x u (Jm m))) :=
    tendsto_atTop_iSup fun _ _ hab => hM (hmono hab) x u hu
  exact ⟨fun h => tendsto_nhds_unique h hlim, fun h => h ▸ hlim⟩

/-- Under the monotonicity assumption, for a nonincreasing sequence `{J_m}` the limit form
`lim_m H(x,u,J_m) = H(x,u,inf_m J_m)` of the continuity condition in Assumption D(b) is
equivalent to the infimum form `H(x,u,inf_m J_m) = inf_m H(x,u,J_m)`. -/
theorem Monotone.tendsto_H_iInf_iff (hM : M.Monotone) {Jm : ℕ → X → EReal}
    (hanti : Antitone Jm) {x : X} {u : U} (hu : u ∈ M.ctrl x) :
    Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨅ m, Jm m))) ↔
      M.H x u (⨅ m, Jm m) = ⨅ m, M.H x u (Jm m) := by
  have hlim : Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (⨅ m, M.H x u (Jm m))) :=
    tendsto_atTop_iInf fun _ _ hab => hM (hanti hab) x u hu
  exact ⟨fun h => tendsto_nhds_unique h hlim, fun h => h ▸ hlim⟩

variable (M)

/-! ### Assumption I (monotone increase) -/

/-- **Assumption I (Monotone Increase)** (ADP3 §4.3, pp. 241–242), for the model `M` and the
function `J̄`.

* (a) `-∞ < J̄(x) ≤ H(x, u, J̄)` for all `x ∈ X`, `u ∈ U(x)`.
  Fields `bot_lt_Jbar` and `Jbar_le_H`. (The book's display quantifies both inequalities over
  `x ∈ X`, `u ∈ U(x)`; since every `U(x)` is nonempty this is the same as `-∞ < J̄(x)` for all
  `x` together with `J̄(x) ≤ H(x,u,J̄)` for all `x`, `u ∈ U(x)`.)
* (b) For each convergent sequence `{J_m} ⊂ E(X)` with `J_m ↑ J` and `J̄ ≤ J_m` for all
  `m ≥ 0`: `lim_{m→∞} H(x, u, J_m) = H(x, u, J)` for all `x ∈ X`, `u ∈ U(x)`.
  Field `tendsto_H_iSup`.
* (c) There exists a scalar `α ∈ (0, ∞)` such that for all scalars `r ∈ (0, ∞)` and functions
  `J ∈ E(X)` with `J̄ ≤ J`: `H(x, u, J + r e) ≤ H(x, u, J) + α r` for all `x ∈ X`, `u ∈ U(x)`.
  Field `exists_alpha`.

**Choices made in (b).** "`J_m ↑ J`" is formalized as `Monotone Jm` with `J := ⨆ m, Jm m`
(see the file header; the form with a separate limit function is `AssumptionI.tendsto_H`).
The conclusion is kept in the book's *limit* form, `Tendsto … (𝓝 (H x u J))`, rather than the
supremum form `H x u (⨆ m, Jm m) = ⨆ m, H x u (Jm m)`: the limit form is what the book states
and it is meaningful without the monotonicity assumption, which is not part of this
structure. Under monotonicity the two forms are equivalent
(`Monotone.tendsto_H_iSup_iff`, `AssumptionI.H_iSup`).

**On (c).** The project's working instruction file (`AGENTS.md`, A-I) omits part (c); the book
has it and Prop. 4.3.3 fails without it (ADP3 Example 4.3.1, p. 248), so it is kept.
Nothing proved in this file uses (c). In `J + r e` and `H(x,u,J) + α r` a real number is added
to an extended real, where `EReal` addition agrees with the book's conventions. -/
structure AssumptionI (Jbar : X → EReal) : Prop where
  /-- Assumption I(a), first inequality: `-∞ < J̄(x)` for all `x`. -/
  bot_lt_Jbar : ∀ x, ⊥ < Jbar x
  /-- Assumption I(a), second inequality: `J̄(x) ≤ H(x, u, J̄)` for all `x`, `u ∈ U(x)`. -/
  Jbar_le_H : ∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar
  /-- Assumption I(b): continuity of `H(x, u, ·)` along nondecreasing sequences above `J̄`. -/
  tendsto_H_iSup : ∀ Jm : ℕ → X → EReal, _root_.Monotone Jm → (∀ m, Jbar ≤ Jm m) →
    ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m)))
  /-- Assumption I(c): `H(x, u, J + r e) ≤ H(x, u, J) + α r` for `r > 0`, `J ≥ J̄`. -/
  exists_alpha : ∃ α : ℝ, 0 < α ∧ ∀ r : ℝ, 0 < r → ∀ J : X → EReal, Jbar ≤ J →
    ∀ x, ∀ u ∈ M.ctrl x,
      M.H x u (fun y => J y + (r : EReal)) ≤ M.H x u J + ((α * r : ℝ) : EReal)

/-! ### Assumption D (monotone decrease) -/

/-- **Assumption D (Monotone Decrease)** (ADP3 §4.3, p. 242), for the model `M` and the
function `J̄`.

* (a) `J̄(x) ≥ H(x, u, J̄)` for all `x ∈ X`, `u ∈ U(x)`. Field `H_le_Jbar`.
* (b) For each convergent sequence `{J_m} ⊂ E(X)` with `J_m ↓ J` and `J_m ≤ J̄` for all
  `m ≥ 0`: `lim_{m→∞} H(x, u, J_m) = H(x, u, J)` for all `x ∈ X`, `u ∈ U(x)`.
  Field `tendsto_H_iInf`.

There is no part (c) and no finiteness condition on `J̄` (it may take the values `±∞`).
"`J_m ↓ J`" is formalized as `Antitone Jm` with `J := ⨅ m, Jm m`, and the conclusion is kept
in the book's limit form, for the reasons given at `AssumptionI`; see `AssumptionD.tendsto_H`
and `AssumptionD.H_iInf` for the other forms. -/
structure AssumptionD (Jbar : X → EReal) : Prop where
  /-- Assumption D(a): `H(x, u, J̄) ≤ J̄(x)` for all `x`, `u ∈ U(x)`. -/
  H_le_Jbar : ∀ x, ∀ u ∈ M.ctrl x, M.H x u Jbar ≤ Jbar x
  /-- Assumption D(b): continuity of `H(x, u, ·)` along nonincreasing sequences below `J̄`. -/
  tendsto_H_iInf : ∀ Jm : ℕ → X → EReal, Antitone Jm → (∀ m, Jm m ≤ Jbar) →
    ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨅ m, Jm m)))

variable {M} {Jbar : X → EReal}

/-! ### Consequences of Assumption I -/

namespace AssumptionI

/-- Assumption I(b) exactly as printed (ADP3 p. 241): if `J_m ↑ J` (nondecreasing with
pointwise limit `J`) and `J̄ ≤ J_m` for all `m`, then `lim_m H(x, u, J_m) = H(x, u, J)`. -/
theorem tendsto_H (hI : M.AssumptionI Jbar) {Jm : ℕ → X → EReal} {J : X → EReal}
    (hmono : _root_.Monotone Jm) (hlim : ∀ x, Tendsto (fun m => Jm m x) atTop (𝓝 (J x)))
    (hge : ∀ m, Jbar ≤ Jm m) {x : X} {u : U} (hu : u ∈ M.ctrl x) :
    Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u J)) := by
  rw [(tendsto_iff_eq_iSup_of_monotone hmono).1 hlim]
  exact hI.tendsto_H_iSup Jm hmono hge x u hu

/-- Assumption I(b) in supremum form, available under monotonicity:
`H(x, u, sup_m J_m) = sup_m H(x, u, J_m)` for nondecreasing `{J_m}` above `J̄`. -/
theorem H_iSup (hI : M.AssumptionI Jbar) (hM : M.Monotone) {Jm : ℕ → X → EReal}
    (hmono : _root_.Monotone Jm) (hge : ∀ m, Jbar ≤ Jm m) {x : X} {u : U}
    (hu : u ∈ M.ctrl x) : M.H x u (⨆ m, Jm m) = ⨆ m, M.H x u (Jm m) :=
  (hM.tendsto_H_iSup_iff hmono hu).1 (hI.tendsto_H_iSup Jm hmono hge x u hu)

/-- Assumption I(a) gives `J̄ ≤ T_μ J̄` for every policy `μ` (ADP3 p. 242). -/
theorem Jbar_le_Tμ (hI : M.AssumptionI Jbar) (μ : M.Policy) : Jbar ≤ M.Tμ μ Jbar :=
  fun x => hI.Jbar_le_H x (μ x) (μ.mem x)

/-- Assumption I(a) gives `J̄ ≤ T J̄` (ADP3 p. 242, p. 244). -/
theorem Jbar_le_T (hI : M.AssumptionI Jbar) : Jbar ≤ M.T Jbar :=
  fun x => M.le_T fun u hu => hI.Jbar_le_H x u hu

/-- Under Assumption I(a) and monotonicity,
`J̄ ≤ T_{μ₀} J̄ ≤ T_{μ₀} T_{μ₁} J̄ ≤ ⋯ ≤ T_{μ₀} ⋯ T_{μ_k} J̄ ≤ ⋯` (ADP3 p. 242). -/
theorem monotone_Tπ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (π : M.NSPolicy) :
    _root_.Monotone fun N => M.Tπ π N Jbar :=
  hM.monotone_Tπ_of_le π hI.Jbar_le_Tμ

/-- Under Assumption I(a) and monotonicity, `J_π = sup_N T_{μ₀} ⋯ T_{μ_{N-1}} J̄`
(ADP3 p. 242: "Assumptions I and D allow `J_π` to be defined as a limit rather than as a
lim sup"). -/
theorem Jπ_eq_iSup (hI : M.AssumptionI Jbar) (hM : M.Monotone) (π : M.NSPolicy) :
    M.Jπ Jbar π = ⨆ N, M.Tπ π N Jbar :=
  hM.Jπ_eq_iSup hI.Jbar_le_Tμ π

/-- Under Assumption I(a) and monotonicity,
`J_π(x) = lim_{N→∞} (T_{μ₀} ⋯ T_{μ_{N-1}} J̄)(x)` for all `x` (ADP3 p. 242). -/
theorem tendsto_Tπ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (π : M.NSPolicy) (x : X) :
    Tendsto (fun N => M.Tπ π N Jbar x) atTop (𝓝 (M.Jπ Jbar π x)) := by
  rw [hI.Jπ_eq_iSup hM π, iSup_apply]
  exact tendsto_atTop_iSup fun _ _ hab => hI.monotone_Tπ hM π hab x

/-- Under Assumption I(a) and monotonicity, every finite-horizon cost is below `J_π`:
`T_{μ₀} ⋯ T_{μ_{N-1}} J̄ ≤ J_π` (ADP3 p. 242). -/
theorem Tπ_le_Jπ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (π : M.NSPolicy) (N : ℕ) :
    M.Tπ π N Jbar ≤ M.Jπ Jbar π := by
  rw [hI.Jπ_eq_iSup hM π]
  exact le_iSup (fun N => M.Tπ π N Jbar) N

/-- Under Assumption I(a) and monotonicity, `J̄ ≤ J_π` for every policy `π` (ADP3 p. 242). -/
theorem Jbar_le_Jπ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (π : M.NSPolicy) :
    Jbar ≤ M.Jπ Jbar π :=
  hI.Tπ_le_Jπ hM π 0

/-- Under Assumption I(a) and monotonicity, `J̄ ≤ J*` (ADP3 p. 244). -/
theorem Jbar_le_Jopt (hI : M.AssumptionI Jbar) (hM : M.Monotone) : Jbar ≤ M.Jopt Jbar :=
  M.le_Jopt fun π => hI.Jbar_le_Jπ hM π

/-- Under Assumption I(a) and monotonicity, `T_μ^k J̄` is nondecreasing in `k`
(ADP3 p. 243: "`T_μ^k J̄ ↑ J_μ`"). -/
theorem monotone_iterate_Tμ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (μ : M.Policy) :
    _root_.Monotone fun k => (M.Tμ μ)^[k] Jbar :=
  hM.monotone_iterate_Tμ_of_le μ (hI.Jbar_le_Tμ μ)

/-- Under Assumption I(a) and monotonicity, `J_μ = sup_k T_μ^k J̄` (ADP3 p. 243). -/
theorem Jμ_eq_iSup (hI : M.AssumptionI Jbar) (hM : M.Monotone) (μ : M.Policy) :
    M.Jμ Jbar μ = ⨆ k, (M.Tμ μ)^[k] Jbar :=
  hM.Jμ_eq_iSup (hI.Jbar_le_Tμ μ)

/-- Under Assumption I(a) and monotonicity, `T_μ^k J̄ → J_μ` pointwise
(ADP3 p. 243: "`T_μ^k J̄ ↑ J_μ`"). -/
theorem tendsto_iterate_Tμ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (μ : M.Policy)
    (x : X) : Tendsto (fun k => ((M.Tμ μ)^[k] Jbar) x) atTop (𝓝 (M.Jμ Jbar μ x)) := by
  rw [hI.Jμ_eq_iSup hM μ, iSup_apply]
  exact tendsto_atTop_iSup fun _ _ hab => hI.monotone_iterate_Tμ hM μ hab x

/-- Under Assumption I(a) and monotonicity, `J̄ ≤ J_μ` for every stationary policy `μ`. -/
theorem Jbar_le_Jμ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (μ : M.Policy) :
    Jbar ≤ M.Jμ Jbar μ := by
  rw [Jμ_eq_Jπ_stationary]
  exact hI.Jbar_le_Jπ hM _

/-- Under Assumption I(a) and monotonicity, `T^k J̄` is nondecreasing in `k` (ADP3 p. 257). -/
theorem monotone_iterate_T (hI : M.AssumptionI Jbar) (hM : M.Monotone) :
    _root_.Monotone fun k => M.T^[k] Jbar :=
  hM.monotone_iterate_T_of_le hI.Jbar_le_T

/-- Under Assumption I(a) and monotonicity, `T^k J̄ ≤ J*` for all `k`: "`J*` is approached by
`T^k J̄` from below in the case of Assumption I" (ADP3 p. 244). -/
theorem iterate_T_le_Jopt (hI : M.AssumptionI Jbar) (hM : M.Monotone) (k : ℕ) :
    M.T^[k] Jbar ≤ M.Jopt Jbar :=
  M.le_Jopt fun π => (hM.iterate_T_le_Tπ π k Jbar).trans (hI.Tπ_le_Jπ hM π k)

/-- Under Assumption I, `J_π(x) > -∞` for all `x` (ADP3 p. 244). -/
theorem bot_lt_Jπ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (π : M.NSPolicy) (x : X) :
    ⊥ < M.Jπ Jbar π x :=
  (hI.bot_lt_Jbar x).trans_le (hI.Jbar_le_Jπ hM π x)

/-- Under Assumption I, `J*(x) > -∞` for all `x` (ADP3 p. 244). -/
theorem bot_lt_Jopt (hI : M.AssumptionI Jbar) (hM : M.Monotone) (x : X) :
    ⊥ < M.Jopt Jbar x :=
  (hI.bot_lt_Jbar x).trans_le (hI.Jbar_le_Jopt hM x)

/-- Under Assumption I: if `J ≥ J̄` then `(T J)(x) ≥ (T J̄)(x) > -∞` for all `x`
(ADP3 p. 244). -/
theorem bot_lt_T_of_le (hI : M.AssumptionI Jbar) (hM : M.Monotone) {J : X → EReal}
    (hJ : Jbar ≤ J) (x : X) : ⊥ < M.T J x :=
  (hI.bot_lt_Jbar x).trans_le ((hI.Jbar_le_T x).trans (hM.T_mono hJ x))

/-- Under Assumption I: if `J ≥ J̄`, then for every `ε > 0` there exists `μ_ε ∈ 𝓜` such that
`T_{μ_ε} J ≤ T J + ε e` (ADP3 p. 244). -/
theorem exists_policy_Tμ_le_T_add (hI : M.AssumptionI Jbar) (hM : M.Monotone)
    {J : X → EReal} (hJ : Jbar ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : M.Policy, ∀ x, M.Tμ μ J x ≤ M.T J x + (ε : EReal) :=
  M.exists_policy_Tμ_le_T_add (hI.bot_lt_T_of_le hM hJ) hε

/-- Assumption I(c) in operator form: there is `α ∈ (0, ∞)` such that for all `r ∈ (0, ∞)`
and all `J ≥ J̄`, `T_μ (J + r e) ≤ T_μ J + α r e` for every `μ ∈ 𝓜` (the form in which (c) is
used in ADP3, e.g. p. 246, p. 247), and `T (J + r e) ≤ T J + α r e` (take the infimum over
`u ∈ U(x)`). No monotonicity is needed. -/
theorem exists_alpha_Tμ_T (hI : M.AssumptionI Jbar) :
    ∃ α : ℝ, 0 < α ∧ ∀ r : ℝ, 0 < r → ∀ J : X → EReal, Jbar ≤ J →
      (∀ (μ : M.Policy) (x : X),
        M.Tμ μ (fun y => J y + (r : EReal)) x ≤ M.Tμ μ J x + ((α * r : ℝ) : EReal)) ∧
      ∀ x : X, M.T (fun y => J y + (r : EReal)) x ≤ M.T J x + ((α * r : ℝ) : EReal) := by
  obtain ⟨α, hα, h⟩ := hI.exists_alpha
  refine ⟨α, hα, fun r hr J hJ => ⟨fun μ x => h r hr J hJ x (μ x) (μ.mem x), fun x => ?_⟩⟩
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  refine M.le_T fun u hu => ?_
  rw [EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  exact (M.T_le_H _ hu).trans (h r hr J hJ x u hu)

/-- Under Assumption I(a),(b) and monotonicity, `J_π = T_{μ₀} J_{π₁}` for every policy
`π = {μ₀, μ₁, …}` with tail `π₁ = {μ₁, μ₂, …}`:
`J_π(x) = lim_k (T_{μ₀} T_{μ₁} ⋯ T_{μ_k} J̄)(x) = T_{μ₀}(lim_k T_{μ₁} ⋯ T_{μ_k} J̄)(x)`.
This is the first step of the proof of ADP3 Prop. 4.3.3 (p. 247), and condition (2) of
ADP3 Exercise 3.1 (p. 222) for the set of all policies. -/
theorem Jπ_eq_Tμ_Jπ_tail (hI : M.AssumptionI Jbar) (hM : M.Monotone) (π : M.NSPolicy) :
    M.Jπ Jbar π = M.Tμ (π 0) (M.Jπ Jbar (M.tail π)) := by
  have hmono' := hI.monotone_Tπ hM (M.tail π)
  have hge : ∀ N, Jbar ≤ M.Tπ (M.tail π) N Jbar := fun N => hmono' (Nat.zero_le N)
  funext x
  rw [hI.Jπ_eq_iSup hM π, hI.Jπ_eq_iSup hM (M.tail π), Tμ_apply,
    hI.H_iSup hM hmono' hge ((π 0).mem x), iSup_apply]
  have hstep : ∀ m, M.H x ((π 0) x) (M.Tπ (M.tail π) m Jbar) = M.Tπ π (m + 1) Jbar x :=
    fun m => by rw [Tπ_succ']; rfl
  simp only [hstep]
  exact (_root_.Monotone.iSup_nat_add (f := fun N => M.Tπ π N Jbar x)
    (fun _ _ hab => hI.monotone_Tπ hM π hab x) 1).symm

/-- **ADP3 Prop. 4.3.1, case of Assumption I** (p. 243): for every policy `μ ∈ 𝓜`,
`J_μ = T_μ J_μ`.

Only parts (a) (the inequality `J̄ ≤ H(x,u,J̄)`) and (b) of Assumption I are used, together
with the monotonicity assumption. -/
theorem Jμ_eq_Tμ_Jμ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (μ : M.Policy) :
    M.Jμ Jbar μ = M.Tμ μ (M.Jμ Jbar μ) := by
  rw [Jμ_eq_Jπ_stationary]
  exact hI.Jπ_eq_Tμ_Jπ_tail hM (M.stationary μ)

/-- The inequality `J* ≥ T J*` under Assumption I: for every `π`,
`J_π = T_{μ₀} J_{π₁} ≥ T_{μ₀} J* ≥ T J*`. This is the first half of the proof of
ADP3 Prop. 4.3.3 (p. 247); it uses parts (a), (b) and monotonicity. The reverse inequality
`J* ≤ T J*` (which needs part (c) and Prop. 4.3.2) is **not** formalized here. -/
theorem T_Jopt_le (hI : M.AssumptionI Jbar) (hM : M.Monotone) :
    M.T (M.Jopt Jbar) ≤ M.Jopt Jbar :=
  M.le_Jopt fun π => by
    rw [hI.Jπ_eq_Tμ_Jπ_tail hM π]
    exact (M.T_le_Tμ (π 0) _).trans (hM.Tμ_mono (π 0) (M.Jopt_le_Jπ Jbar (M.tail π)))

/-- **ADP3 Prop. 4.3.4** (p. 249): let Assumption I hold. Then for every `μ ∈ 𝓜`,
`J_μ = T_μ J_μ`. Furthermore, if `J' ∈ E(X)` is such that `J' ≥ J̄` and `J' ≥ T_μ J'`, then
`J' ≥ J_μ`.

The book obtains this as a corollary of Prop. 4.3.3 (which uses part (c)). The direct proof
given here uses only parts (a), (b) and monotonicity for the first assertion, and only
monotonicity for the second (`Monotone.Jμ_le_of_Tμ_le`). -/
theorem Jμ_eq_Tμ_Jμ_and_forall_Jμ_le (hI : M.AssumptionI Jbar) (hM : M.Monotone)
    (μ : M.Policy) :
    M.Jμ Jbar μ = M.Tμ μ (M.Jμ Jbar μ) ∧
      ∀ J' : X → EReal, Jbar ≤ J' → M.Tμ μ J' ≤ J' → M.Jμ Jbar μ ≤ J' :=
  ⟨hI.Jμ_eq_Tμ_Jμ hM μ, fun _ h₁ h₂ => hM.Jμ_le_of_Tμ_le h₁ h₂⟩

/-- ADP3 Prop. 4.3.4 (p. 249), restated: under Assumption I, `J_μ` is the least function
`J' ≥ J̄` with `T_μ J' ≤ J'`; in particular it is the smallest fixed point of `T_μ` above
`J̄`. -/
theorem isLeast_Jμ (hI : M.AssumptionI Jbar) (hM : M.Monotone) (μ : M.Policy) :
    IsLeast {J' : X → EReal | Jbar ≤ J' ∧ M.Tμ μ J' ≤ J'} (M.Jμ Jbar μ) :=
  ⟨⟨hI.Jbar_le_Jμ hM μ, (hI.Jμ_eq_Tμ_Jμ hM μ).ge⟩, fun _ hJ' => hM.Jμ_le_of_Tμ_le hJ'.1 hJ'.2⟩

end AssumptionI

/-! ### Consequences of Assumption D -/

namespace AssumptionD

/-- Assumption D(b) exactly as printed (ADP3 p. 242): if `J_m ↓ J` (nonincreasing with
pointwise limit `J`) and `J_m ≤ J̄` for all `m`, then `lim_m H(x, u, J_m) = H(x, u, J)`. -/
theorem tendsto_H (hD : M.AssumptionD Jbar) {Jm : ℕ → X → EReal} {J : X → EReal}
    (hanti : Antitone Jm) (hlim : ∀ x, Tendsto (fun m => Jm m x) atTop (𝓝 (J x)))
    (hle : ∀ m, Jm m ≤ Jbar) {x : X} {u : U} (hu : u ∈ M.ctrl x) :
    Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u J)) := by
  rw [(tendsto_iff_eq_iInf_of_antitone hanti).1 hlim]
  exact hD.tendsto_H_iInf Jm hanti hle x u hu

/-- Assumption D(b) in infimum form, available under monotonicity:
`H(x, u, inf_m J_m) = inf_m H(x, u, J_m)` for nonincreasing `{J_m}` below `J̄`. -/
theorem H_iInf (hD : M.AssumptionD Jbar) (hM : M.Monotone) {Jm : ℕ → X → EReal}
    (hanti : Antitone Jm) (hle : ∀ m, Jm m ≤ Jbar) {x : X} {u : U} (hu : u ∈ M.ctrl x) :
    M.H x u (⨅ m, Jm m) = ⨅ m, M.H x u (Jm m) :=
  (hM.tendsto_H_iInf_iff hanti hu).1 (hD.tendsto_H_iInf Jm hanti hle x u hu)

/-- Assumption D(a) gives `T_μ J̄ ≤ J̄` for every policy `μ` (ADP3 p. 242). -/
theorem Tμ_Jbar_le (hD : M.AssumptionD Jbar) (μ : M.Policy) : M.Tμ μ Jbar ≤ Jbar :=
  fun x => hD.H_le_Jbar x (μ x) (μ.mem x)

/-- Assumption D(a) gives `T J̄ ≤ J̄`. -/
theorem T_Jbar_le (hD : M.AssumptionD Jbar) : M.T Jbar ≤ Jbar := by
  obtain ⟨μ⟩ := (inferInstance : Nonempty M.Policy)
  exact (M.T_le_Tμ μ Jbar).trans (hD.Tμ_Jbar_le μ)

/-- Under Assumption D(a) and monotonicity,
`J̄ ≥ T_{μ₀} J̄ ≥ T_{μ₀} T_{μ₁} J̄ ≥ ⋯ ≥ T_{μ₀} ⋯ T_{μ_k} J̄ ≥ ⋯` (ADP3 p. 242). -/
theorem antitone_Tπ (hD : M.AssumptionD Jbar) (hM : M.Monotone) (π : M.NSPolicy) :
    Antitone fun N => M.Tπ π N Jbar :=
  hM.antitone_Tπ_of_le π hD.Tμ_Jbar_le

/-- Under Assumption D(a) and monotonicity, `J_π = inf_N T_{μ₀} ⋯ T_{μ_{N-1}} J̄`
(ADP3 p. 242). -/
theorem Jπ_eq_iInf (hD : M.AssumptionD Jbar) (hM : M.Monotone) (π : M.NSPolicy) :
    M.Jπ Jbar π = ⨅ N, M.Tπ π N Jbar :=
  hM.Jπ_eq_iInf hD.Tμ_Jbar_le π

/-- Under Assumption D(a) and monotonicity,
`J_π(x) = lim_{N→∞} (T_{μ₀} ⋯ T_{μ_{N-1}} J̄)(x)` for all `x` (ADP3 p. 242). -/
theorem tendsto_Tπ (hD : M.AssumptionD Jbar) (hM : M.Monotone) (π : M.NSPolicy) (x : X) :
    Tendsto (fun N => M.Tπ π N Jbar x) atTop (𝓝 (M.Jπ Jbar π x)) := by
  rw [hD.Jπ_eq_iInf hM π, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ hab => hD.antitone_Tπ hM π hab x

/-- Under Assumption D(a) and monotonicity, `J_π ≤ T_{μ₀} ⋯ T_{μ_{N-1}} J̄` for every `N`
(ADP3 p. 242; "`J* ≤ J*_N`", p. 249). -/
theorem Jπ_le_Tπ (hD : M.AssumptionD Jbar) (hM : M.Monotone) (π : M.NSPolicy) (N : ℕ) :
    M.Jπ Jbar π ≤ M.Tπ π N Jbar := by
  rw [hD.Jπ_eq_iInf hM π]
  exact iInf_le (fun N => M.Tπ π N Jbar) N

/-- Under Assumption D(a) and monotonicity, `J_π ≤ J̄` for every policy `π` (ADP3 p. 242). -/
theorem Jπ_le_Jbar (hD : M.AssumptionD Jbar) (hM : M.Monotone) (π : M.NSPolicy) :
    M.Jπ Jbar π ≤ Jbar :=
  hD.Jπ_le_Tπ hM π 0

/-- Under Assumption D(a) and monotonicity, `J* ≤ J̄`. -/
theorem Jopt_le_Jbar (hD : M.AssumptionD Jbar) (hM : M.Monotone) : M.Jopt Jbar ≤ Jbar := by
  obtain ⟨μ⟩ := (inferInstance : Nonempty M.Policy)
  exact (M.Jopt_le_Jπ Jbar (M.stationary μ)).trans (hD.Jπ_le_Jbar hM _)

/-- Under Assumption D(a) and monotonicity, `T_μ^k J̄` is nonincreasing in `k`. -/
theorem antitone_iterate_Tμ (hD : M.AssumptionD Jbar) (hM : M.Monotone) (μ : M.Policy) :
    Antitone fun k => (M.Tμ μ)^[k] Jbar :=
  hM.antitone_iterate_Tμ_of_le μ (hD.Tμ_Jbar_le μ)

/-- Under Assumption D(a) and monotonicity, `J_μ = inf_k T_μ^k J̄`. -/
theorem Jμ_eq_iInf (hD : M.AssumptionD Jbar) (hM : M.Monotone) (μ : M.Policy) :
    M.Jμ Jbar μ = ⨅ k, (M.Tμ μ)^[k] Jbar :=
  hM.Jμ_eq_iInf (hD.Tμ_Jbar_le μ)

/-- Under Assumption D(a) and monotonicity, `T_μ^k J̄ → J_μ` pointwise ("`T_μ^k J̄ ↓ J_μ`"). -/
theorem tendsto_iterate_Tμ (hD : M.AssumptionD Jbar) (hM : M.Monotone) (μ : M.Policy)
    (x : X) : Tendsto (fun k => ((M.Tμ μ)^[k] Jbar) x) atTop (𝓝 (M.Jμ Jbar μ x)) := by
  rw [hD.Jμ_eq_iInf hM μ, iInf_apply]
  exact tendsto_atTop_iInf fun _ _ hab => hD.antitone_iterate_Tμ hM μ hab x

/-- Under Assumption D(a) and monotonicity, `J_μ ≤ J̄` for every stationary policy `μ`
(ADP3 p. 242). This is what allows the comparison half of Prop. 4.3.6 to be applied to
`J' = J_μ` in the proof of Prop. 4.3.10 (p. 253), where it is not mentioned. -/
theorem Jμ_le_Jbar (hD : M.AssumptionD Jbar) (hM : M.Monotone) (μ : M.Policy) :
    M.Jμ Jbar μ ≤ Jbar := by
  rw [Jμ_eq_Jπ_stationary]
  exact hD.Jπ_le_Jbar hM _

/-- Under Assumption D(a) and monotonicity, `T^k J̄` is nonincreasing in `k`. -/
theorem antitone_iterate_T (hD : M.AssumptionD Jbar) (hM : M.Monotone) :
    Antitone fun k => M.T^[k] Jbar :=
  hM.antitone_iterate_T_of_le hD.T_Jbar_le

/-- Under Assumption D(a),(b) and monotonicity, `J_π = T_{μ₀} J_{π₁}` for every policy
`π = {μ₀, μ₁, …}` with tail `π₁ = {μ₁, μ₂, …}` (condition (2) of ADP3 Exercise 3.1, p. 222,
for the set of all policies; the Assumption D counterpart of the first step of the proof of
Prop. 4.3.3, p. 247). -/
theorem Jπ_eq_Tμ_Jπ_tail (hD : M.AssumptionD Jbar) (hM : M.Monotone) (π : M.NSPolicy) :
    M.Jπ Jbar π = M.Tμ (π 0) (M.Jπ Jbar (M.tail π)) := by
  have hanti' := hD.antitone_Tπ hM (M.tail π)
  have hle : ∀ N, M.Tπ (M.tail π) N Jbar ≤ Jbar := fun N => hanti' (Nat.zero_le N)
  funext x
  rw [hD.Jπ_eq_iInf hM π, hD.Jπ_eq_iInf hM (M.tail π), Tμ_apply,
    hD.H_iInf hM hanti' hle ((π 0).mem x), iInf_apply]
  have hstep : ∀ m, M.H x ((π 0) x) (M.Tπ (M.tail π) m Jbar) = M.Tπ π (m + 1) Jbar x :=
    fun m => by rw [Tπ_succ']; rfl
  simp only [hstep]
  exact (_root_.Antitone.iInf_nat_add (f := fun N => M.Tπ π N Jbar x)
    (fun _ _ hab => hD.antitone_Tπ hM π hab x) 1).symm

/-- **ADP3 Prop. 4.3.1, case of Assumption D** (p. 243): for every policy `μ ∈ 𝓜`,
`J_μ = T_μ J_μ`. (The book: "The proof for the case of Assumption D is similar.") -/
theorem Jμ_eq_Tμ_Jμ (hD : M.AssumptionD Jbar) (hM : M.Monotone) (μ : M.Policy) :
    M.Jμ Jbar μ = M.Tμ μ (M.Jμ Jbar μ) := by
  rw [Jμ_eq_Jπ_stationary]
  exact hD.Jπ_eq_Tμ_Jπ_tail hM (M.stationary μ)

/-- The inequality `J* ≥ T J*` under Assumption D: for every `π`,
`J_π = T_{μ₀} J_{π₁} ≥ T_{μ₀} J* ≥ T J*`. This is one half of the first assertion of
ADP3 Prop. 4.3.6 (p. 250), proved here without Prop. 4.3.5 (the book's route). The reverse
inequality `J* ≤ T J*` is **not** formalized here. -/
theorem T_Jopt_le (hD : M.AssumptionD Jbar) (hM : M.Monotone) :
    M.T (M.Jopt Jbar) ≤ M.Jopt Jbar :=
  M.le_Jopt fun π => by
    rw [hD.Jπ_eq_Tμ_Jπ_tail hM π]
    exact (M.T_le_Tμ (π 0) _).trans (hM.Tμ_mono (π 0) (M.Jopt_le_Jπ Jbar (M.tail π)))

/-- **ADP3 Prop. 4.3.7** (p. 251): let Assumption D hold. Then for every `μ ∈ 𝓜`,
`J_μ = T_μ J_μ`. Furthermore, if `J' ∈ E(X)` is such that `J' ≤ J̄` and `J' ≤ T_μ J'`, then
`J' ≤ J_μ`.

The second assertion uses only monotonicity (`Monotone.le_Jμ_of_le_Tμ`). -/
theorem Jμ_eq_Tμ_Jμ_and_forall_le_Jμ (hD : M.AssumptionD Jbar) (hM : M.Monotone)
    (μ : M.Policy) :
    M.Jμ Jbar μ = M.Tμ μ (M.Jμ Jbar μ) ∧
      ∀ J' : X → EReal, J' ≤ Jbar → J' ≤ M.Tμ μ J' → J' ≤ M.Jμ Jbar μ :=
  ⟨hD.Jμ_eq_Tμ_Jμ hM μ, fun _ h₁ h₂ => hM.le_Jμ_of_le_Tμ h₁ h₂⟩

/-- ADP3 Prop. 4.3.7 (p. 251), restated: under Assumption D, `J_μ` is the greatest function
`J' ≤ J̄` with `J' ≤ T_μ J'`; in particular it is the largest fixed point of `T_μ` below
`J̄`. -/
theorem isGreatest_Jμ (hD : M.AssumptionD Jbar) (hM : M.Monotone) (μ : M.Policy) :
    IsGreatest {J' : X → EReal | J' ≤ Jbar ∧ J' ≤ M.Tμ μ J'} (M.Jμ Jbar μ) :=
  ⟨⟨hD.Jμ_le_Jbar hM μ, (hD.Jμ_eq_Tμ_Jμ hM μ).le⟩, fun _ hJ' => hM.le_Jμ_of_le_Tμ hJ'.1 hJ'.2⟩

end AssumptionD

/-! ### Proposition 4.3.1 -/

/-- **ADP3 Prop. 4.3.1** (p. 243): let Assumption I or Assumption D hold. Then for every
policy `μ ∈ 𝓜`, we have `J_μ = T_μ J_μ`.

The monotonicity Assumption 4.1.1, a standing assumption of ADP3 Chapter 4, is the explicit
hypothesis `hM`. Only parts (a) and (b) of the assumptions are used. -/
theorem Jμ_eq_Tμ_Jμ_of_assumptionI_or_assumptionD (hM : M.Monotone)
    (h : M.AssumptionI Jbar ∨ M.AssumptionD Jbar) (μ : M.Policy) :
    M.Jμ Jbar μ = M.Tμ μ (M.Jμ Jbar μ) :=
  h.elim (fun hI => hI.Jμ_eq_Tμ_Jμ hM μ) (fun hD => hD.Jμ_eq_Tμ_Jμ hM μ)

/-! ### The same results from parts (a) and (b) of Assumption I alone

The three results below do not need `J̄ > −∞` or part (c) of Assumption I: they follow from
monotonicity, the inequality `J̄(x) ≤ H(x,u,J̄)` and continuity from below. They are stated here
with exactly those hypotheses, so that the reduction is a theorem and not only a remark in a
docstring. Proofs by the third Reviewer (`REVIEWS/R3_extended_real_review.md`, Appendix A.1):
they are the proofs above with the bundle `AssumptionI` replaced by the two hypotheses used. -/

/-- `J_π = T_{μ₀} J_{π₁}` from monotonicity, `J̄ ≤ H(·,·,J̄)` and continuity from below
(parts (a), (b) of ADP3 Assumption I, without `J̄ > −∞` and without part (c)). -/
theorem Jπ_eq_Tμ_Jπ_tail_of_le_of_tendsto (hM : M.Monotone)
    (ha : ∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar)
    (hb : ∀ Jm : ℕ → X → EReal, _root_.Monotone Jm → (∀ m, Jbar ≤ Jm m) →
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

/-- **ADP3 Prop. 4.3.1 (case I), and the first assertion of Prop. 4.3.4, under weaker
hypotheses**: `J_μ = T_μ J_μ` from monotonicity and parts (a) (the inequality) and (b) of
Assumption I; neither `J̄ > −∞` nor part (c) is needed. -/
theorem Jμ_eq_Tμ_Jμ_of_le_of_tendsto (hM : M.Monotone)
    (ha : ∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar)
    (hb : ∀ Jm : ℕ → X → EReal, _root_.Monotone Jm → (∀ m, Jbar ≤ Jm m) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m))))
    (μ : M.Policy) : M.Jμ Jbar μ = M.Tμ μ (M.Jμ Jbar μ) := by
  rw [Jμ_eq_Jπ_stationary]
  exact Jπ_eq_Tμ_Jπ_tail_of_le_of_tendsto hM ha hb (M.stationary μ)

/-- **`T J* ≤ J*` (ADP3 p. 247) under weaker hypotheses**: from monotonicity and parts (a)
(the inequality) and (b) of Assumption I; neither `J̄ > −∞` nor part (c) is needed. -/
theorem T_Jopt_le_of_le_of_tendsto (hM : M.Monotone)
    (ha : ∀ x, ∀ u ∈ M.ctrl x, Jbar x ≤ M.H x u Jbar)
    (hb : ∀ Jm : ℕ → X → EReal, _root_.Monotone Jm → (∀ m, Jbar ≤ Jm m) →
      ∀ x, ∀ u ∈ M.ctrl x, Tendsto (fun m => M.H x u (Jm m)) atTop (𝓝 (M.H x u (⨆ m, Jm m)))) :
    M.T (M.Jopt Jbar) ≤ M.Jopt Jbar :=
  M.le_Jopt fun π => by
    rw [Jπ_eq_Tμ_Jπ_tail_of_le_of_tendsto hM ha hb π]
    exact (M.T_le_Tμ (π 0) _).trans (hM.Tμ_mono (π 0) (M.Jopt_le_Jπ Jbar (M.tail π)))

/-! ### Sanity check: the assumptions are satisfiable

The example below is deliberately minimal (it only shows that the hypotheses are consistent).
Substantial instances — Assumption I for `H(x,u,J) = g(x,u) + J(f(x,u))` with `g ≥ 0`, and
Assumption D for `g ≤ 0` — are worked out in `REVIEWS/R3_extended_real_review.md`, Appendix A.5,
and are waiting to be moved into `Instances/` (`docs/ROADMAP.md`). -/

/-- Assumptions I and D are satisfiable, even simultaneously, so the results above are not
vacuous: the one-state, one-control model with `H(x, u, J) = J(x)` and `J̄ = 0` is monotone
and satisfies both (with `α = 1` in I(c)). -/
example : ∃ M : Model Unit Unit EReal, M.Monotone ∧ M.AssumptionI 0 ∧ M.AssumptionD 0 := by
  refine ⟨⟨fun _ => Set.univ, fun _ => ⟨(), trivial⟩, fun x _ J => J x⟩,
    fun _ _ h x _ _ => h x,
    ⟨fun _ => EReal.bot_lt_zero, fun _ _ _ => le_rfl, ?_, ?_⟩, ⟨fun _ _ _ => le_rfl, ?_⟩⟩
  · intro Jm hmono _ x _ _
    change Tendsto (fun m => Jm m x) atTop (𝓝 ((⨆ m, Jm m) x))
    rw [iSup_apply]
    exact tendsto_atTop_iSup fun _ _ hab => hmono hab x
  · exact ⟨1, one_pos, fun r _ J _ x _ _ => by simp⟩
  · intro Jm hanti _ x _ _
    change Tendsto (fun m => Jm m x) atTop (𝓝 ((⨅ m, Jm m) x))
    rw [iInf_apply]
    exact tendsto_atTop_iInf fun _ _ hab => hanti hab x

end Model

end AbstractDP
