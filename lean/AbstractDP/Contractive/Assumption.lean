/-
Track T1 — AbstractDP.  Contractive/Assumption.lean
The contraction assumption, the operators `T_μ, T : B(X) → B(X)`, result C1 (`T` is a
contraction), and the definitions of `J_μ` and `J*` as fixed points.

Source: ADP3 §1.2.2 (pp. 7–9), Assumption 1.2.2 = 2.1.2, eqs. (1.8)–(1.9); §2.1 (pp. 54–56),
Prop. 2.1.1(a).
-/
import AbstractDP.Basic.Model
import AbstractDP.Contractive.Space
import Mathlib.Topology.MetricSpace.Contracting

open Filter Topology NNReal

namespace AbstractDP

namespace Model

variable {X U : Type*}

/-- If every `T_μ` maps `J ∈ B(X)` into `B(X)` and the infimum defining `(T J)(x)` is finite,
then `T J ∈ B(X)`.

ADP3 Assumption 2.1.2 lists "`T J ∈ B(X)`" as a requirement; given the standing assumption
that `T J` is real-valued (footnote ‡, p. 5) it is redundant: choose `μ(x)` within `v(x)` of the
infimum (axiom of choice), then `T_μ J − v ≤ T J ≤ T_μ J`. Found and machine-checked by the P0
Reviewer (`REVIEWS/P0_review.md`, Finding 7). -/
theorem isWBdd_T_of_isWBdd_Tμ (M : Model X U ℝ) (v : Weight X) {J : X → ℝ}
    (hTμ : ∀ μ : M.Policy, IsWBdd v (M.Tμ μ J))
    (hbdd : ∀ x, BddBelow (Set.range fun u : M.ctrl x => M.H x u J)) :
    IsWBdd v (M.T J) := by
  have hex : ∀ x, ∃ u : M.ctrl x, M.H x u J < M.T J x + v x := by
    intro x
    have : Nonempty (M.ctrl x) := (M.ctrl_nonempty x).to_subtype
    exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (v.pos x))
  choose f hf using hex
  let μ : M.Policy := ⟨fun x => (f x : U), fun x => (f x).2⟩
  obtain ⟨c, hc⟩ := hTμ μ
  refine IsWBdd.of_le_of_le (c := c + 1) (c' := c) (fun x => ?_) (fun x => ?_)
  · have h1 := (abs_le.1 (hc x)).1
    have h2 := hf x
    have h3 : M.Tμ μ J x = M.H x (f x) J := rfl
    rw [h3] at h1
    nlinarith [v.pos x]
  · have h1 := (abs_le.1 (hc x)).2
    have h2 : M.T J x ≤ M.H x (f x) J := ciInf_le (hbdd x) (f x)
    have h3 : M.Tμ μ J x = M.H x (f x) J := rfl
    rw [h3] at h1
    linarith

/-- **Contraction assumption** (ADP3 Assumption 1.2.2 = Assumption 2.1.2, pp. 8, 55), for a
real-valued model `M`, weight function `v` and modulus `α`.

Fields, with their source:
* `α_nonneg`, `α_lt_one`: ADP3 requires `α ∈ (0,1)`; we admit `α = 0` as well
  (ASSUMPTIONS_LOG A-003).
* `Tμ_mem`: "for all `J ∈ B(X)` and `μ ∈ 𝓜`, the function `T_μ J` belongs to `B(X)`".
* `bddBelow_H`: the infimum defining `(T J)(x)` is finite. ADP3 assumes that `T J` is real-valued
  for every real-valued `J` (footnote ‡, p. 5); we need it only for `J ∈ B(X)`
  (ASSUMPTIONS_LOG A-002).
* `contraction`: `‖T_μ J − T_μ J'‖ ≤ α ‖J − J'‖` for all `J, J' ∈ B(X)`, `μ ∈ 𝓜` (eq. (1.8)).

ADP3 also lists "`T J ∈ B(X)`". It is not a field because it follows from `Tμ_mem` and
`bddBelow_H`; see `Model.Contractive.T_mem`. So this structure is equivalent to Assumption 2.1.2
together with the standing real-valuedness assumption restricted to `B(X)`, with `α = 0`
allowed. It is *weaker* than the book's hypotheses; counterexamples to book statements must
therefore check the book's stronger form separately (as `Counterexamples/Prop212.lean` does). -/
structure Contractive (M : Model X U ℝ) (v : Weight X) (α : ℝ) : Prop where
  /-- `0 ≤ α`. -/
  α_nonneg : 0 ≤ α
  /-- `α < 1`. -/
  α_lt_one : α < 1
  /-- `T_μ` maps `B(X)` into `B(X)`. -/
  Tμ_mem : ∀ (μ : M.Policy) {J : X → ℝ}, IsWBdd v J → IsWBdd v (M.Tμ μ J)
  /-- For `J ∈ B(X)` the set `{H(x,u,J) | u ∈ U(x)}` is bounded below, so that `(T J)(x)` is a
  genuine (finite) infimum. -/
  bddBelow_H : ∀ {J : X → ℝ}, IsWBdd v J →
    ∀ x, BddBelow (Set.range fun u : M.ctrl x => M.H x u J)
  /-- The contraction inequality (1.8). -/
  contraction : ∀ (μ : M.Policy) (J J' : WBdd v),
    ‖(⟨M.Tμ μ J, Tμ_mem μ J.isWBdd⟩ : WBdd v) - ⟨M.Tμ μ J', Tμ_mem μ J'.isWBdd⟩‖ ≤ α * ‖J - J'‖

namespace Contractive

variable {M : Model X U ℝ} {v : Weight X} {α : ℝ} (hC : M.Contractive v α)

include hC in
theorem one_sub_α_pos : 0 < 1 - α := sub_pos.2 hC.α_lt_one

include hC in
/-- `T` maps `B(X)` into `B(X)` (the remaining part of the first sentence of ADP3
Assumption 2.1.2; derived, see `Model.isWBdd_T_of_isWBdd_Tμ`). -/
theorem T_mem {J : X → ℝ} (hJ : IsWBdd v J) : IsWBdd v (M.T J) :=
  M.isWBdd_T_of_isWBdd_Tμ v (fun μ => hC.Tμ_mem μ hJ) (hC.bddBelow_H hJ)

/-- The modulus `α` as a nonnegative real. -/
def αNN (hC : M.Contractive v α) : ℝ≥0 := ⟨α, hC.α_nonneg⟩

@[simp] theorem coe_αNN : (hC.αNN : ℝ) = α := rfl

theorem αNN_lt_one : hC.αNN < 1 := by
  rw [← NNReal.coe_lt_coe]; exact hC.α_lt_one

/-- `T_μ` as a self-map of `B(X)`. -/
def Tμ (hC : M.Contractive v α) (μ : M.Policy) (J : WBdd v) : WBdd v :=
  ⟨M.Tμ μ J, hC.Tμ_mem μ J.isWBdd⟩

/-- `T` as a self-map of `B(X)`. -/
noncomputable def T (hC : M.Contractive v α) (J : WBdd v) : WBdd v :=
  ⟨M.T J, hC.T_mem J.isWBdd⟩

@[simp] theorem Tμ_apply (μ : M.Policy) (J : WBdd v) (x : X) :
    hC.Tμ μ J x = M.H x (μ x) J := rfl

theorem T_apply (J : WBdd v) (x : X) : hC.T J x = ⨅ u : M.ctrl x, M.H x u J := rfl

@[simp] theorem coe_Tμ (μ : M.Policy) (J : WBdd v) : ⇑(hC.Tμ μ J) = M.Tμ μ J := rfl

@[simp] theorem coe_T (J : WBdd v) : ⇑(hC.T J) = M.T J := rfl

/-- `(T J)(x) ≤ H(x,u,J)` for `u ∈ U(x)`. -/
theorem T_le_H (J : WBdd v) {x : X} {u : U} (hu : u ∈ M.ctrl x) : hC.T J x ≤ M.H x u J :=
  ciInf_le (hC.bddBelow_H J.isWBdd x) (⟨u, hu⟩ : M.ctrl x)

/-- `T J ≤ T_μ J` (ADP3 p. 7: `T J = inf_μ T_μ J`). -/
theorem T_le_Tμ (μ : M.Policy) (J : WBdd v) : hC.T J ≤ hC.Tμ μ J :=
  fun x => hC.T_le_H J (μ.mem x)

/-- A lower bound for all `H(x,u,J)`, `u ∈ U(x)`, is a lower bound for `(T J)(x)`. -/
theorem le_T {J : WBdd v} {x : X} {c : ℝ} (h : ∀ u ∈ M.ctrl x, c ≤ M.H x u J) :
    c ≤ hC.T J x := by
  have : Nonempty (M.ctrl x) := (M.ctrl_nonempty x).to_subtype
  exact le_ciInf fun u => h u u.2

/-- The infimum in `(T J)(x)` is approached: for every `ε > 0` some `u ∈ U(x)` is `ε`-optimal. -/
theorem exists_H_lt (J : WBdd v) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ M.ctrl x, M.H x u J < hC.T J x + ε := by
  have : Nonempty (M.ctrl x) := (M.ctrl_nonempty x).to_subtype
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (hC.T J x) hε)
  exact ⟨u, u.2, hu⟩

/-- `‖T_μ J − T_μ J'‖ ≤ α ‖J − J'‖` (ADP3 eq. (1.8)). -/
theorem norm_Tμ_sub_le (μ : M.Policy) (J J' : WBdd v) :
    ‖hC.Tμ μ J - hC.Tμ μ J'‖ ≤ α * ‖J - J'‖ :=
  hC.contraction μ J J'

include hC in
/-- Pointwise form of the contraction assumption for `H`:
`H(x,u,J) ≤ H(x,u,J') + α ‖J − J'‖ v(x)` for all `x`, `u ∈ U(x)` (ADP3 p. 8, last display). -/
theorem H_le_H_add (J J' : WBdd v) {x : X} {u : U} (hu : u ∈ M.ctrl x) :
    M.H x u J ≤ M.H x u J' + α * ‖J - J'‖ * v x := by
  obtain ⟨μ, hμ⟩ := M.exists_policy_apply_eq hu
  have h1 := WBdd.apply_le_add (hC.Tμ μ J) (hC.Tμ μ J') x
  have h2 := mul_le_mul_of_nonneg_right (hC.norm_Tμ_sub_le μ J J') (v.pos x).le
  simp only [Tμ_apply, hμ] at h1
  linarith

/-- **C1** (ADP3 eq. (1.9), p. 8; Prop. 2.1.1(a)): `‖T J − T J'‖ ≤ α ‖J − J'‖` for all
`J, J' ∈ B(X)`. Uses only the contraction assumption. -/
theorem norm_T_sub_le (J J' : WBdd v) : ‖hC.T J - hC.T J'‖ ≤ α * ‖J - J'‖ := by
  have key : ∀ (J J' : WBdd v) (x : X), hC.T J x - hC.T J' x ≤ α * ‖J - J'‖ * v x := by
    intro J J' x
    have h : hC.T J x - α * ‖J - J'‖ * v x ≤ hC.T J' x := hC.le_T fun u hu => by
      have h1 := hC.T_le_H J hu
      have h2 := hC.H_le_H_add J J' hu
      linarith
    linarith
  refine (WBdd.norm_sub_le_iff (mul_nonneg hC.α_nonneg (norm_nonneg _))).2 fun x => ?_
  refine abs_sub_le_iff.2 ⟨key J J' x, ?_⟩
  have := key J' J x
  rwa [norm_sub_rev] at this

/-- `T_μ` is a contraction of `B(X)` with modulus `α` (ADP3 Prop. 2.1.1(a)). -/
theorem contractingWith_Tμ (μ : M.Policy) : ContractingWith hC.αNN (hC.Tμ μ) :=
  ⟨hC.αNN_lt_one, LipschitzWith.of_dist_le_mul fun J J' => by
    rw [dist_eq_norm, dist_eq_norm]; exact hC.norm_Tμ_sub_le μ J J'⟩

/-- **C1** (ADP3 Prop. 2.1.1(a)): `T` is a contraction of `B(X)` with modulus `α`. -/
theorem contractingWith_T : ContractingWith hC.αNN hC.T :=
  ⟨hC.αNN_lt_one, LipschitzWith.of_dist_le_mul fun J J' => by
    rw [dist_eq_norm, dist_eq_norm]; exact hC.norm_T_sub_le J J'⟩

/-- `J_μ`: the unique fixed point of `T_μ` in `B(X)` (ADP3 Prop. 2.1.1(a)). -/
noncomputable def Jμ (hC : M.Contractive v α) (μ : M.Policy) : WBdd v :=
  ContractingWith.fixedPoint (hC.Tμ μ) (hC.contractingWith_Tμ μ)

/-- `J*`: the unique fixed point of `T` in `B(X)` (ADP3 Prop. 2.1.1(a)). In Chapter 2 of ADP3
this is the *definition* of `J*`; its equality with `inf_π J_π` (`Model.JoptE`) is a claim
proved on p. 58 and formalized as `Model.Contractive.Jstar_eq_JoptE` (`Contractive/Bellman.lean`). -/
noncomputable def Jstar (hC : M.Contractive v α) : WBdd v :=
  ContractingWith.fixedPoint hC.T hC.contractingWith_T

/-- `T_μ J_μ = J_μ` (ADP3 Prop. 2.1.1(a); part of C2). -/
theorem Tμ_Jμ (μ : M.Policy) : hC.Tμ μ (hC.Jμ μ) = hC.Jμ μ :=
  (hC.contractingWith_Tμ μ).fixedPoint_isFixedPt

/-- `T J* = J*`: Bellman's equation (ADP3 Prop. 2.1.1(a); part of C3). -/
theorem T_Jstar : hC.T hC.Jstar = hC.Jstar :=
  hC.contractingWith_T.fixedPoint_isFixedPt

/-- `J_μ` is the only fixed point of `T_μ` in `B(X)` (ADP3 Prop. 2.1.1(a); part of C2). -/
theorem eq_Jμ_of_Tμ_eq {μ : M.Policy} {J : WBdd v} (h : hC.Tμ μ J = J) : J = hC.Jμ μ :=
  (hC.contractingWith_Tμ μ).fixedPoint_unique h

/-- `J*` is the only fixed point of `T` in `B(X)` (ADP3 Prop. 2.1.1(a); part of C3). -/
theorem eq_Jstar_of_T_eq {J : WBdd v} (h : hC.T J = J) : J = hC.Jstar :=
  hC.contractingWith_T.fixedPoint_unique h

end Contractive

end Model

end AbstractDP
