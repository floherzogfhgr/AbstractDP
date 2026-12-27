/-
Track T1 — AbstractDP.  Contractive/Space.lean
The weighted sup-norm space `B(X)` and its completeness.

Source: ADP3 §1.2.2 (pp. 7–8), §2.1 (p. 55), Appendix B.2 (pp. 385–386), eq. (B.3).

Design note (DESIGN.md, D4): `B(X)` is a *structure*, not a subtype of `X → ℝ`. A subtype would
inherit the product topology of `X → ℝ`, which differs from the norm topology used in ADP3.
-/
import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Filter Topology

namespace AbstractDP

/-- A **weight function** `v : X → ℝ` with `v(x) > 0` for all `x` (ADP3 p. 7; App. B.2 p. 385). -/
structure Weight (X : Type*) where
  /-- The underlying function. -/
  toFun : X → ℝ
  /-- Positivity. -/
  pos' : ∀ x, 0 < toFun x

namespace Weight

variable {X : Type*}

instance : CoeFun (Weight X) (fun _ => X → ℝ) := ⟨Weight.toFun⟩

theorem pos (v : Weight X) (x : X) : 0 < v x := v.pos' x

theorem ne_zero (v : Weight X) (x : X) : v x ≠ 0 := (v.pos x).ne'

/-- The unweighted case `v ≡ 1` (ADP3 p. 386). -/
protected def one (X : Type*) : Weight X := ⟨fun _ => 1, fun _ => one_pos⟩

@[simp] theorem one_apply (x : X) : Weight.one X x = 1 := rfl

end Weight

variable {X : Type*}

/-- `IsWBdd v J` means `J ∈ B(X)`: the function `J(x)/v(x)` is bounded as `x` ranges over `X`
(ADP3 p. 8; App. B.2 p. 385). Stated without division: `∃ c, ∀ x, |J x| ≤ c * v x`. -/
def IsWBdd (v : Weight X) (J : X → ℝ) : Prop := ∃ c : ℝ, ∀ x, |J x| ≤ c * v x

namespace IsWBdd

variable {v : Weight X} {J J' : X → ℝ}

theorem zero : IsWBdd v (0 : X → ℝ) := ⟨0, fun x => by simp⟩

theorem add (h : IsWBdd v J) (h' : IsWBdd v J') : IsWBdd v (J + J') := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', fun x => ?_⟩
  calc |J x + J' x| ≤ |J x| + |J' x| := abs_add_le _ _
    _ ≤ c * v x + c' * v x := add_le_add (hc x) (hc' x)
    _ = (c + c') * v x := by ring

theorem smul (a : ℝ) (h : IsWBdd v J) : IsWBdd v (a • J) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨|a| * c, fun x => ?_⟩
  calc |a • J x| = |a| * |J x| := by rw [smul_eq_mul, abs_mul]
    _ ≤ |a| * (c * v x) := mul_le_mul_of_nonneg_left (hc x) (abs_nonneg a)
    _ = |a| * c * v x := by ring

theorem neg (h : IsWBdd v J) : IsWBdd v (-J) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x => by simpa using hc x⟩

theorem sub (h : IsWBdd v J) (h' : IsWBdd v J') : IsWBdd v (J - J') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

/-- Two-sided bounds give membership in `B(X)`. -/
theorem of_le_of_le {c c' : ℝ} (hl : ∀ x, -(c * v x) ≤ J x) (hu : ∀ x, J x ≤ c' * v x) :
    IsWBdd v J := by
  refine ⟨max c c', fun x => abs_le.2 ⟨?_, ?_⟩⟩
  · have : c * v x ≤ max c c' * v x := mul_le_mul_of_nonneg_right (le_max_left _ _) (v.pos x).le
    linarith [hl x]
  · exact (hu x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (v.pos x).le)

end IsWBdd

/-- "`J ∈ B(X)`" as a set of raw functions, for use with `Model.MonotoneOn`. -/
def WBddSet (v : Weight X) : Set (X → ℝ) := {J | IsWBdd v J}

@[simp] theorem mem_WBddSet {v : Weight X} {J : X → ℝ} : J ∈ WBddSet v ↔ IsWBdd v J := Iff.rfl

/-- **`B(X)`**: the space of real-valued functions `J` on `X` such that `J(x)/v(x)` is bounded
(ADP3 p. 8; App. B.2 p. 385), as a type of bundled functions. -/
structure WBdd (v : Weight X) where
  /-- The underlying function. -/
  toFun : X → ℝ
  /-- `J ∈ B(X)`. -/
  isWBdd' : IsWBdd v toFun

namespace WBdd

variable {v : Weight X}

instance : FunLike (WBdd v) X ℝ where
  coe := toFun
  coe_injective := fun J J' h => by cases J; cases J'; congr

@[ext] theorem ext {J J' : WBdd v} (h : ∀ x, J x = J' x) : J = J' := DFunLike.ext _ _ h

theorem isWBdd (J : WBdd v) : IsWBdd v J := J.isWBdd'

@[simp] theorem coe_mk (J : X → ℝ) (hJ : IsWBdd v J) : ⇑(⟨J, hJ⟩ : WBdd v) = J := rfl

instance : Zero (WBdd v) := ⟨⟨0, IsWBdd.zero⟩⟩
instance : Add (WBdd v) := ⟨fun J J' => ⟨J + J', J.isWBdd.add J'.isWBdd⟩⟩
instance : Neg (WBdd v) := ⟨fun J => ⟨-J, J.isWBdd.neg⟩⟩
instance : Sub (WBdd v) := ⟨fun J J' => ⟨J - J', J.isWBdd.sub J'.isWBdd⟩⟩
instance : SMul ℝ (WBdd v) := ⟨fun a J => ⟨a • ⇑J, J.isWBdd.smul a⟩⟩
instance : SMul ℕ (WBdd v) :=
  ⟨fun n J => ⟨n • ⇑J, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact J.isWBdd.smul _⟩⟩
instance : SMul ℤ (WBdd v) :=
  ⟨fun n J => ⟨n • ⇑J, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact J.isWBdd.smul _⟩⟩

@[simp] theorem coe_zero : ⇑(0 : WBdd v) = 0 := rfl
@[simp] theorem coe_add (J J' : WBdd v) : ⇑(J + J') = J + J' := rfl
@[simp] theorem coe_neg (J : WBdd v) : ⇑(-J) = -J := rfl
@[simp] theorem coe_sub (J J' : WBdd v) : ⇑(J - J') = J - J' := rfl
@[simp] theorem coe_smul (a : ℝ) (J : WBdd v) : ⇑(a • J) = a • ⇑J := rfl

@[simp] theorem zero_apply (x : X) : (0 : WBdd v) x = 0 := rfl
@[simp] theorem add_apply (J J' : WBdd v) (x : X) : (J + J') x = J x + J' x := rfl
@[simp] theorem neg_apply (J : WBdd v) (x : X) : (-J) x = -J x := rfl
@[simp] theorem sub_apply (J J' : WBdd v) (x : X) : (J - J') x = J x - J' x := rfl
@[simp] theorem smul_apply (a : ℝ) (J : WBdd v) (x : X) : (a • J) x = a * J x := rfl

instance : AddCommGroup (WBdd v) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Coercion to functions as an additive homomorphism. -/
def coeHom : WBdd v →+ (X → ℝ) where
  toFun := (⇑)
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ (WBdd v) :=
  Function.Injective.module ℝ coeHom DFunLike.coe_injective fun _ _ => rfl

/-- The pointwise order on `B(X)` (ADP3 footnote p. 7: inequalities between functions are
pointwise). -/
instance : PartialOrder (WBdd v) := PartialOrder.lift (fun J => ⇑J) DFunLike.coe_injective

theorem le_def {J J' : WBdd v} : J ≤ J' ↔ ∀ x, J x ≤ J' x := Iff.rfl

theorem coe_mem_WBddSet (J : WBdd v) : ⇑J ∈ WBddSet v := J.isWBdd

/-- Addition on `B(X)` is monotone for the pointwise order. -/
instance : IsOrderedAddMonoid (WBdd v) where
  add_le_add_left := fun a b h c x => by
    have hx : a x ≤ b x := h x
    simp only [add_apply]
    linarith

/-- The weighted sup-norm `‖J‖ = sup_x |J(x)| / v(x)` (ADP3 p. 8; eq. (B.3)) as a function. -/
noncomputable def wnorm (J : WBdd v) : ℝ := ⨆ x, |J x| / v x

theorem bddAbove_range (J : WBdd v) : BddAbove (Set.range fun x => |J x| / v x) := by
  obtain ⟨c, hc⟩ := J.isWBdd
  refine ⟨c, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (div_le_iff₀ (v.pos x)).2 (hc x)

theorem wnorm_nonneg (J : WBdd v) : 0 ≤ wnorm J :=
  Real.iSup_nonneg fun x => div_nonneg (abs_nonneg _) (v.pos x).le

theorem abs_apply_le_wnorm (J : WBdd v) (x : X) : |J x| ≤ wnorm J * v x :=
  (div_le_iff₀ (v.pos x)).1 (le_ciSup (bddAbove_range J) x)

theorem wnorm_le_iff {J : WBdd v} {c : ℝ} (hc : 0 ≤ c) :
    wnorm J ≤ c ↔ ∀ x, |J x| ≤ c * v x := by
  constructor
  · intro h x
    exact (abs_apply_le_wnorm J x).trans (mul_le_mul_of_nonneg_right h (v.pos x).le)
  · intro h
    exact Real.iSup_le (fun x => (div_le_iff₀ (v.pos x)).2 (h x)) hc

/-- `B(X)` with the weighted sup-norm is a normed group (ADP3 App. B.2: "it is easily verified
that ‖·‖ thus defined has the required properties for being a norm"). -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (WBdd v) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := wnorm
      map_zero' := by
        refine le_antisymm ((wnorm_le_iff le_rfl).2 fun x => ?_) (wnorm_nonneg _)
        simp
      add_le' := fun J J' => by
        refine (wnorm_le_iff (add_nonneg (wnorm_nonneg J) (wnorm_nonneg J'))).2 fun x => ?_
        calc |(J + J') x| ≤ |J x| + |J' x| := abs_add_le _ _
          _ ≤ wnorm J * v x + wnorm J' * v x :=
            add_le_add (abs_apply_le_wnorm J x) (abs_apply_le_wnorm J' x)
          _ = (wnorm J + wnorm J') * v x := by ring
      neg' := fun J => by
        refine le_antisymm ((wnorm_le_iff (wnorm_nonneg J)).2 fun x => ?_)
          ((wnorm_le_iff (wnorm_nonneg (-J))).2 fun x => ?_)
        · simpa using abs_apply_le_wnorm J x
        · simpa using abs_apply_le_wnorm (-J) x
      eq_zero_of_map_eq_zero' := fun J hJ => by
        ext x
        have h := abs_apply_le_wnorm J x
        rw [hJ, zero_mul] at h
        simpa using abs_nonpos_iff.1 h }

/-- The norm on `B(X)` is the weighted sup-norm (ADP3 eq. (B.3)). -/
theorem norm_def (J : WBdd v) : ‖J‖ = ⨆ x, |J x| / v x := rfl

/-- `|J(x)| ≤ ‖J‖ v(x)`. -/
theorem abs_apply_le (J : WBdd v) (x : X) : |J x| ≤ ‖J‖ * v x := abs_apply_le_wnorm J x

/-- Characterization of the norm used throughout: `‖J‖ ≤ c ↔ ∀ x, |J(x)| ≤ c v(x)`. -/
theorem norm_le_iff {J : WBdd v} {c : ℝ} (hc : 0 ≤ c) : ‖J‖ ≤ c ↔ ∀ x, |J x| ≤ c * v x :=
  wnorm_le_iff hc

theorem apply_le (J : WBdd v) (x : X) : J x ≤ ‖J‖ * v x :=
  (le_abs_self _).trans (abs_apply_le J x)

theorem neg_le_apply (J : WBdd v) (x : X) : -(‖J‖ * v x) ≤ J x :=
  neg_le_of_abs_le (abs_apply_le J x)

/-- `|J(x) - J'(x)| ≤ ‖J - J'‖ v(x)`. -/
theorem abs_sub_apply_le (J J' : WBdd v) (x : X) : |J x - J' x| ≤ ‖J - J'‖ * v x :=
  abs_apply_le (J - J') x

theorem norm_sub_le_iff {J J' : WBdd v} {c : ℝ} (hc : 0 ≤ c) :
    ‖J - J'‖ ≤ c ↔ ∀ x, |J x - J' x| ≤ c * v x := norm_le_iff hc

/-- One-sided form: `J ≤ J' + ‖J - J'‖ v` (pointwise). -/
theorem apply_le_add (J J' : WBdd v) (x : X) : J x ≤ J' x + ‖J - J'‖ * v x := by
  have := (abs_le.1 (abs_sub_apply_le J J' x)).2
  linarith

noncomputable instance instNormedSpace : NormedSpace ℝ (WBdd v) where
  norm_smul_le a J := by
    refine (norm_le_iff (mul_nonneg (norm_nonneg a) (norm_nonneg J))).2 fun x => ?_
    calc |(a • J) x| = |a| * |J x| := by rw [smul_apply, abs_mul]
      _ ≤ |a| * (‖J‖ * v x) := mul_le_mul_of_nonneg_left (abs_apply_le J x) (abs_nonneg a)
      _ = ‖a‖ * ‖J‖ * v x := by rw [Real.norm_eq_abs]; ring

/-- **`B(X)` is complete under the weighted sup-norm** (ADP3 App. B.2, pp. 385–386). -/
instance instCompleteSpace : CompleteSpace (WBdd v) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb0, hb, hblim⟩ := cauchySeq_iff_le_tendsto_0.1 hu
  -- pointwise bound from the uniform one
  have hpt : ∀ n m N, N ≤ n → N ≤ m → ∀ x, |u n x - u m x| ≤ b N * v x := by
    intro n m N hn hm x
    have h := abs_sub_apply_le (u n) (u m) x
    rw [← dist_eq_norm (u n) (u m)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hb n m N hn hm) (v.pos x).le)
  -- each coordinate sequence is Cauchy in ℝ, hence converges
  have hcau : ∀ x, CauchySeq fun n => u n x := by
    intro x
    refine cauchySeq_iff_le_tendsto_0.2 ⟨fun N => b N * v x,
      fun N => mul_nonneg (hb0 N) (v.pos x).le, fun n m N hn hm => ?_, ?_⟩
    · rw [Real.dist_eq]; exact hpt n m N hn hm x
    · simpa using hblim.mul_const (v x)
  choose J hJ using fun x => cauchySeq_tendsto_of_complete (hcau x)
  -- pass to the limit in `m`
  have key : ∀ N n, N ≤ n → ∀ x, |u n x - J x| ≤ b N * v x := by
    intro N n hn x
    refine le_of_tendsto ((tendsto_const_nhds.sub (hJ x)).abs)
      (eventually_atTop.2 ⟨N, fun m hm => hpt n m N hn hm x⟩)
  have hJmem : IsWBdd v J := by
    refine ⟨‖u 0‖ + b 0, fun x => ?_⟩
    have h1 := abs_apply_le (u 0) x
    have h2 := key 0 0 le_rfl x
    have h3 : |J x| ≤ |u 0 x| + |u 0 x - J x| := by
      have := abs_sub_abs_le_abs_sub (J x) (u 0 x)
      rw [abs_sub_comm (J x) (u 0 x)] at this
      linarith
    calc |J x| ≤ |u 0 x| + |u 0 x - J x| := h3
      _ ≤ ‖u 0‖ * v x + b 0 * v x := add_le_add h1 h2
      _ = (‖u 0‖ + b 0) * v x := by ring
  refine ⟨⟨J, hJmem⟩, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hblim
  rw [dist_eq_norm]
  exact (norm_le_iff (hb0 n)).2 fun x => key n n le_rfl x

/-- The weight function itself, as an element of `B(X)` (ADP3 uses `‖v‖ = 1`, p. 59). -/
def weight (v : Weight X) : WBdd v := ⟨v, 1, fun x => by rw [one_mul, abs_of_pos (v.pos x)]⟩

@[simp] theorem weight_apply (x : X) : weight v x = v x := rfl

theorem norm_weight_le : ‖weight v‖ ≤ 1 :=
  (norm_le_iff zero_le_one).2 fun x => by rw [weight_apply, one_mul, abs_of_pos (v.pos x)]

/-- `‖v‖ = 1` (ADP3 p. 59); requires `X` nonempty (implicit in ADP3, App. A.2 p. 379). -/
theorem norm_weight [Nonempty X] : ‖weight v‖ = 1 := by
  refine le_antisymm norm_weight_le ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h := abs_apply_le (weight v) x
  rw [weight_apply, abs_of_pos (v.pos x)] at h
  exact (le_mul_iff_one_le_left (v.pos x)).1 h

/-- Norm convergence implies pointwise convergence (ADP3 App. A.2 p. 380 distinguishes the
two modes of convergence). -/
theorem tendsto_apply {ι : Type*} {l : Filter ι} {u : ι → WBdd v} {J : WBdd v}
    (h : Tendsto u l (𝓝 J)) (x : X) : Tendsto (fun i => u i x) l (𝓝 (J x)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) (by simpa using h.mul_const (v x))
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_sub_apply_le (u i) J x

/-- The pointwise order on `B(X)` is closed under norm limits. -/
theorem le_of_tendsto_of_le {u u' : ℕ → WBdd v} {J J' : WBdd v}
    (h : Tendsto u atTop (𝓝 J)) (h' : Tendsto u' atTop (𝓝 J')) (hle : ∀ n, u n ≤ u' n) :
    J ≤ J' :=
  fun x => le_of_tendsto_of_tendsto' (tendsto_apply h x) (tendsto_apply h' x) fun n => hle n x

end WBdd

end AbstractDP
