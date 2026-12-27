/-
Track T1 — AbstractDP.  Instances/FiniteMDP.lean
Instance IM1: the finite-state discounted Markovian decision problem (MDP) as a contractive
abstract DP model.

Source: ADP3 Example 1.2.2 (p. 12); the general stochastic optimal control model is Example 1.2.1
(pp. 10–12, eqs. (1.10)–(1.12)). Transcription: DEFINITIONS.md §3 (IM1).
The last section formalizes ADP3 Example 2.2.1 (pp. 62–63): the one-step lookahead bound (2.6)
is attained.

## This file as a worked example: how to instantiate the abstract theory

1. **Data.** Collect the data of the concrete problem in a structure (`FiniteMDP`).
2. **Model.** Define `toModel : Model X U ℝ` by giving the control constraint sets and the
   mapping `H(x,u,J)`. The operators `T_μ` and `T` are then `D.toModel.Tμ μ` and `D.toModel.T`.
3. **Assumptions.** Prove `monotone : D.toModel.Monotone` (ADP3 Assumption 2.1.1) and
   `contractive : D.toModel.Contractive v α` (ADP3 Assumption 2.1.2) for a weight function `v`;
   here `v ≡ 1`, written `Weight.one X`. This is the only place where real work is needed, and
   it reduces to two estimates for `H` (`abs_H_le`, `abs_H_sub_H_le`).
4. **Harvest.** Every theorem of `AbstractDP/Contractive/*.lean` now applies, as
   `D.contractive.<name>`. Results that need monotonicity take the extra argument
   `D.monotoneOn`. The section "Results of the abstract theory" below restates the main ones in
   MDP notation; each proof is one line. Do not re-prove them.

Two points to keep in mind:
* Cost functions come in two forms. A *raw* function `J : X → ℝ` is what `D.toModel.T` acts on.
  A *bundled* function `J : WBdd (Weight.one X)` is an element of the Banach space `B(X)` of
  ADP3, with norm `‖J‖ = sup_x |J(x)|` (`FiniteMDP.norm_le_iff`); `D.contractive.T` acts on
  these, and `J*`, `J_μ` are bundled. A bundled function coerces to a raw one. On a finite state
  space every raw function can be bundled (`FiniteMDP.toWBdd`).
* The infimum in `(T J)(x) = inf_{u ∈ U(x)} H(x,u,J)` is taken over the subtype `↥(D.ctrl x)`.
-/
import AbstractDP.Contractive.Bellman
import AbstractDP.Contractive.Lookahead
import AbstractDP.Contractive.PI
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Stochastic

open Filter Topology

namespace AbstractDP

/-! ### Step 1: the data -/

/-- **Finite-state discounted MDP** (ADP3 Example 1.2.2, p. 12).

* `X` is the finite state space; `U` is the control space (any type; the constraint sets
  `ctrl x = U(x)` may be infinite);
* `P x u y` is the transition probability `p_xy(u)`;
* `g x u y` is the cost `g(x,u,y)` of a transition from `x` to `y` under control `u`, bounded by
  `B` (ADP3 eq. (1.12) in the form given in Example 1.2.2);
* `α` is the discount factor. ADP3 takes `α ∈ (0,1]` (p. 10) and requires `α < 1` for the
  contraction property; we admit `α = 0` as well (ASSUMPTIONS_LOG A-003).

The hypotheses on `P` and `g` are required only for admissible controls `u ∈ U(x)`. -/
structure FiniteMDP (X U : Type*) [Fintype X] where
  /-- The control constraint set `U(x)`. -/
  ctrl : X → Set U
  /-- `U(x)` is nonempty. -/
  ctrl_nonempty : ∀ x, (ctrl x).Nonempty
  /-- The transition probabilities `p_xy(u)`. -/
  P : X → U → X → ℝ
  /-- `p_xy(u) ≥ 0`. -/
  P_nonneg : ∀ x, ∀ u ∈ ctrl x, ∀ y, 0 ≤ P x u y
  /-- `Σ_y p_xy(u) = 1`. -/
  P_sum : ∀ x, ∀ u ∈ ctrl x, ∑ y, P x u y = 1
  /-- The cost per stage `g(x,u,y)`. -/
  g : X → U → X → ℝ
  /-- The bound `B` on the cost per stage. -/
  B : ℝ
  /-- `|g(x,u,y)| ≤ B` for all `x, y ∈ X`, `u ∈ U(x)`. -/
  g_bdd : ∀ x, ∀ u ∈ ctrl x, ∀ y, |g x u y| ≤ B
  /-- The discount factor. -/
  α : ℝ
  /-- `0 ≤ α`. -/
  α_nonneg : 0 ≤ α
  /-- `α < 1`. -/
  α_lt_one : α < 1

namespace FiniteMDP

/-- A finite-state discounted MDP with a **finite control space**. ADP3 Example 1.2.2 notes
that the boundedness condition on `g` holds "more simply, when `U` is a finite set": the bound
`B = Σ_{x,u,y} |g(x,u,y)|` is supplied automatically. -/
noncomputable def ofFintype {X U : Type*} [Fintype X] [Fintype U] (ctrl : X → Set U)
    (ctrl_nonempty : ∀ x, (ctrl x).Nonempty) (P : X → U → X → ℝ)
    (P_nonneg : ∀ x, ∀ u ∈ ctrl x, ∀ y, 0 ≤ P x u y)
    (P_sum : ∀ x, ∀ u ∈ ctrl x, ∑ y, P x u y = 1) (g : X → U → X → ℝ) (α : ℝ)
    (α_nonneg : 0 ≤ α) (α_lt_one : α < 1) : FiniteMDP X U where
  ctrl := ctrl
  ctrl_nonempty := ctrl_nonempty
  P := P
  P_nonneg := P_nonneg
  P_sum := P_sum
  g := g
  B := ∑ x, ∑ u, ∑ y, |g x u y|
  g_bdd := fun x u _ y =>
    calc |g x u y| ≤ ∑ y, |g x u y| :=
        Finset.single_le_sum (f := fun y => |g x u y|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ y)
      _ ≤ ∑ u, ∑ y, |g x u y| :=
        Finset.single_le_sum (f := fun u => ∑ y, |g x u y|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)
      _ ≤ ∑ x, ∑ u, ∑ y, |g x u y| :=
        Finset.single_le_sum (f := fun x => ∑ u, ∑ y, |g x u y|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ x)
  α := α
  α_nonneg := α_nonneg
  α_lt_one := α_lt_one

/-! ### Bounded functions and the sup-norm

Facts about `B(X)` for the unit weight `v ≡ 1` and for finite `X`. They do not involve an MDP.
-/

section SupNorm

variable {X : Type*}

/-- For the unit weight the norm of `B(X)` is the ordinary sup-norm (ADP3 p. 386):
`‖J‖ ≤ c ↔ |J(x)| ≤ c` for all `x`. -/
theorem norm_le_iff {J : WBdd (Weight.one X)} {c : ℝ} (hc : 0 ≤ c) :
    ‖J‖ ≤ c ↔ ∀ x, |J x| ≤ c := by
  simpa using WBdd.norm_le_iff (J := J) hc

/-- `|J(x)| ≤ ‖J‖` for the sup-norm. -/
theorem abs_apply_le_norm (J : WBdd (Weight.one X)) (x : X) : |J x| ≤ ‖J‖ := by
  simpa using WBdd.abs_apply_le J x

/-- For the unit weight, `‖J‖ = sup_x |J(x)|` (ADP3 eq. (B.3) with `v ≡ 1`). -/
theorem norm_eq_iSup (J : WBdd (Weight.one X)) : ‖J‖ = ⨆ x, |J x| := by
  simp [WBdd.norm_def]

/-- A practical way to compute a sup-norm: if `|J(x)| ≤ c` for all `x`, with equality at some
`x₀`, then `‖J‖ = c`. -/
theorem norm_eq_of_forall_le_of_eq {J : WBdd (Weight.one X)} {c : ℝ} (hle : ∀ x, |J x| ≤ c)
    {x₀ : X} (heq : |J x₀| = c) : ‖J‖ = c :=
  le_antisymm ((norm_le_iff (heq ▸ abs_nonneg _)).2 hle) (heq ▸ abs_apply_le_norm J x₀)

variable [Fintype X]

/-- On a finite state space every real-valued function belongs to `B(X)`, for any weight
function. (This is why ADP3 Example 1.2.2 need not mention `B(X)`.) -/
theorem isWBdd_of_fintype (v : Weight X) (J : X → ℝ) : IsWBdd v J := by
  refine ⟨∑ y, |J y| / v y, fun x => ?_⟩
  have h : |J x| / v x ≤ ∑ y, |J y| / v y :=
    Finset.single_le_sum (f := fun y => |J y| / v y)
      (fun y _ => div_nonneg (abs_nonneg _) (v.pos y).le) (Finset.mem_univ x)
  exact (div_le_iff₀ (v.pos x)).1 h

/-- A real vector `J : X → ℝ` on a finite state space, as an element of `B(X)` with the
sup-norm. -/
def toWBdd (J : X → ℝ) : WBdd (Weight.one X) := ⟨J, isWBdd_of_fintype _ J⟩

/-- Bundling a vector and coercing back gives the vector. -/
@[simp] theorem coe_toWBdd (J : X → ℝ) : ⇑(toWBdd J) = J := rfl

/-- The bundled vector has the same values. -/
@[simp] theorem toWBdd_apply (J : X → ℝ) (x : X) : toWBdd J x = J x := rfl

/-- Coercing an element of `B(X)` to a vector and bundling it again gives the element. -/
@[simp] theorem toWBdd_coe (J : WBdd (Weight.one X)) : toWBdd ⇑J = J := WBdd.ext fun _ => rfl

/-- On a finite nonempty state space the sup-norm is a maximum: `‖J‖ = |J(x)|` for some `x`. -/
theorem exists_abs_apply_eq_norm [Nonempty X] (J : WBdd (Weight.one X)) : ∃ x, |J x| = ‖J‖ := by
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => |J x|
  exact ⟨x, (norm_eq_of_forall_le_of_eq hx rfl).symm⟩

end SupNorm

variable {X U : Type*} [Fintype X] (D : FiniteMDP X U)

/-! ### Step 2: the abstract model -/

/-- The abstract DP model of a finite-state discounted MDP (ADP3 Example 1.2.2, p. 12):
`H(x,u,J) = Σ_y p_xy(u) (g(x,u,y) + α J(y))`. -/
noncomputable def toModel : Model X U ℝ where
  ctrl := D.ctrl
  ctrl_nonempty := D.ctrl_nonempty
  H := fun x u J => ∑ y, D.P x u y * (D.g x u y + D.α * J y)

/-- The control constraint sets of the abstract model are those of the MDP. -/
@[simp] theorem toModel_ctrl : D.toModel.ctrl = D.ctrl := rfl

/-- The mapping `H` of the abstract model, unfolded (ADP3 Example 1.2.2). -/
@[simp] theorem toModel_H (x : X) (u : U) (J : X → ℝ) :
    D.toModel.H x u J = ∑ y, D.P x u y * (D.g x u y + D.α * J y) := rfl

/-- The stationary policies of the MDP: maps `μ : X → U` with `μ(x) ∈ U(x)` (ADP3 p. 5).
An abbreviation for `D.toModel.Policy`; build one with `⟨μ, proof that μ x ∈ D.ctrl x⟩`. -/
abbrev Policy : Type _ := D.toModel.Policy

/-- `(T_μ J)(x) = Σ_y p_xy(μ(x)) (g(x,μ(x),y) + α J(y))` (ADP3 Example 1.2.2). -/
theorem Tμ_apply (μ : D.Policy) (J : X → ℝ) (x : X) :
    D.toModel.Tμ μ J x = ∑ y, D.P x (μ x) y * (D.g x (μ x) y + D.α * J y) := rfl

/-- `(T J)(x) = inf_{u ∈ U(x)} Σ_y p_xy(u) (g(x,u,y) + α J(y))` (ADP3 Example 1.2.2). -/
theorem T_apply (J : X → ℝ) (x : X) :
    D.toModel.T J x = ⨅ u : D.ctrl x, ∑ y, D.P x u y * (D.g x u y + D.α * J y) := rfl

/-! ### Step 3: the assumptions

Everything rests on one fact: `Σ_y p_xy(u) a(y)` is an average of the numbers `a(y)`.
-/

/-- An average of numbers of modulus at most `c` has modulus at most `c`: if `|a(y)| ≤ c` for
all `y` then `|Σ_y p_xy(u) a(y)| ≤ c`, because the `p_xy(u)` are nonnegative and sum to 1. -/
theorem abs_sum_P_mul_le {x : X} {u : U} (hu : u ∈ D.ctrl x) {a : X → ℝ} {c : ℝ}
    (ha : ∀ y, |a y| ≤ c) : |∑ y, D.P x u y * a y| ≤ c :=
  calc |∑ y, D.P x u y * a y| ≤ ∑ y, |D.P x u y * a y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, D.P x u y * c := Finset.sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (D.P_nonneg x u hu y)]
        exact mul_le_mul_of_nonneg_left (ha y) (D.P_nonneg x u hu y)
    _ = c := by rw [← Finset.sum_mul, D.P_sum x u hu, one_mul]

/-- `|H(x,u,J)| ≤ B + α c` whenever `|J| ≤ c`. Hence `T_μ` and `T` map bounded functions to
bounded functions (first sentence of ADP3 Assumption 2.1.2; DEFINITIONS.md IM1, remark (ii)). -/
theorem abs_H_le {J : X → ℝ} {c : ℝ} (hJ : ∀ y, |J y| ≤ c) {x : X} {u : U} (hu : u ∈ D.ctrl x) :
    |D.toModel.H x u J| ≤ D.B + D.α * c :=
  D.abs_sum_P_mul_le hu fun y =>
    calc |D.g x u y + D.α * J y| ≤ |D.g x u y| + |D.α * J y| := abs_add_le _ _
      _ = |D.g x u y| + D.α * |J y| := by rw [abs_mul, abs_of_nonneg D.α_nonneg]
      _ ≤ D.B + D.α * c :=
        add_le_add (D.g_bdd x u hu y) (mul_le_mul_of_nonneg_left (hJ y) D.α_nonneg)

/-- `H(x,u,J) − H(x,u,J') = Σ_y p_xy(u) α (J(y) − J'(y))`: the cost per stage cancels. -/
theorem H_sub_H (x : X) (u : U) (J J' : X → ℝ) :
    D.toModel.H x u J - D.toModel.H x u J' = ∑ y, D.P x u y * (D.α * (J y - J' y)) := by
  rw [toModel_H, toModel_H, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The key estimate behind the contraction property (ADP3 Example 1.2.2):
`|H(x,u,J) − H(x,u,J')| ≤ α c` whenever `|J − J'| ≤ c`. -/
theorem abs_H_sub_H_le {J J' : X → ℝ} {c : ℝ} (hJ : ∀ y, |J y - J' y| ≤ c) {x : X} {u : U}
    (hu : u ∈ D.ctrl x) : |D.toModel.H x u J - D.toModel.H x u J'| ≤ D.α * c := by
  rw [H_sub_H]
  refine D.abs_sum_P_mul_le hu fun y => ?_
  rw [abs_mul, abs_of_nonneg D.α_nonneg]
  exact mul_le_mul_of_nonneg_left (hJ y) D.α_nonneg

/-- **The monotonicity Assumption 2.1.1 holds** (ADP3 p. 12: "the mappings `T_μ` and `T` are
monotone"), over all real-valued `J`: the `p_xy(u)` and `α` are nonnegative. -/
theorem monotone : D.toModel.Monotone := by
  intro J J' h x u hu
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h y) D.α_nonneg)) (D.P_nonneg x u hu y)

/-- Monotonicity in the form taken as a hypothesis by the abstract theorems
(`hM : M.MonotoneOn (WBddSet v)`). -/
theorem monotoneOn : D.toModel.MonotoneOn (WBddSet (Weight.one X)) :=
  D.monotone.monotoneOn _

/-- The standing assumption of ADP3 Chapters 1–2 (footnote ‡, p. 5) holds in full: the infimum
defining `(T J)(x)` is finite for **every** real-valued `J` (a function on a finite set is
bounded). -/
theorem bddBelow_H_all (J : X → ℝ) (x : X) :
    BddBelow (Set.range fun u : D.ctrl x => D.toModel.H x u J) := by
  refine ⟨-(D.B + D.α * ∑ y, |J y|), ?_⟩
  rintro _ ⟨u, rfl⟩
  refine neg_le_of_abs_le (D.abs_H_le (fun y => ?_) u.2)
  exact Finset.single_le_sum (f := fun y => |J y|) (fun y _ => abs_nonneg _) (Finset.mem_univ y)

/-- **The contraction Assumption 2.1.2 holds** with the unit weight `v ≡ 1` and modulus `α`
(ADP3 Example 1.2.2: "the mappings `T_μ` and `T` are contraction mappings with respect to the
standard (unweighted) sup-norm").

This is the gateway to the abstract theory: all results of `AbstractDP/Contractive/` are
available as `D.contractive.<name>`. -/
theorem contractive : D.toModel.Contractive (Weight.one X) D.α where
  α_nonneg := D.α_nonneg
  α_lt_one := D.α_lt_one
  Tμ_mem := by
    rintro μ J ⟨c, hc⟩
    refine ⟨D.B + D.α * c, fun x => ?_⟩
    rw [Weight.one_apply, mul_one]
    exact D.abs_H_le (fun y => by simpa using hc y) (μ.mem x)
  bddBelow_H := fun {J} _ x => D.bddBelow_H_all J x
  contraction := by
    intro μ J J'
    refine (WBdd.norm_sub_le_iff (mul_nonneg D.α_nonneg (norm_nonneg _))).2 fun x => ?_
    rw [Weight.one_apply, mul_one]
    exact D.abs_H_sub_H_le (fun y => by simpa using WBdd.abs_sub_apply_le J J' y) (μ.mem x)

/-- The claim of ADP3 Example 1.2.2 for `T_μ`: a sup-norm contraction of modulus `α`,
`‖T_μ J − T_μ J'‖ ≤ α ‖J − J'‖`. -/
theorem norm_Tμ_sub_le (μ : D.Policy) (J J' : WBdd (Weight.one X)) :
    ‖D.contractive.Tμ μ J - D.contractive.Tμ μ J'‖ ≤ D.α * ‖J - J'‖ :=
  D.contractive.norm_Tμ_sub_le μ J J'

/-- The claim of ADP3 Example 1.2.2 for `T`: a sup-norm contraction of modulus `α`,
`‖T J − T J'‖ ≤ α ‖J − J'‖`. This is the first use of the abstract theory (result C1,
`Model.Contractive.norm_T_sub_le`): the estimate for `T` is not proved by hand. -/
theorem norm_T_sub_le (J J' : WBdd (Weight.one X)) :
    ‖D.contractive.T J - D.contractive.T J'‖ ≤ D.α * ‖J - J'‖ :=
  D.contractive.norm_T_sub_le J J'

/-! ### Step 4: results of the abstract theory, in MDP notation

`J*` and `J_μ` are *defined* by the abstract theory, as the fixed points of `T` and `T_μ`.
Each theorem below is a one-line corollary of a theorem about `Model.Contractive`.
-/

/-- The optimal cost function `J*` of the MDP: the unique fixed point of `T`
(ADP3 Prop. 2.1.1(a)). It is the infimum of the costs of all policies, stationary or not
(`Model.Contractive.Jstar_eq_JoptE`; `FiniteMDP.Jstar_eq_iInf_Jμ`). -/
noncomputable abbrev Jstar : WBdd (Weight.one X) := D.contractive.Jstar

/-- The cost function `J_μ` of the stationary policy `μ`: the unique fixed point of `T_μ`
(ADP3 Prop. 2.1.1(a)). -/
noncomputable abbrev Jμ (μ : D.Policy) : WBdd (Weight.one X) := D.contractive.Jμ μ

/-- **Bellman's equation** for the discounted MDP (ADP3 p. 12; Prop. 2.1.1(a)):
`J*(x) = inf_{u ∈ U(x)} Σ_y p_xy(u) (g(x,u,y) + α J*(y))`. -/
theorem bellman (x : X) :
    D.Jstar x = ⨅ u : D.ctrl x, ∑ y, D.P x u y * (D.g x u y + D.α * D.Jstar y) :=
  (DFunLike.congr_fun D.contractive.T_Jstar x).symm

/-- `J*` is the only solution of Bellman's equation (ADP3 Prop. 2.1.1(a)). On a finite state
space uniqueness holds among all real vectors, because all of them are bounded. -/
theorem eq_Jstar_of_bellman {J : X → ℝ}
    (h : ∀ x, J x = ⨅ u : D.ctrl x, ∑ y, D.P x u y * (D.g x u y + D.α * J y)) :
    J = D.Jstar :=
  congrArg (⇑) (D.contractive.eq_Jstar_of_T_eq (J := toWBdd J) (WBdd.ext fun x => (h x).symm))

/-- **Policy evaluation equation** (ADP3 Prop. 2.1.1(a)):
`J_μ(x) = Σ_y p_xy(μ(x)) (g(x,μ(x),y) + α J_μ(y))`. -/
theorem Jμ_eq (μ : D.Policy) (x : X) :
    D.Jμ μ x = ∑ y, D.P x (μ x) y * (D.g x (μ x) y + D.α * D.Jμ μ y) :=
  (DFunLike.congr_fun (D.contractive.Tμ_Jμ μ) x).symm

/-- `J_μ` is the only solution of the policy evaluation equation (ADP3 Prop. 2.1.1(a)). -/
theorem eq_Jμ_of_eq {μ : D.Policy} {J : X → ℝ}
    (h : ∀ x, J x = ∑ y, D.P x (μ x) y * (D.g x (μ x) y + D.α * J y)) : J = D.Jμ μ :=
  congrArg (⇑) (D.contractive.eq_Jμ_of_Tμ_eq (J := toWBdd J) (WBdd.ext fun x => (h x).symm))

/-- `J* ≤ J_μ` for every policy `μ` (ADP3 Prop. 2.1.2). -/
theorem Jstar_le_Jμ (μ : D.Policy) : D.Jstar ≤ D.Jμ μ :=
  D.contractive.Jstar_le_Jμ D.monotoneOn μ

/-- `J*(x) = inf_μ J_μ(x)` (ADP3 Prop. 2.1.2). -/
theorem Jstar_eq_iInf_Jμ (x : X) : D.Jstar x = ⨅ μ : D.Policy, D.Jμ μ x :=
  D.contractive.Jstar_apply_eq_iInf_Jμ D.monotoneOn x

/-- A policy is optimal if and only if it attains the minimum in Bellman's equation:
`J_μ = J* ⇔ T_μ J* = T J*` (ADP3 Prop. 2.1.1(c)). -/
theorem Jμ_eq_Jstar_iff (μ : D.Policy) :
    D.Jμ μ = D.Jstar ↔ D.contractive.Tμ μ D.Jstar = D.contractive.T D.Jstar :=
  (D.contractive.Tμ_Jstar_eq_T_Jstar_iff μ).symm

/-- **Value iteration converges** (ADP3 Prop. 2.1.1(b)): `T^k J → J*` in the sup-norm, for
every starting function `J`. -/
theorem tendsto_valueIteration (J : WBdd (Weight.one X)) :
    Tendsto (fun k => D.contractive.T^[k] J) atTop (𝓝 D.Jstar) :=
  D.contractive.tendsto_iterate_T J

/-- Value iteration converges at the geometric rate `α` (ADP3 p. 66):
`‖T^k J − J*‖ ≤ α^k ‖J − J*‖`. -/
theorem norm_valueIteration_sub_Jstar_le (J : WBdd (Weight.one X)) (k : ℕ) :
    ‖D.contractive.T^[k] J - D.Jstar‖ ≤ D.α ^ k * ‖J - D.Jstar‖ :=
  D.contractive.norm_iterate_T_sub_Jstar_le J k

/-- Iterating the bundled operator `T : B(X) → B(X)` is the same as iterating `T` on raw
functions. -/
theorem coe_iterate_T (J : WBdd (Weight.one X)) (k : ℕ) :
    ⇑(D.contractive.T^[k] J) = D.toModel.T^[k] ⇑J := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

/-- Value iteration for vectors: for every `J : X → ℝ` and every state `x`,
`(T^k J)(x) → J*(x)` (ADP3 Prop. 2.1.1(b)). -/
theorem tendsto_valueIteration_apply (J : X → ℝ) (x : X) :
    Tendsto (fun k => D.toModel.T^[k] J x) atTop (𝓝 (D.Jstar x)) := by
  have h := WBdd.tendsto_apply (D.tendsto_valueIteration (toWBdd J)) x
  simpa only [coe_iterate_T, coe_toWBdd] using h

/-- Error bound for value iteration (ADP3 Prop. 2.1.1(d)):
`‖J* − J‖ ≤ ‖T J − J‖ / (1 − α)`. -/
theorem norm_Jstar_sub_le (J : WBdd (Weight.one X)) :
    ‖D.Jstar - J‖ ≤ ‖D.contractive.T J - J‖ / (1 - D.α) :=
  D.contractive.norm_Jstar_sub_le J

/-- **One-step lookahead** (ADP3 Prop. 2.2.1, eq. (2.6)): if `μ` is greedy for `J̃`, i.e.
`T_μ J̃ = T J̃`, then `‖J_μ − J*‖ ≤ (2α/(1−α)) ‖J̃ − J*‖`. The bound is attained:
`LookaheadTight.norm_Jμ_stay_sub_Jstar`. -/
theorem norm_Jμ_sub_Jstar_le_of_greedy {Jt : WBdd (Weight.one X)} {μ : D.Policy}
    (hμ : D.contractive.Tμ μ Jt = D.contractive.T Jt) :
    ‖D.Jμ μ - D.Jstar‖ ≤ 2 * D.α / (1 - D.α) * ‖Jt - D.Jstar‖ :=
  D.contractive.norm_Jμ_sub_Jstar_le_of_greedy hμ

/-- **Policy iteration improves** (ADP3 Prop. 2.4.1): `J_{μ^{k+1}} ≤ J_{μ^k}` for a sequence
of policies generated by policy iteration. -/
theorem policyIteration_antitone {μ : ℕ → D.Policy} (hPI : D.contractive.IsPolicyIteration μ) :
    Antitone fun k => D.Jμ (μ k) :=
  D.contractive.policyIteration_antitone D.monotoneOn hPI

/-- **Policy iteration converges** (ADP3 Prop. 2.4.1): `J_{μ^k} → J*` in the sup-norm. -/
theorem policyIteration_tendsto {μ : ℕ → D.Policy} (hPI : D.contractive.IsPolicyIteration μ) :
    Tendsto (fun k => D.Jμ (μ k)) atTop (𝓝 D.Jstar) :=
  D.contractive.policyIteration_tendsto D.monotoneOn hPI

/-- Policy iteration converges at the geometric rate `α` (ADP3 p. 75):
`‖J_{μ^k} − J*‖ ≤ α^k ‖J_{μ^0} − J*‖`. -/
theorem policyIteration_norm_sub_Jstar_le {μ : ℕ → D.Policy}
    (hPI : D.contractive.IsPolicyIteration μ) (k : ℕ) :
    ‖D.Jμ (μ k) - D.Jstar‖ ≤ D.α ^ k * ‖D.Jμ (μ 0) - D.Jstar‖ :=
  D.contractive.policyIteration_norm_sub_Jstar_le D.monotoneOn hPI k

/-! ### Finite control sets

ADP3 p. 56: if the minimum in Bellman's equation is attained, an optimal stationary policy
exists; p. 70: policy iteration is then well defined, and it terminates when there are finitely
many policies (Prop. 2.4.1).
-/

/-- If every `U(x)` is finite, an optimal stationary policy exists (ADP3 p. 56). -/
theorem exists_optimal_policy (hfin : ∀ x, (D.ctrl x).Finite) :
    ∃ μ : D.Policy, D.Jμ μ = D.Jstar :=
  D.contractive.exists_optimal_of_finite hfin

/-- If every `U(x)` is finite, the minimum in `(T J)(x)` is attained: every `J` has a greedy
(one-step lookahead) policy, `T_μ J = T J` (ADP3 eq. (2.4)). -/
theorem exists_greedy (hfin : ∀ x, (D.ctrl x).Finite) (J : WBdd (Weight.one X)) :
    ∃ μ : D.Policy, D.contractive.Tμ μ J = D.contractive.T J := by
  choose f hf hmin using fun x =>
    Set.exists_min_image (D.ctrl x) (fun u => D.toModel.H x u J) (hfin x) (D.ctrl_nonempty x)
  refine ⟨⟨f, hf⟩, le_antisymm (fun x => ?_) (D.contractive.T_le_Tμ _ J)⟩
  exact D.contractive.le_T fun u hu => hmin x u hu

/-- If every `U(x)` is finite, policy iteration can be started from any policy (ADP3 p. 70). -/
theorem exists_policyIteration (hfin : ∀ x, (D.ctrl x).Finite) (μ₀ : D.Policy) :
    ∃ μ : ℕ → D.Policy, μ 0 = μ₀ ∧ D.contractive.IsPolicyIteration μ :=
  D.contractive.exists_isPolicyIteration (D.exists_greedy hfin) μ₀

/-- If every `U(x)` is finite, there are finitely many policies. -/
theorem finite_policy (hfin : ∀ x, (D.ctrl x).Finite) : Finite D.Policy := by
  have : ∀ x, Finite (D.ctrl x) := fun x => (hfin x).to_subtype
  refine Finite.of_injective (β := ∀ x, D.ctrl x) (fun μ x => ⟨μ x, μ.mem x⟩) fun μ μ' h => ?_
  exact Model.Policy.ext fun x => congrArg Subtype.val (congrFun h x)

/-- **Policy iteration terminates** (ADP3 Prop. 2.4.1): if every `U(x)` is finite, a sequence
of policies generated by policy iteration reaches an optimal policy after finitely many steps. -/
theorem policyIteration_exists_optimal (hfin : ∀ x, (D.ctrl x).Finite) {μ : ℕ → D.Policy}
    (hPI : D.contractive.IsPolicyIteration μ) : ∃ k, D.Jμ (μ k) = D.Jstar := by
  have := D.finite_policy hfin
  exact D.contractive.policyIteration_exists_optimal D.monotoneOn hPI

/-! ### Matrix form

For a fixed policy `μ` the MDP is a Markov chain with transition matrix `P_μ` and expected cost
vector `g_μ`, and the mapping `T_μ` of ADP3 Example 1.2.2 reads `T_μ J = g_μ + α P_μ J`.
This is the interface for work on stationary distributions (AGENTS.md §6, bridge to T2).
-/

/-- The transition matrix `P_μ` of the Markov chain under the policy `μ`:
`(P_μ)_{xy} = p_xy(μ(x))`. -/
def Pμ (μ : D.Policy) : Matrix X X ℝ := Matrix.of fun x y => D.P x (μ x) y

/-- The entries of `P_μ`. -/
@[simp] theorem Pμ_apply (μ : D.Policy) (x y : X) : D.Pμ μ x y = D.P x (μ x) y := rfl

/-- The expected cost per stage under the policy `μ`:
`g_μ(x) = Σ_y p_xy(μ(x)) g(x,μ(x),y)`. -/
noncomputable def gμ (μ : D.Policy) : X → ℝ := fun x => ∑ y, D.P x (μ x) y * D.g x (μ x) y

/-- The components of `g_μ`. -/
theorem gμ_apply (μ : D.Policy) (x : X) : D.gμ μ x = ∑ y, D.P x (μ x) y * D.g x (μ x) y := rfl

/-- `T_μ J = g_μ + α P_μ J`: the mapping `T_μ` of ADP3 Example 1.2.2 in matrix form. -/
theorem Tμ_eq (μ : D.Policy) (J : X → ℝ) :
    D.toModel.Tμ μ J = D.gμ μ + D.α • (D.Pμ μ).mulVec J := by
  funext x
  simp only [Tμ_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, gμ_apply, Matrix.mulVec,
    dotProduct, Pμ_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The entries of `P_μ` are nonnegative. -/
theorem Pμ_nonneg (μ : D.Policy) (x y : X) : 0 ≤ D.Pμ μ x y := D.P_nonneg x (μ x) (μ.mem x) y

/-- The rows of `P_μ` sum to 1. -/
theorem Pμ_row_sum (μ : D.Policy) (x : X) : ∑ y, D.Pμ μ x y = 1 := D.P_sum x (μ x) (μ.mem x)

/-- `P_μ e = e` for the unit vector `e = (1, …, 1)`. -/
theorem Pμ_mulVec_one (μ : D.Policy) : (D.Pμ μ).mulVec 1 = 1 := by
  funext x
  simp [Matrix.mulVec, dotProduct, D.P_sum x (μ x) (μ.mem x)]

/-- `P_μ` is a row-stochastic matrix, in the sense of Mathlib. -/
theorem Pμ_mem_rowStochastic [DecidableEq X] (μ : D.Policy) :
    D.Pμ μ ∈ Matrix.rowStochastic ℝ X :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨D.Pμ_nonneg μ, D.Pμ_row_sum μ⟩

/-- Policy evaluation in matrix form: `J_μ = g_μ + α P_μ J_μ` (ADP3 Prop. 2.1.1(a)). -/
theorem Jμ_eq_matrix (μ : D.Policy) : ⇑(D.Jμ μ) = D.gμ μ + D.α • (D.Pμ μ).mulVec (D.Jμ μ) := by
  rw [← Tμ_eq]
  exact (congrArg (⇑) (D.contractive.Tμ_Jμ μ)).symm

/-- Policy evaluation as a linear system: `(I − α P_μ) J_μ = g_μ`. -/
theorem one_sub_smul_Pμ_mulVec_Jμ [DecidableEq X] (μ : D.Policy) :
    (1 - D.α • D.Pμ μ).mulVec (D.Jμ μ) = D.gμ μ := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_iff_eq_add]
  exact D.Jμ_eq_matrix μ

/-! ### A concrete MDP -/

namespace Example

/-- A two-state, two-control discounted MDP with rational data, to show how a `FiniteMDP` is
written down. States and controls are `0, 1 : Fin 2`; both controls are admissible everywhere.
`P x u` is the row `(p_x0(u), p_x1(u))`; the cost `g(x,u,y)` does not depend on `y`; the discount
factor is `9/10`. -/
noncomputable def twoState : FiniteMDP (Fin 2) (Fin 2) where
  ctrl := fun _ => Set.univ
  ctrl_nonempty := fun _ => ⟨0, Set.mem_univ _⟩
  P := ![![![1 / 2, 1 / 2], ![1, 0]], ![![0, 1], ![1 / 4, 3 / 4]]]
  P_nonneg := fun x u _ y => by fin_cases x <;> fin_cases u <;> fin_cases y <;> norm_num
  P_sum := fun x u _ => by fin_cases x <;> fin_cases u <;> norm_num [Fin.sum_univ_two]
  g := fun x u _ => ![![1, 2], ![0, 3]] x u
  B := 3
  g_bdd := fun x u _ _ => by fin_cases x <;> fin_cases u <;> norm_num
  α := 9 / 10
  α_nonneg := by norm_num
  α_lt_one := by norm_num

/-- The whole abstract theory applies to `twoState`; for instance it has an optimal stationary
policy (ADP3 p. 56). -/
example : ∃ μ : twoState.Policy, twoState.Jμ μ = twoState.Jstar :=
  twoState.exists_optimal_policy fun _ => Set.toFinite _

/-- Value iteration for `twoState`, started from the zero vector, converges to `J*` at every
state (ADP3 Prop. 2.1.1(b)). -/
example (x : Fin 2) :
    Tendsto (fun k => twoState.toModel.T^[k] 0 x) atTop (𝓝 (twoState.Jstar x)) :=
  twoState.tendsto_valueIteration_apply 0 x

end Example

end FiniteMDP

/-! ## ADP3 Example 2.2.1: the one-step lookahead bound (2.6) is attained

Two states and deterministic transitions. State `0` is the book's state 1; state `1` is the
book's absorbing state 2. The control `true` means "stay", `false` means "move to the absorbing
state". Staying at state `0` costs `2αε`; every other transition costs `0`. At the absorbing
state both controls have the same effect.
-/

namespace LookaheadTight

/-- The successor state: from state `0` under "stay" the system remains at `0`; in all other
cases it goes to (or remains at) the absorbing state `1`. -/
def next (x : Fin 2) (u : Bool) : Fin 2 := if x = 0 ∧ u = true then 0 else 1

/-- The two-state discounted problem of ADP3 Example 2.2.1 (pp. 62–63), with discount factor
`α ∈ [0,1)` and a real parameter `ε` (positive in ADP3; the results below need `0 ≤ ε`). -/
noncomputable def mdp (α ε : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) : FiniteMDP (Fin 2) Bool where
  ctrl := fun _ => Set.univ
  ctrl_nonempty := fun _ => ⟨false, Set.mem_univ _⟩
  P := fun x u y => if y = next x u then 1 else 0
  P_nonneg := fun x u _ y => by split_ifs <;> norm_num
  P_sum := fun x u _ => by simp
  g := fun x u _ => if x = 0 ∧ u = true then 2 * α * ε else 0
  B := |2 * α * ε|
  g_bdd := fun x u _ y => by
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  α := α
  α_nonneg := hα0
  α_lt_one := hα1

variable {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)

/-- For deterministic transitions the sum in `H` has one term:
`H(x,u,J) = g(x,u) + α J(next x u)`. -/
theorem H_eq (x : Fin 2) (u : Bool) (J : Fin 2 → ℝ) :
    (mdp α ε hα0 hα1).toModel.H x u J =
      (if x = 0 ∧ u = true then 2 * α * ε else 0) + α * J (next x u) := by
  simp [mdp]

/-- Staying at state `0` costs `2αε`: `H(0, stay, J) = 2αε + α J(0)`. -/
theorem H_stay (J : Fin 2 → ℝ) :
    (mdp α ε hα0 hα1).toModel.H 0 true J = 2 * α * ε + α * J 0 := by
  rw [H_eq]; simp [next]

/-- Moving to the absorbing state is free: `H(0, move, J) = α J(1)`. -/
theorem H_move (J : Fin 2 → ℝ) : (mdp α ε hα0 hα1).toModel.H 0 false J = α * J 1 := by
  rw [H_eq]; simp [next]

/-- State `1` is absorbing and cost-free: `H(1, u, J) = α J(1)`. -/
theorem H_absorbing (u : Bool) (J : Fin 2 → ℝ) :
    (mdp α ε hα0 hα1).toModel.H 1 u J = α * J 1 := by
  rw [H_eq]; simp [next]

/-- The policy `μ` of ADP3 Example 2.2.1: stay at state `0`. -/
def stay : (mdp α ε hα0 hα1).Policy := ⟨fun _ => true, fun _ => Set.mem_univ _⟩

/-- The policy `μ*` of ADP3 Example 2.2.1: move to the absorbing state. -/
def move : (mdp α ε hα0 hα1).Policy := ⟨fun _ => false, fun _ => Set.mem_univ _⟩

/-- The approximation `J̃ = (−ε, ε)` of `J*` (ADP3 Example 2.2.1). -/
noncomputable def Jt (ε : ℝ) : WBdd (Weight.one (Fin 2)) := FiniteMDP.toWBdd ![-ε, ε]

/-- `J̃(1) = −ε` in the notation of ADP3 (our state `0`). -/
@[simp] theorem Jt_zero (ε : ℝ) : Jt ε 0 = -ε := rfl

/-- `J̃(2) = ε` in the notation of ADP3 (our state `1`). -/
@[simp] theorem Jt_one (ε : ℝ) : Jt ε 1 = ε := rfl

/-- `J* = 0` (ADP3 Example 2.2.1: "the optimal cost-to-go function is `J*(1) = J*(2) = 0`"). -/
theorem Jstar_eq_zero (hε : 0 ≤ ε) : (mdp α ε hα0 hα1).Jstar = 0 := by
  symm
  refine (mdp α ε hα0 hα1).contractive.eq_Jstar_of_T_eq (WBdd.ext fun x => le_antisymm ?_ ?_)
  · -- `(T 0)(x) ≤ H(x, move, 0) = 0`
    refine ((mdp α ε hα0 hα1).contractive.T_le_H 0 (u := false) (Set.mem_univ _)).trans
      (le_of_eq ?_)
    match x with
    | 0 => rw [H_move]; simp
    | 1 => rw [H_absorbing]; simp
  · -- `0 ≤ H(x, u, 0)` for both controls, because `2αε ≥ 0`
    refine (mdp α ε hα0 hα1).contractive.le_T fun u _ => ?_
    have h2 : 0 ≤ 2 * α * ε := mul_nonneg (mul_nonneg zero_le_two hα0) hε
    rw [H_eq]
    split_ifs <;> simp [h2]

/-- The policy "move" is optimal: `J_{μ*} = J*`. -/
theorem Jμ_move (hε : 0 ≤ ε) :
    (mdp α ε hα0 hα1).Jμ (move hα0 hα1) = (mdp α ε hα0 hα1).Jstar := by
  rw [Jstar_eq_zero hα0 hα1 hε]
  symm
  refine (mdp α ε hα0 hα1).contractive.eq_Jμ_of_Tμ_eq (WBdd.ext fun x => ?_)
  change (mdp α ε hα0 hα1).toModel.H x false (0 : Fin 2 → ℝ) = 0
  match x with
  | 0 => rw [H_move]; simp
  | 1 => rw [H_absorbing]; simp

/-- `J_μ(1) = 2αε/(1−α)` in the notation of ADP3 Example 2.2.1 (our state `0`). -/
theorem Jμ_stay_zero :
    (mdp α ε hα0 hα1).Jμ (stay hα0 hα1) 0 = 2 * α * ε / (1 - α) := by
  have h : (mdp α ε hα0 hα1).toModel.H 0 true ((mdp α ε hα0 hα1).Jμ (stay hα0 hα1)) =
      (mdp α ε hα0 hα1).Jμ (stay hα0 hα1) 0 :=
    DFunLike.congr_fun ((mdp α ε hα0 hα1).contractive.Tμ_Jμ (stay hα0 hα1)) 0
  rw [H_stay] at h
  rw [eq_div_iff (sub_pos.2 hα1).ne']
  linarith

/-- `J_μ` vanishes at the absorbing state. -/
theorem Jμ_stay_one : (mdp α ε hα0 hα1).Jμ (stay hα0 hα1) 1 = 0 := by
  have h : (mdp α ε hα0 hα1).toModel.H 1 true ((mdp α ε hα0 hα1).Jμ (stay hα0 hα1)) =
      (mdp α ε hα0 hα1).Jμ (stay hα0 hα1) 1 :=
    DFunLike.congr_fun ((mdp α ε hα0 hα1).contractive.Tμ_Jμ (stay hα0 hα1)) 1
  rw [H_absorbing] at h
  have h1 : (1 - α) * (mdp α ε hα0 hα1).Jμ (stay hα0 hα1) 1 = 0 := by linarith
  exact (mul_eq_zero.1 h1).resolve_left (sub_pos.2 hα1).ne'

/-- "Stay" is a one-step lookahead policy for `J̃`: `T_μ J̃ = T J̃`, because
`2αε + α J̃(1) = αε = 0 + α J̃(2)` (ADP3 Example 2.2.1). -/
theorem Tμ_stay_Jt :
    (mdp α ε hα0 hα1).contractive.Tμ (stay hα0 hα1) (Jt ε) =
      (mdp α ε hα0 hα1).contractive.T (Jt ε) := by
  refine le_antisymm (fun x => ?_) ((mdp α ε hα0 hα1).contractive.T_le_Tμ _ _)
  refine (mdp α ε hα0 hα1).contractive.le_T fun u _ => le_of_eq ?_
  change (mdp α ε hα0 hα1).toModel.H x true (Jt ε) = (mdp α ε hα0 hα1).toModel.H x u (Jt ε)
  match x, u with
  | 0, false => rw [H_stay, H_move, Jt_zero, Jt_one]; ring
  | 0, true => rfl
  | 1, u => rw [H_absorbing, H_absorbing]

/-- `‖J̃ − J*‖ = ε` (ADP3 Example 2.2.1). -/
theorem norm_Jt_sub_Jstar (hε : 0 ≤ ε) : ‖Jt ε - (mdp α ε hα0 hα1).Jstar‖ = ε := by
  rw [Jstar_eq_zero hα0 hα1 hε, sub_zero]
  refine FiniteMDP.norm_eq_of_forall_le_of_eq (x₀ := 1) (fun x => ?_) ?_
  · match x with
    | 0 => simp [abs_of_nonneg hε]
    | 1 => simp [abs_of_nonneg hε]
  · simp [abs_of_nonneg hε]

/-- `‖J_μ − J*‖ = 2αε/(1−α)` (ADP3 Example 2.2.1). -/
theorem norm_Jμ_stay_sub_Jstar_eq (hε : 0 ≤ ε) :
    ‖(mdp α ε hα0 hα1).Jμ (stay hα0 hα1) - (mdp α ε hα0 hα1).Jstar‖ = 2 * α * ε / (1 - α) := by
  have hc : 0 ≤ 2 * α * ε / (1 - α) :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hα0) hε) (sub_pos.2 hα1).le
  rw [Jstar_eq_zero hα0 hα1 hε, sub_zero]
  refine FiniteMDP.norm_eq_of_forall_le_of_eq (x₀ := 0) (fun x => ?_) ?_
  · match x with
    | 0 => rw [Jμ_stay_zero, abs_of_nonneg hc]
    | 1 => rw [Jμ_stay_one, abs_zero]; exact hc
  · rw [Jμ_stay_zero, abs_of_nonneg hc]

/-- **ADP3 Example 2.2.1: the one-step lookahead bound (2.6) is tight.** For every discount
factor `α ∈ [0,1)` and every `ε ≥ 0`, the policy "stay" is a one-step lookahead policy for `J̃`
(`Tμ_stay_Jt`) and
`‖J_μ − J*‖ = (2α/(1−α)) ‖J̃ − J*‖`,
so `Model.Contractive.norm_Jμ_sub_Jstar_le_of_greedy` holds with equality. Both sides equal
`2αε/(1−α)` (`norm_Jμ_stay_sub_Jstar_eq`, `norm_Jt_sub_Jstar`); the statement is a genuine
tightness result when `α > 0` and `ε > 0`, and reads `0 = 0` in the degenerate cases `α = 0`
or `ε = 0`. -/
theorem norm_Jμ_stay_sub_Jstar (hε : 0 ≤ ε) :
    ‖(mdp α ε hα0 hα1).Jμ (stay hα0 hα1) - (mdp α ε hα0 hα1).Jstar‖ =
      2 * α / (1 - α) * ‖Jt ε - (mdp α ε hα0 hα1).Jstar‖ := by
  rw [norm_Jμ_stay_sub_Jstar_eq hα0 hα1 hε, norm_Jt_sub_Jstar hα0 hα1 hε]
  ring

end LookaheadTight

end AbstractDP
