/-
Track T1 — AbstractDP.  Counterexamples/Prop212.lean
A counterexample to the second assertion of ADP3 Proposition 2.1.2, eq. (2.1), as written.

ADP3 Prop. 2.1.2 (p. 57) asserts, under the monotonicity and contraction Assumptions 2.1.1 and
2.1.2: "for every ε > 0, there exists μ_ε ∈ 𝓜 such that
        J*(x) ≤ J_{μ_ε}(x) ≤ J*(x) + ε,   ∀ x ∈ X."                                  (2.1)
The proof given yields `‖J_{μ_ε} − J*‖ ≤ ε` in the *weighted* sup-norm, i.e.
`J_{μ_ε}(x) ≤ J*(x) + ε v(x)`. When the weight function `v` is unbounded this is weaker
than (2.1), and (2.1) can fail.

The model below has `X = ℕ`, `U(x) = (0,1]`, weight `v(x) = 2^x`, and
        H(0, u, J) = u,        H(x+1, u, J) = (3/2) J(x).
It satisfies Assumptions 2.1.1 and 2.1.2 with modulus `α = 3/4 ∈ (0,1)` (`monotone`,
`contractive`), and the standing assumption of ADP3 that `T J` is real-valued for *every*
real-valued `J` (`bddBelow_H_all`). `J* = 0` (`Jstar_eq_zero`); for every policy
`J_μ(x) = (3/2)^x μ(0)` with `μ(0) > 0` (`Jμ_apply`), which is unbounded in `x`. Hence no policy
satisfies (2.1), for any `ε > 0` (`not_exists_uniformly_eps_optimal`). The first assertion of
Prop. 2.1.2, `J*(x) = inf_μ J_μ(x)`, does hold in the model (`exists_Jμ_lt`).
See ASSUMPTIONS_LOG.md, entry A-001. The lemmas `bddBelow_H_all`, `Jstar_eq_zero` and
`exists_Jμ_lt` are due to the P0 Reviewer (`REVIEWS/P0_review.md`, Finding 6).
-/
import AbstractDP.Contractive.Assumption
import Mathlib.Analysis.SpecificLimits.Basic

namespace AbstractDP

namespace Counterexample.Prop212

open Model

/-- The weight function `v(x) = 2^x` on `X = ℕ`. -/
def v : Weight ℕ := ⟨fun x => 2 ^ x, fun x => by positivity⟩

@[simp] theorem v_apply (x : ℕ) : v x = 2 ^ x := rfl

/-- `H(0,u,J) = u` and `H(x+1,u,J) = (3/2) J(x)`. -/
noncomputable def H : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, u, _ => u
  | x + 1, _, J => 3 / 2 * J x

/-- The model: states `ℕ`, controls `ℝ` with constraint set `U(x) = (0,1]` for every `x`. -/
noncomputable def M : Model ℕ ℝ ℝ where
  ctrl := fun _ => Set.Ioc 0 1
  ctrl_nonempty := fun _ => ⟨1, by norm_num⟩
  H := H

@[simp] theorem H_zero (u : ℝ) (J : ℕ → ℝ) : M.H 0 u J = u := rfl

@[simp] theorem H_succ (x : ℕ) (u : ℝ) (J : ℕ → ℝ) : M.H (x + 1) u J = 3 / 2 * J x := rfl

/-- The monotonicity Assumption 2.1.1 holds. -/
theorem monotone : M.Monotone := by
  intro J J' h x u _
  cases x with
  | zero => exact le_rfl
  | succ x => exact mul_le_mul_of_nonneg_left (h x) (by norm_num)

theorem abs_H_le {J : ℕ → ℝ} {c : ℝ} (hc : ∀ x, |J x| ≤ c * v x) (x : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) : |M.H x u J| ≤ (1 + 3 / 4 * |c|) * v x := by
  cases x with
  | zero =>
    have h1 : |u| ≤ 1 := by rw [abs_of_pos hu.1]; exact hu.2
    have h2 : (0 : ℝ) ≤ |c| := abs_nonneg c
    simp only [H_zero, v_apply, pow_zero, mul_one]
    linarith
  | succ x =>
    have h1 : |J x| ≤ |c| * 2 ^ x :=
      (hc x).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (v.pos x).le)
    have h2 : (0 : ℝ) < 2 ^ x := by positivity
    simp only [H_succ, v_apply, pow_succ, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith

/-- The contraction Assumption 2.1.2 holds with weight `v(x) = 2^x` and modulus `α = 3/4`. -/
theorem contractive : M.Contractive v (3 / 4) where
  α_nonneg := by norm_num
  α_lt_one := by norm_num
  Tμ_mem := by
    rintro μ J ⟨c, hc⟩
    exact ⟨1 + 3 / 4 * |c|, fun x => abs_H_le hc x (μ.mem x)⟩
  bddBelow_H := by
    rintro J ⟨c, hc⟩ x
    refine ⟨-((1 + 3 / 4 * |c|) * v x), ?_⟩
    rintro _ ⟨u, rfl⟩
    exact neg_le_of_abs_le (abs_H_le hc x u.2)
  contraction := by
    intro μ J J'
    refine (WBdd.norm_sub_le_iff (by positivity)).2 fun x => ?_
    cases x with
    | zero =>
      simp
    | succ x =>
      have h1 := WBdd.abs_sub_apply_le J J' x
      have h2 : (0 : ℝ) < 2 ^ x := by positivity
      simp only [WBdd.coe_mk, Tμ_apply, H_succ, v_apply, pow_succ] at h1 ⊢
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      nlinarith

/-- `J_μ(x) = (3/2)^x μ(0)` for every policy `μ`. -/
theorem Jμ_apply (μ : M.Policy) (x : ℕ) : contractive.Jμ μ x = (3 / 2) ^ x * μ 0 := by
  have hfix : ∀ y, contractive.Tμ μ (contractive.Jμ μ) y = contractive.Jμ μ y := fun y => by
    rw [contractive.Tμ_Jμ μ]
  induction x with
  | zero => have := hfix 0; simp only [Contractive.Tμ_apply, H_zero] at this; simp [← this]
  | succ x ih =>
    have := hfix (x + 1)
    simp only [Contractive.Tμ_apply, H_succ] at this
    rw [← this, ih, pow_succ]; ring

/-- `J*(x) ≤ 0` for every state `x` (in fact `J* = 0`). -/
theorem Jstar_nonpos (x : ℕ) : contractive.Jstar x ≤ 0 := by
  have hfix : ∀ y, contractive.T contractive.Jstar y = contractive.Jstar y := fun y => by
    rw [contractive.T_Jstar]
  induction x with
  | zero =>
    by_contra hneg
    have hpos := not_le.1 hneg
    set a := contractive.Jstar 0 with ha
    have hmem : min 1 (a / 2) ∈ M.ctrl 0 := by
      change min 1 (a / 2) ∈ Set.Ioc (0 : ℝ) 1
      exact ⟨lt_min one_pos (by linarith), min_le_left _ _⟩
    have h := contractive.T_le_H contractive.Jstar hmem
    rw [hfix 0, H_zero] at h
    have : min 1 (a / 2) ≤ a / 2 := min_le_right _ _
    linarith
  | succ x ih =>
    have hmem : (1 : ℝ) ∈ M.ctrl (x + 1) := by
      change (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1; norm_num
    have h := contractive.T_le_H contractive.Jstar hmem
    rw [hfix (x + 1), H_succ] at h
    linarith

/-- The standing assumption of ADP3 Chapters 1–2 (footnote ‡, p. 5) holds in full: the infimum
defining `(T J)(x)` is finite for **every** real-valued `J`, not only for `J ∈ B(X)`. -/
theorem bddBelow_H_all (J : ℕ → ℝ) (x : ℕ) :
    BddBelow (Set.range fun u : M.ctrl x => M.H x u J) := by
  cases x with
  | zero =>
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    have : (u : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := u.2
    simpa using this.1.le
  | succ x =>
    refine ⟨3 / 2 * J x, ?_⟩
    rintro _ ⟨u, rfl⟩
    simp

/-- `J* = 0`. -/
theorem Jstar_eq_zero (x : ℕ) : contractive.Jstar x = 0 := by
  have hfix : ∀ y, contractive.T contractive.Jstar y = contractive.Jstar y := fun y => by
    rw [contractive.T_Jstar]
  induction x with
  | zero =>
    refine le_antisymm (Jstar_nonpos 0) ?_
    rw [← hfix 0]
    refine contractive.le_T fun u hu => ?_
    have : u ∈ Set.Ioc (0 : ℝ) 1 := hu
    simpa using this.1.le
  | succ x ih =>
    refine le_antisymm (Jstar_nonpos _) ?_
    rw [← hfix (x + 1)]
    refine contractive.le_T fun u hu => ?_
    simp [ih]

/-- The first assertion of ADP3 Prop. 2.1.2 holds in the model: `inf_μ J_μ(x) = J*(x)` for
every state `x` (so the model is not degenerate; only the *uniform* claim (2.1) fails). -/
theorem exists_Jμ_lt (x : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ μ : M.Policy, contractive.Jμ μ x < contractive.Jstar x + η := by
  rw [Jstar_eq_zero]
  have hp : (0 : ℝ) < (3 / 2 : ℝ) ^ x := by positivity
  let u : ℝ := min 1 (η / (2 * (3 / 2 : ℝ) ^ x))
  have hu : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hmem : ∀ y : ℕ, (fun _ : ℕ => u) y ∈ M.ctrl y := fun _ => hu
  refine ⟨⟨fun _ => u, hmem⟩, ?_⟩
  rw [Jμ_apply ⟨fun _ => u, hmem⟩ x]
  have h1 : u ≤ η / (2 * (3 / 2 : ℝ) ^ x) := min_le_right _ _
  have h2 : (3 / 2 : ℝ) ^ x * u ≤ (3 / 2 : ℝ) ^ x * (η / (2 * (3 / 2 : ℝ) ^ x)) :=
    mul_le_mul_of_nonneg_left h1 hp.le
  have h3 : (3 / 2 : ℝ) ^ x * (η / (2 * (3 / 2 : ℝ) ^ x)) = η / 2 := by field_simp
  show (3 / 2 : ℝ) ^ x * u < 0 + η
  linarith

/-- **Counterexample to ADP3 eq. (2.1) as written.** In the model `M`, which satisfies the
monotonicity and contraction Assumptions 2.1.1–2.1.2 (`monotone`, `contractive`), there is no
`ε > 0` and policy `μ` with `J_μ(x) ≤ J*(x) + ε` for all states `x`. -/
theorem not_exists_uniformly_eps_optimal {ε : ℝ} (_hε : 0 < ε) :
    ¬ ∃ μ : M.Policy, ∀ x, contractive.Jμ μ x ≤ contractive.Jstar x + ε := by
  rintro ⟨μ, hμ⟩
  have hpos : 0 < μ 0 := (μ.mem 0).1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ε / μ 0) (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 := hμ n
  rw [Jμ_apply] at h1
  have h2 := Jstar_nonpos n
  have h3 : ε < (3 / 2) ^ n * μ 0 := by rwa [div_lt_iff₀ hpos] at hn
  linarith

end Counterexample.Prop212

end AbstractDP
