/-
Track T1 — AbstractDP.  Contractive/Approx.lean
Results C10 (approximate value iteration) and C8 (approximate policy iteration).

Source: ADP3 §2.3.1 (pp. 67–69): eqs. (2.17)–(2.21), Prop. 2.3.2;
        ADP3 §2.4.1 (pp. 73–75): eqs. (2.23)–(2.28), Props. 2.4.3, 2.4.4.
Statements transcribed from DEFINITIONS.md §2 (C8, C10); not frozen by the PI (DECISIONS.md
D-019). Following DESIGN.md D8, every `limsup` statement is given in three forms: an explicit
bound for each `k`, an "eventually" form, and the `Filter.limsup` form.
-/
import AbstractDP.Contractive.Lookahead

open Filter Topology

namespace AbstractDP

namespace Model

namespace Contractive

variable {X U : Type*} {M : Model X U ℝ} {v : Weight X} {α : ℝ} (hC : M.Contractive v α)

/-! ### Two auxiliary facts about real sequences -/

/-- A real sequence that is bounded below by `0` and is eventually `≤ c + η` for every `η > 0`
has `limsup ≤ c`. (The lower bound makes the `limsup` in `ℝ` a genuine one.) -/
private theorem limsup_le_of_forall_pos_eventually_le {u : ℕ → ℝ} {c : ℝ} (h0 : ∀ n, 0 ≤ u n)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, u n ≤ c + η) : limsup u atTop ≤ c :=
  le_of_forall_pos_le_add fun η hη =>
    limsup_le_of_le (isCoboundedUnder_le_of_le atTop h0) (h η hη)

/-- If `u k ≤ a^k C + c` for all `k`, with `0 ≤ a < 1`, then eventually `u k ≤ c + η`. -/
private theorem eventually_le_add_of_le_pow_mul_add {a C c : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {u : ℕ → ℝ} (h : ∀ k, u k ≤ a ^ k * C + c) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, u k ≤ c + η := by
  have hlim : Tendsto (fun k => a ^ k * C) atTop (𝓝 0) := by
    have h' := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const C
    rwa [zero_mul] at h'
  filter_upwards [hlim.eventually_le_const hη] with k hk
  linarith [h k]

/-! ### C10 — approximate value iteration (ADP3 Prop. 2.3.2); contraction assumption only -/

section ApproxVI

variable {δ ε : ℝ} {J : ℕ → WBdd v} {μ : ℕ → M.Policy}

/-- **C10** (ADP3 eq. (2.21)): if `‖J_{k+1} − T J_k‖ ≤ δ` for all `k`, then
`‖J_k − T^k J_0‖ ≤ (1 − α^k) δ / (1 − α)`. -/
theorem approxVI_norm_sub_iterate_le (hJ : ∀ k, ‖J (k + 1) - hC.T (J k)‖ ≤ δ) (k : ℕ) :
    ‖J k - hC.T^[k] (J 0)‖ ≤ (1 - α ^ k) * δ / (1 - α) := by
  have hne : (1 - α) ≠ 0 := hC.one_sub_α_pos.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    -- `‖J_{k+1} − T^{k+1} J_0‖ ≤ ‖J_{k+1} − T J_k‖ + ‖T J_k − T (T^k J_0)‖`
    have h1 := norm_sub_le_norm_sub_add_norm_sub (J (k + 1)) (hC.T (J k))
      (hC.T (hC.T^[k] (J 0)))
    have h2 := hC.norm_T_sub_le (J k) (hC.T^[k] (J 0))
    have h3 : α * ‖J k - hC.T^[k] (J 0)‖ ≤ α * ((1 - α ^ k) * δ / (1 - α)) :=
      mul_le_mul_of_nonneg_left ih hC.α_nonneg
    have e : (1 - α ^ (k + 1)) * δ / (1 - α) = δ + α * ((1 - α ^ k) * δ / (1 - α)) := by
      field_simp
      ring
    rw [e]
    linarith [hJ k]

/-- **C10**, explicit form of ADP3 eq. (2.19):
`‖J_k − J*‖ ≤ α^k ‖J_0 − J*‖ + δ/(1−α)`. -/
theorem approxVI_norm_sub_Jstar_le (hJ : ∀ k, ‖J (k + 1) - hC.T (J k)‖ ≤ δ) (k : ℕ) :
    ‖J k - hC.Jstar‖ ≤ α ^ k * ‖J 0 - hC.Jstar‖ + δ / (1 - α) := by
  have hpos := hC.one_sub_α_pos
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hJ 0)
  have h1 := norm_sub_le_norm_sub_add_norm_sub (J k) (hC.T^[k] (J 0)) hC.Jstar
  have h2 := hC.approxVI_norm_sub_iterate_le hJ k
  have h3 := hC.norm_iterate_T_sub_Jstar_le (J 0) k
  have h4 : (1 - α ^ k) * δ / (1 - α) ≤ δ / (1 - α) := by
    refine div_le_div_of_nonneg_right ?_ hpos.le
    nlinarith [mul_nonneg (pow_nonneg hC.α_nonneg k) hδ]
  linarith

/-- **C10**, "eventually" form of ADP3 eq. (2.19). -/
theorem approxVI_eventually_le (hJ : ∀ k, ‖J (k + 1) - hC.T (J k)‖ ≤ δ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ‖J k - hC.Jstar‖ ≤ δ / (1 - α) + η :=
  eventually_le_add_of_le_pow_mul_add hC.α_nonneg hC.α_lt_one
    (fun k => hC.approxVI_norm_sub_Jstar_le hJ k) hη

/-- **C10** (ADP3 Prop. 2.3.2, eq. (2.19)): `limsup_k ‖J_k − J*‖ ≤ δ/(1−α)`. -/
theorem approxVI_limsup_le (hJ : ∀ k, ‖J (k + 1) - hC.T (J k)‖ ≤ δ) :
    limsup (fun k => ‖J k - hC.Jstar‖) atTop ≤ δ / (1 - α) :=
  limsup_le_of_forall_pos_eventually_le (fun _ => norm_nonneg _)
    fun _ hη => hC.approxVI_eventually_le hJ hη

/-- **C10**, explicit form of ADP3 eq. (2.20): if moreover `‖T_{μ^k} J_k − T J_k‖ ≤ ε`, then
`‖J_{μ^k} − J*‖ ≤ ε/(1−α) + (2α/(1−α)) (α^k ‖J_0 − J*‖ + δ/(1−α))`. -/
theorem approxVI_policy_norm_le (hJ : ∀ k, ‖J (k + 1) - hC.T (J k)‖ ≤ δ)
    (hμ : ∀ k, ‖hC.Tμ (μ k) (J k) - hC.T (J k)‖ ≤ ε) (k : ℕ) :
    ‖hC.Jμ (μ k) - hC.Jstar‖ ≤
      ε / (1 - α) + 2 * α / (1 - α) * (α ^ k * ‖J 0 - hC.Jstar‖ + δ / (1 - α)) := by
  have hpos := hC.one_sub_α_pos
  have h1 := hC.norm_Jμ_sub_Jstar_le_of_approx_greedy (hμ k)
  have h2 := hC.approxVI_norm_sub_Jstar_le hJ k
  have hc : 0 ≤ 2 * α / (1 - α) := div_nonneg (mul_nonneg zero_le_two hC.α_nonneg) hpos.le
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  linarith

/-- **C10**, "eventually" form of ADP3 eq. (2.20). -/
theorem approxVI_policy_eventually_le (hJ : ∀ k, ‖J (k + 1) - hC.T (J k)‖ ≤ δ)
    (hμ : ∀ k, ‖hC.Tμ (μ k) (J k) - hC.T (J k)‖ ≤ ε) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop,
      ‖hC.Jμ (μ k) - hC.Jstar‖ ≤ ε / (1 - α) + 2 * α * δ / (1 - α) ^ 2 + η := by
  have hne : (1 - α) ≠ 0 := hC.one_sub_α_pos.ne'
  refine eventually_le_add_of_le_pow_mul_add hC.α_nonneg hC.α_lt_one
    (C := 2 * α / (1 - α) * ‖J 0 - hC.Jstar‖) (fun k => ?_) hη
  have h := hC.approxVI_policy_norm_le hJ hμ k
  have e : ε / (1 - α) + 2 * α / (1 - α) * (α ^ k * ‖J 0 - hC.Jstar‖ + δ / (1 - α)) =
      α ^ k * (2 * α / (1 - α) * ‖J 0 - hC.Jstar‖) +
        (ε / (1 - α) + 2 * α * δ / (1 - α) ^ 2) := by
    field_simp
    ring
  rw [← e]
  exact h

/-- **C10** (ADP3 Prop. 2.3.2, eq. (2.20)):
`limsup_k ‖J_{μ^k} − J*‖ ≤ ε/(1−α) + 2αδ/(1−α)²`. -/
theorem approxVI_policy_limsup_le (hJ : ∀ k, ‖J (k + 1) - hC.T (J k)‖ ≤ δ)
    (hμ : ∀ k, ‖hC.Tμ (μ k) (J k) - hC.T (J k)‖ ≤ ε) :
    limsup (fun k => ‖hC.Jμ (μ k) - hC.Jstar‖) atTop ≤
      ε / (1 - α) + 2 * α * δ / (1 - α) ^ 2 :=
  limsup_le_of_forall_pos_eventually_le (fun _ => norm_nonneg _)
    fun _ hη => hC.approxVI_policy_eventually_le hJ hμ hη

end ApproxVI

/-! ### C8 — approximate policy iteration (ADP3 Props. 2.4.3, 2.4.4); monotonicity and contraction -/

section ApproxPI

variable {δ ε : ℝ}

/-- **C8** (ADP3 Prop. 2.4.4, eq. (2.25)): if `‖J − J_μ‖ ≤ δ` and `‖T_μ̄ J − T J‖ ≤ ε`, then
`‖J_μ̄ − J*‖ ≤ α ‖J_μ − J*‖ + (ε + 2αδ)/(1−α)`. -/
theorem approxPI_step (hM : M.MonotoneOn (WBddSet v)) {J : WBdd v} {μ μ' : M.Policy}
    (h1 : ‖J - hC.Jμ μ‖ ≤ δ) (h2 : ‖hC.Tμ μ' J - hC.T J‖ ≤ ε) :
    ‖hC.Jμ μ' - hC.Jstar‖ ≤ α * ‖hC.Jμ μ - hC.Jstar‖ + (ε + 2 * α * δ) / (1 - α) := by
  have hpos := hC.one_sub_α_pos
  have hne : (1 - α) ≠ 0 := hpos.ne'
  have hα := hC.α_nonneg
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h1
  have hε : 0 ≤ ε := (norm_nonneg _).trans h2
  have hc : 0 ≤ ε + 2 * α * δ := add_nonneg hε (mul_nonneg (mul_nonneg zero_le_two hα) hδ)
  -- (i) `T_{μ'} J_μ ≤ T_{μ'} J + αδ v ≤ T J + (ε + αδ) v ≤ T J_μ + (ε + 2αδ) v`
  have hi : ∀ x, hC.Tμ μ' (hC.Jμ μ) x ≤ hC.T (hC.Jμ μ) x + (ε + 2 * α * δ) * v x := by
    intro x
    have hv := (v.pos x).le
    have a1 := WBdd.apply_le_add (hC.Tμ μ' (hC.Jμ μ)) (hC.Tμ μ' J) x
    have a2 : ‖hC.Tμ μ' (hC.Jμ μ) - hC.Tμ μ' J‖ * v x ≤ α * δ * v x := by
      refine mul_le_mul_of_nonneg_right ((hC.norm_Tμ_sub_le μ' (hC.Jμ μ) J).trans ?_) hv
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left h1 hα
    have b1 := WBdd.apply_le_add (hC.Tμ μ' J) (hC.T J) x
    have b2 := mul_le_mul_of_nonneg_right h2 hv
    have c1 := WBdd.apply_le_add (hC.T J) (hC.T (hC.Jμ μ)) x
    have c2 : ‖hC.T J - hC.T (hC.Jμ μ)‖ * v x ≤ α * δ * v x :=
      mul_le_mul_of_nonneg_right
        ((hC.norm_T_sub_le J (hC.Jμ μ)).trans (mul_le_mul_of_nonneg_left h1 hα)) hv
    linarith
  -- (ii) `T J_μ ≤ J_μ`, hence `T_{μ'} J_μ ≤ J_μ + c v` and `J_{μ'} ≤ J_μ + (c/(1−α)) v`
  have hTle : hC.T (hC.Jμ μ) ≤ hC.Jμ μ := (hC.T_le_Tμ μ (hC.Jμ μ)).trans (hC.Tμ_Jμ μ).le
  have hii : hC.Tμ μ' (hC.Jμ μ) ≤ hC.Jμ μ + (ε + 2 * α * δ) • WBdd.weight v := by
    refine WBdd.le_def.2 fun x => ?_
    have h3 := hi x
    have h4 := WBdd.le_def.1 hTle x
    simp only [WBdd.add_apply, WBdd.smul_apply, WBdd.weight_apply]
    linarith
  have hJle := hC.Jμ_le_add_of_Tμ_le hM μ' hc hii
  -- (iii) `J_{μ'} = T_{μ'} J_{μ'} ≤ T_{μ'} J_μ + (α c/(1−α)) v`
  have hiii := hC.Tμ_le_Tμ_add hM μ' (div_nonneg hc hpos.le) hJle
  rw [hC.Tμ_Jμ μ'] at hiii
  -- (iv), (v) combine, using `J* ≤ J_{μ'}`
  refine (WBdd.norm_sub_le_iff
    (add_nonneg (mul_nonneg hα (norm_nonneg _)) (div_nonneg hc hpos.le))).2 fun x => ?_
  have e1 : hC.Jstar x ≤ hC.Jμ μ' x := hC.Jstar_le_Jμ hM μ' x
  rw [abs_of_nonneg (sub_nonneg.2 e1)]
  have e2 := WBdd.le_def.1 hiii x
  simp only [WBdd.add_apply, WBdd.smul_apply, WBdd.weight_apply] at e2
  have e3 := hi x
  have d1 := WBdd.apply_le_add (hC.T (hC.Jμ μ)) (hC.T hC.Jstar) x
  have d2 := mul_le_mul_of_nonneg_right (hC.norm_T_sub_le (hC.Jμ μ) hC.Jstar) (v.pos x).le
  rw [hC.T_Jstar] at d1 d2
  have e4 : (ε + 2 * α * δ) + α * ((ε + 2 * α * δ) / (1 - α)) = (ε + 2 * α * δ) / (1 - α) := by
    field_simp
    ring
  have e5 : ((ε + 2 * α * δ) + α * ((ε + 2 * α * δ) / (1 - α))) * v x =
      (ε + 2 * α * δ) / (1 - α) * v x := by rw [e4]
  linarith

variable {J : ℕ → WBdd v} {μ : ℕ → M.Policy}

/-- **C8**, explicit form of ADP3 eq. (2.24): for a sequence generated by approximate policy
iteration (2.23), `‖J_{μ^k} − J*‖ ≤ α^k ‖J_{μ^0} − J*‖ + (ε + 2αδ)/(1−α)²` for every `k`. -/
theorem approxPI_norm_le (hM : M.MonotoneOn (WBddSet v))
    (h1 : ∀ k, ‖J k - hC.Jμ (μ k)‖ ≤ δ)
    (h2 : ∀ k, ‖hC.Tμ (μ (k + 1)) (J k) - hC.T (J k)‖ ≤ ε) (k : ℕ) :
    ‖hC.Jμ (μ k) - hC.Jstar‖ ≤
      α ^ k * ‖hC.Jμ (μ 0) - hC.Jstar‖ + (ε + 2 * α * δ) / (1 - α) ^ 2 := by
  have hpos := hC.one_sub_α_pos
  have hne : (1 - α) ≠ 0 := hpos.ne'
  have hα := hC.α_nonneg
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h1 0)
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h2 0)
  have hc : 0 ≤ ε + 2 * α * δ := add_nonneg hε (mul_nonneg (mul_nonneg zero_le_two hα) hδ)
  induction k with
  | zero =>
    have h0 : 0 ≤ (ε + 2 * α * δ) / (1 - α) ^ 2 := div_nonneg hc (pow_pos hpos 2).le
    rw [pow_zero, one_mul]
    linarith
  | succ k ih =>
    -- `a_{k+1} ≤ α a_k + c/(1−α)` (eq. (2.25)) and the induction hypothesis
    have hs := hC.approxPI_step hM (h1 k) (h2 k)
    have h3 := mul_le_mul_of_nonneg_left ih hα
    have e : α * (α ^ k * ‖hC.Jμ (μ 0) - hC.Jstar‖ + (ε + 2 * α * δ) / (1 - α) ^ 2) +
        (ε + 2 * α * δ) / (1 - α) =
        α ^ (k + 1) * ‖hC.Jμ (μ 0) - hC.Jstar‖ + (ε + 2 * α * δ) / (1 - α) ^ 2 := by
      field_simp
      ring
    linarith

/-- **C8**, "eventually" form of ADP3 eq. (2.24). -/
theorem approxPI_eventually_le (hM : M.MonotoneOn (WBddSet v))
    (h1 : ∀ k, ‖J k - hC.Jμ (μ k)‖ ≤ δ)
    (h2 : ∀ k, ‖hC.Tμ (μ (k + 1)) (J k) - hC.T (J k)‖ ≤ ε) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ‖hC.Jμ (μ k) - hC.Jstar‖ ≤ (ε + 2 * α * δ) / (1 - α) ^ 2 + η :=
  eventually_le_add_of_le_pow_mul_add hC.α_nonneg hC.α_lt_one
    (fun k => hC.approxPI_norm_le hM h1 h2 k) hη

/-- **C8** (ADP3 Prop. 2.4.3, eq. (2.24)): the error bound for approximate policy iteration,
`limsup_k ‖J_{μ^k} − J*‖ ≤ (ε + 2αδ)/(1−α)²`. -/
theorem approxPI_limsup_le (hM : M.MonotoneOn (WBddSet v))
    (h1 : ∀ k, ‖J k - hC.Jμ (μ k)‖ ≤ δ)
    (h2 : ∀ k, ‖hC.Tμ (μ (k + 1)) (J k) - hC.T (J k)‖ ≤ ε) :
    limsup (fun k => ‖hC.Jμ (μ k) - hC.Jstar‖) atTop ≤ (ε + 2 * α * δ) / (1 - α) ^ 2 :=
  limsup_le_of_forall_pos_eventually_le (fun _ => norm_nonneg _)
    fun _ hη => hC.approxPI_eventually_le hM h1 h2 hη

end ApproxPI

end Contractive

end Model

end AbstractDP
