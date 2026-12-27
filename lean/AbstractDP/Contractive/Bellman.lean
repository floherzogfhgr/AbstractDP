/-
Track T1 — AbstractDP.  Contractive/Bellman.lean
Results C2–C5: fixed points, value iteration, optimality conditions, error bounds.

Source: ADP3 §2.1 (pp. 54–61): Props. 2.1.1–2.1.4; rates on p. 66; claims on p. 58.
Statements transcribed from DEFINITIONS.md §2 (C2–C5). They have not been frozen by the PI
(DECISIONS.md D-019); any change to a statement must be logged in DECISIONS.md.
-/
import AbstractDP.Contractive.Assumption
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter Topology

namespace AbstractDP

namespace Model

variable {X U : Type*}

namespace Contractive

variable {M : Model X U ℝ} {v : Weight X} {α : ℝ} (hC : M.Contractive v α)

/-! ### Auxiliary lemmas (not in ADP3 as separate statements) -/

/-- The iterates of the bundled `T_μ : B(X) → B(X)` are the iterates of the raw `T_μ`. -/
theorem coe_iterate_Tμ (μ : M.Policy) (N : ℕ) (J : WBdd v) :
    ⇑((hC.Tμ μ)^[N] J) = (M.Tμ μ)^[N] ⇑J := by
  induction N generalizing J with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

/-- Auxiliary form of ADP3 Prop. 2.1.1(e), needed before C5:
`‖J − J_μ‖ ≤ ‖J − T_μ J‖ / (1 − α)`. -/
private theorem norm_sub_Jμ_le_aux (μ : M.Policy) (J : WBdd v) :
    ‖J - hC.Jμ μ‖ ≤ ‖J - hC.Tμ μ J‖ / (1 - α) := by
  have h : dist J (hC.Jμ μ) ≤ dist J (hC.Tμ μ J) / (1 - α) :=
    (hC.contractingWith_Tμ μ).dist_fixedPoint_le J
  rwa [dist_eq_norm, dist_eq_norm] at h

/-- Two real sequences whose difference tends to `0` have the same `limsup` in `[-∞, ∞]`
(one inequality; the other follows by symmetry). -/
private theorem limsup_coe_le_of_tendsto_sub {a b : ℕ → ℝ}
    (h : Tendsto (fun n => a n - b n) atTop (𝓝 0)) :
    limsup (fun n => ((a n : ℝ) : EReal)) atTop ≤ limsup (fun n => ((b n : ℝ) : EReal)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  obtain ⟨r, hLr, hry⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  obtain ⟨r', hLr', hr'r⟩ := EReal.lt_iff_exists_real_btwn.1 hLr
  have hr : r' < r := EReal.coe_lt_coe_iff.1 hr'r
  have hb : ∀ᶠ n in atTop, ((b n : ℝ) : EReal) < r' := eventually_lt_of_limsup_lt hLr'
  have hd : ∀ᶠ n in atTop, a n - b n < r - r' := h.eventually_lt_const (sub_pos.2 hr)
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hry.le
  filter_upwards [hb, hd] with n hbn hdn
  have hbn' : b n < r' := EReal.coe_lt_coe_iff.1 hbn
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-! ### C2 — `J_μ` (ADP3 Prop. 2.1.1(a),(b); p. 58; p. 66) -/

/-- **C2** (ADP3 Prop. 2.1.1(b)): `lim_k ‖J_μ − T_μ^k J‖ = 0` for every `J ∈ B(X)`.
Contraction assumption only. -/
theorem tendsto_iterate_Tμ (μ : M.Policy) (J : WBdd v) :
    Tendsto (fun k => (hC.Tμ μ)^[k] J) atTop (𝓝 (hC.Jμ μ)) :=
  (hC.contractingWith_Tμ μ).tendsto_iterate_fixedPoint J

/-- **C2** (ADP3 p. 66): `‖T_μ^k J − J_μ‖ ≤ α^k ‖J − J_μ‖`. Contraction assumption only. -/
theorem norm_iterate_Tμ_sub_Jμ_le (μ : M.Policy) (J : WBdd v) (k : ℕ) :
    ‖(hC.Tμ μ)^[k] J - hC.Jμ μ‖ ≤ α ^ k * ‖J - hC.Jμ μ‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖hC.Tμ μ ((hC.Tμ μ)^[k] J) - hC.Jμ μ‖
        = ‖hC.Tμ μ ((hC.Tμ μ)^[k] J) - hC.Tμ μ (hC.Jμ μ)‖ := by rw [hC.Tμ_Jμ]
      _ ≤ α * ‖(hC.Tμ μ)^[k] J - hC.Jμ μ‖ := hC.norm_Tμ_sub_le μ _ _
      _ ≤ α * (α ^ k * ‖J - hC.Jμ μ‖) := mul_le_mul_of_nonneg_left ih hC.α_nonneg
      _ = α ^ (k + 1) * ‖J - hC.Jμ μ‖ := by ring

/-- **C2** (ADP3 p. 58): `J_μ(x) = lim_k (T_μ^k J̄)(x)` for every `J̄ ∈ B(X)`: the fixed point
`J_μ` is the cost function of the stationary policy `{μ, μ, …}`, and the `limsup` in the
definition of `J_π` is a limit. Contraction assumption only. -/
theorem tendsto_Tπ_stationary (μ : M.Policy) (Jbar : WBdd v) (x : X) :
    Tendsto (fun N => M.Tπ (M.stationary μ) N Jbar x) atTop (𝓝 (hC.Jμ μ x)) := by
  refine (WBdd.tendsto_apply (hC.tendsto_iterate_Tμ μ Jbar) x).congr fun N => ?_
  rw [M.Tπ_stationary, hC.coe_iterate_Tμ]

/-- **C2** (ADP3 p. 58): `J_π = J_μ` for `π = {μ, μ, …}`. Contraction assumption only. -/
theorem JπE_stationary (μ : M.Policy) (Jbar : WBdd v) (x : X) :
    M.JπE Jbar (M.stationary μ) x = ((hC.Jμ μ x : ℝ) : EReal) :=
  ((continuous_coe_real_ereal.tendsto _).comp (hC.tendsto_Tπ_stationary μ Jbar x)).limsup_eq

/-! ### C3 — `J*` (ADP3 Prop. 2.1.1(a),(b); Prop. 2.1.2; p. 58; p. 66) -/

/-- **C3** (ADP3 Prop. 2.1.1(b)): `lim_k ‖J* − T^k J‖ = 0` for every `J ∈ B(X)`.
Contraction assumption only. -/
theorem tendsto_iterate_T (J : WBdd v) :
    Tendsto (fun k => hC.T^[k] J) atTop (𝓝 hC.Jstar) :=
  hC.contractingWith_T.tendsto_iterate_fixedPoint J

/-- **C3** (ADP3 p. 66): `‖T^k J − J*‖ ≤ α^k ‖J − J*‖`. Contraction assumption only. -/
theorem norm_iterate_T_sub_Jstar_le (J : WBdd v) (k : ℕ) :
    ‖hC.T^[k] J - hC.Jstar‖ ≤ α ^ k * ‖J - hC.Jstar‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc ‖hC.T (hC.T^[k] J) - hC.Jstar‖
        = ‖hC.T (hC.T^[k] J) - hC.T hC.Jstar‖ := by rw [hC.T_Jstar]
      _ ≤ α * ‖hC.T^[k] J - hC.Jstar‖ := hC.norm_T_sub_le _ _
      _ ≤ α * (α ^ k * ‖J - hC.Jstar‖) := mul_le_mul_of_nonneg_left ih hC.α_nonneg
      _ = α ^ (k + 1) * ‖J - hC.Jstar‖ := by ring

/-! #### Auxiliary: monotonicity of `T_μ`, `T` on `B(X)`; sub- and super-solutions -/

/-- Under monotonicity on `B(X)`, `T_μ` is monotone on `B(X)` (ADP3 p. 7). -/
theorem Tμ_mono (hM : M.MonotoneOn (WBddSet v)) (μ : M.Policy) {J J' : WBdd v} (h : J ≤ J') :
    hC.Tμ μ J ≤ hC.Tμ μ J' :=
  fun x => hM J.coe_mem_WBddSet J'.coe_mem_WBddSet h x (μ x) (μ.mem x)

/-- Under monotonicity on `B(X)`, `T` is monotone on `B(X)` (ADP3 p. 7). -/
theorem T_mono (hM : M.MonotoneOn (WBddSet v)) {J J' : WBdd v} (h : J ≤ J') :
    hC.T J ≤ hC.T J' :=
  fun x => hC.le_T fun u hu =>
    (hC.T_le_H J hu).trans (hM J.coe_mem_WBddSet J'.coe_mem_WBddSet h x u hu)

/-- Under monotonicity on `B(X)`, the iterates `T_μ^k` are monotone on `B(X)`. -/
theorem iterate_Tμ_mono (hM : M.MonotoneOn (WBddSet v)) (μ : M.Policy) (k : ℕ) {J J' : WBdd v}
    (h : J ≤ J') : (hC.Tμ μ)^[k] J ≤ (hC.Tμ μ)^[k] J' :=
  Monotone.iterate (fun _ _ h' => hC.Tμ_mono hM μ h') k h

/-- Under monotonicity on `B(X)`, the iterates `T^k` are monotone on `B(X)`. -/
theorem iterate_T_mono (hM : M.MonotoneOn (WBddSet v)) (k : ℕ) {J J' : WBdd v}
    (h : J ≤ J') : hC.T^[k] J ≤ hC.T^[k] J' :=
  Monotone.iterate (fun _ _ h' => hC.T_mono hM h') k h

/-- If `T_μ J ≤ J` then `J_μ ≤ J` (monotone iteration; ADP3 proof of Prop. 2.1.4). -/
theorem Jμ_le_of_Tμ_le (hM : M.MonotoneOn (WBddSet v)) (μ : M.Policy) {J : WBdd v}
    (h : hC.Tμ μ J ≤ J) : hC.Jμ μ ≤ J := by
  have hk : ∀ k, (hC.Tμ μ)^[k] J ≤ J := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (hC.iterate_Tμ_mono hM μ k h).trans ih
  exact WBdd.le_of_tendsto_of_le (hC.tendsto_iterate_Tμ μ J) tendsto_const_nhds hk

/-- If `J ≤ T_μ J` then `J ≤ J_μ` (monotone iteration; ADP3 proof of Prop. 2.1.4). -/
theorem le_Jμ_of_le_Tμ (hM : M.MonotoneOn (WBddSet v)) (μ : M.Policy) {J : WBdd v}
    (h : J ≤ hC.Tμ μ J) : J ≤ hC.Jμ μ := by
  have hk : ∀ k, J ≤ (hC.Tμ μ)^[k] J := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih.trans (hC.iterate_Tμ_mono hM μ k h)
  exact WBdd.le_of_tendsto_of_le tendsto_const_nhds (hC.tendsto_iterate_Tμ μ J) hk

/-- If `T J ≤ J` then `J* ≤ J` (monotone iteration; ADP3 proof of Prop. 2.1.4). -/
theorem Jstar_le_of_T_le (hM : M.MonotoneOn (WBddSet v)) {J : WBdd v}
    (h : hC.T J ≤ J) : hC.Jstar ≤ J := by
  have hk : ∀ k, hC.T^[k] J ≤ J := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (hC.iterate_T_mono hM k h).trans ih
  exact WBdd.le_of_tendsto_of_le (hC.tendsto_iterate_T J) tendsto_const_nhds hk

/-- If `J ≤ T J` then `J ≤ J*` (monotone iteration; ADP3 proof of Prop. 2.1.4). -/
theorem le_Jstar_of_le_T (hM : M.MonotoneOn (WBddSet v)) {J : WBdd v}
    (h : J ≤ hC.T J) : J ≤ hC.Jstar := by
  have hk : ∀ k, J ≤ hC.T^[k] J := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih.trans (hC.iterate_T_mono hM k h)
  exact WBdd.le_of_tendsto_of_le tendsto_const_nhds (hC.tendsto_iterate_T J) hk

include hC in
/-- `|(T_{μ₀} ⋯ T_{μ_{N-1}} J)(x) − (T_{μ₀} ⋯ T_{μ_{N-1}} J')(x)| ≤ α^N ‖J − J'‖ v(x)`
for `J, J' ∈ B(X)` (ADP3 p. 58). Contraction assumption only. -/
theorem abs_Tπ_sub_Tπ_le (π : M.NSPolicy) (N : ℕ) (J J' : WBdd v) (x : X) :
    |M.Tπ π N J x - M.Tπ π N J' x| ≤ α ^ N * ‖J - J'‖ * v x := by
  induction N generalizing J J' with
  | zero => simpa using WBdd.abs_sub_apply_le J J' x
  | succ N ih =>
    have h1 := ih (hC.Tμ (π N) J) (hC.Tμ (π N) J')
    have h2 := hC.norm_Tμ_sub_le (π N) J J'
    have h3 : α ^ N * ‖hC.Tμ (π N) J - hC.Tμ (π N) J'‖ * v x ≤ α ^ N * (α * ‖J - J'‖) * v x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (pow_nonneg hC.α_nonneg N)) (v.pos x).le
    calc |M.Tπ π (N + 1) J x - M.Tπ π (N + 1) J' x|
        = |M.Tπ π N (hC.Tμ (π N) J) x - M.Tπ π N (hC.Tμ (π N) J') x| := rfl
      _ ≤ α ^ N * ‖hC.Tμ (π N) J - hC.Tμ (π N) J'‖ * v x := h1
      _ ≤ α ^ N * (α * ‖J - J'‖) * v x := h3
      _ = α ^ (N + 1) * ‖J - J'‖ * v x := by ring

/-- `(T^N J)(x) ≤ (T_{μ₀} ⋯ T_{μ_{N-1}} J)(x)` for `J ∈ B(X)`, under monotonicity
(ADP3 p. 58). -/
theorem iterate_T_apply_le_Tπ (hM : M.MonotoneOn (WBddSet v)) (π : M.NSPolicy) (N : ℕ)
    (J : WBdd v) (x : X) : hC.T^[N] J x ≤ M.Tπ π N J x := by
  induction N generalizing J with
  | zero => exact le_rfl
  | succ N ih =>
    have h1 : hC.T^[N] (hC.T J) ≤ hC.T^[N] (hC.Tμ (π N) J) :=
      hC.iterate_T_mono hM N (hC.T_le_Tμ (π N) J)
    rw [Function.iterate_succ_apply]
    exact (h1 x).trans (ih (hC.Tμ (π N) J))

/-- **C3** (ADP3 Prop. 2.1.2, proof): `J* ≤ J_μ` for every policy `μ`.
Needs monotonicity (ADP3 Example 2.1.1 shows it can fail otherwise). -/
theorem Jstar_le_Jμ (hM : M.MonotoneOn (WBddSet v)) (μ : M.Policy) :
    hC.Jstar ≤ hC.Jμ μ := by
  refine hC.le_Jμ_of_le_Tμ hM μ ?_
  have h := hC.T_le_Tμ μ hC.Jstar
  rwa [hC.T_Jstar] at h

/-- **C3** (remark after ADP3 Prop. 2.1.1, p. 56): for every `ε > 0` there is a policy `μ_ε`
with `‖J_{μ_ε} − J*‖ ≤ ε` in the weighted sup-norm. Contraction assumption only.

This is the correct form of the second assertion of ADP3 Prop. 2.1.2. The form printed there,
`J_{μ_ε}(x) ≤ J*(x) + ε` for all `x` (eq. (2.1)), is false for unbounded weights:
`Counterexample.Prop212.not_exists_uniformly_eps_optimal` (ASSUMPTIONS_LOG A-001). -/
theorem exists_norm_Jμ_sub_Jstar_le {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : M.Policy, ‖hC.Jμ μ - hC.Jstar‖ ≤ ε := by
  have h1α := hC.one_sub_α_pos
  have hpos : 0 < (1 - α) * ε := mul_pos h1α hε
  have hex : ∀ x, ∃ u ∈ M.ctrl x, M.H x u hC.Jstar < hC.T hC.Jstar x + (1 - α) * ε * v x :=
    fun x => hC.exists_H_lt hC.Jstar x (mul_pos hpos (v.pos x))
  choose f hf hf' using hex
  refine ⟨⟨f, hf⟩, ?_⟩
  have hTμ : ‖hC.Jstar - hC.Tμ ⟨f, hf⟩ hC.Jstar‖ ≤ (1 - α) * ε := by
    refine (WBdd.norm_sub_le_iff hpos.le).2 fun x => ?_
    have h1 : hC.Jstar x ≤ M.H x (f x) hC.Jstar := by
      have h := hC.T_le_H hC.Jstar (hf x)
      rwa [hC.T_Jstar] at h
    have h2 := hf' x
    rw [hC.T_Jstar] at h2
    have h3 := mul_pos hpos (v.pos x)
    show |hC.Jstar x - M.H x (f x) hC.Jstar| ≤ (1 - α) * ε * v x
    rw [abs_le]
    constructor <;> linarith
  have h := hC.norm_sub_Jμ_le_aux ⟨f, hf⟩ hC.Jstar
  rw [norm_sub_rev]
  calc ‖hC.Jstar - hC.Jμ ⟨f, hf⟩‖ ≤ ‖hC.Jstar - hC.Tμ ⟨f, hf⟩ hC.Jstar‖ / (1 - α) := h
    _ ≤ (1 - α) * ε / (1 - α) := div_le_div_of_nonneg_right hTμ h1α.le
    _ = ε := mul_div_cancel_left₀ ε h1α.ne'

/-- **C3** (ADP3 Prop. 2.1.2, eq. (2.1) in its weighted form):
`J* ≤ J_{μ_ε} ≤ J* + ε v`. -/
theorem exists_Jμ_le_Jstar_add (hM : M.MonotoneOn (WBddSet v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : M.Policy, hC.Jstar ≤ hC.Jμ μ ∧ hC.Jμ μ ≤ hC.Jstar + ε • WBdd.weight v := by
  obtain ⟨μ, hμ⟩ := hC.exists_norm_Jμ_sub_Jstar_le hε
  refine ⟨μ, hC.Jstar_le_Jμ hM μ, fun x => ?_⟩
  have h1 := WBdd.apply_le_add (hC.Jμ μ) hC.Jstar x
  have h2 := mul_le_mul_of_nonneg_right hμ (v.pos x).le
  show hC.Jμ μ x ≤ hC.Jstar x + ε * v x
  linarith

/-- **C3** (ADP3 Prop. 2.1.2): `J*(x) = inf_{μ ∈ 𝓜} J_μ(x)` for every `x`, stated as a greatest
lower bound (no junk value). -/
theorem isGLB_Jμ (hM : M.MonotoneOn (WBddSet v)) (x : X) :
    IsGLB (Set.range fun μ : M.Policy => hC.Jμ μ x) (hC.Jstar x) := by
  constructor
  · rintro _ ⟨μ, rfl⟩
    exact hC.Jstar_le_Jμ hM μ x
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨μ, -, hμ⟩ := hC.exists_Jμ_le_Jstar_add hM (div_pos hε (v.pos x))
    have h1 : b ≤ hC.Jμ μ x := hb ⟨μ, rfl⟩
    have h2 : hC.Jμ μ x ≤ hC.Jstar x + ε / v x * v x := hμ x
    rw [div_mul_cancel₀ _ (v.ne_zero x)] at h2
    linarith

/-- **C3** (ADP3 Prop. 2.1.2): `J*(x) = inf_{μ ∈ 𝓜} J_μ(x)`, with the real infimum. -/
theorem Jstar_apply_eq_iInf_Jμ (hM : M.MonotoneOn (WBddSet v)) (x : X) :
    hC.Jstar x = ⨅ μ : M.Policy, hC.Jμ μ x :=
  (hC.isGLB_Jμ hM x).iInf_eq.symm

include hC in
/-- **C3** (ADP3 p. 58): under the contraction assumption the choice of `J̄ ∈ B(X)` in the
definition of `J_π` does not matter. -/
theorem JπE_eq_of_isWBdd (Jbar Jbar' : WBdd v) (π : M.NSPolicy) :
    M.JπE Jbar π = M.JπE Jbar' π := by
  have key : ∀ (J J' : WBdd v) (x : X),
      Tendsto (fun N => M.Tπ π N J x - M.Tπ π N J' x) atTop (𝓝 0) := by
    intro J J' x
    have h0 : Tendsto (fun N : ℕ => α ^ N * ‖J - J'‖ * v x) atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hC.α_nonneg hC.α_lt_one).mul_const
        ‖J - J'‖).mul_const (v x)
      simpa using h
    refine squeeze_zero_norm (fun N => ?_) h0
    rw [Real.norm_eq_abs]
    exact hC.abs_Tπ_sub_Tπ_le π N J J' x
  funext x
  exact le_antisymm (limsup_coe_le_of_tendsto_sub (key Jbar Jbar' x))
    (limsup_coe_le_of_tendsto_sub (key Jbar' Jbar x))

/-- **C3** (ADP3 p. 58): `J_π ≥ J*` for every nonstationary policy `π`. -/
theorem Jstar_le_JπE (hM : M.MonotoneOn (WBddSet v)) (Jbar : WBdd v) (π : M.NSPolicy) (x : X) :
    ((hC.Jstar x : ℝ) : EReal) ≤ M.JπE Jbar π x := by
  have h := WBdd.tendsto_apply (hC.tendsto_iterate_T Jbar) x
  have hE : limsup (fun N => ((hC.T^[N] Jbar x : ℝ) : EReal)) atTop
      = ((hC.Jstar x : ℝ) : EReal) :=
    ((continuous_coe_real_ereal.tendsto _).comp h).limsup_eq
  rw [← hE]
  exact limsup_le_limsup (Eventually.of_forall fun N =>
    EReal.coe_le_coe_iff.2 (hC.iterate_T_apply_le_Tπ hM π N Jbar x))

/-- **C3** (ADP3 p. 58): `J*(x) = inf_{π ∈ Π} J_π(x)` for every `x`: the fixed point of `T` is
the optimal cost function over all (nonstationary) policies, for any `J̄ ∈ B(X)`. -/
theorem Jstar_eq_JoptE (hM : M.MonotoneOn (WBddSet v)) (Jbar : WBdd v) (x : X) :
    ((hC.Jstar x : ℝ) : EReal) = M.JoptE Jbar x := by
  refine le_antisymm (le_iInf fun π => hC.Jstar_le_JπE hM Jbar π x) ?_
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  obtain ⟨r, hr, hry⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have hr' : hC.Jstar x < r := EReal.coe_lt_coe_iff.1 hr
  obtain ⟨μ, hμ⟩ := hC.exists_norm_Jμ_sub_Jstar_le (div_pos (sub_pos.2 hr') (v.pos x))
  have h1 := WBdd.apply_le_add (hC.Jμ μ) hC.Jstar x
  have h2 : ‖hC.Jμ μ - hC.Jstar‖ * v x ≤ (r - hC.Jstar x) / v x * v x :=
    mul_le_mul_of_nonneg_right hμ (v.pos x).le
  rw [div_mul_cancel₀ _ (v.ne_zero x)] at h2
  have h3 : hC.Jμ μ x ≤ r := by linarith
  calc M.JoptE Jbar x ≤ M.JπE Jbar (M.stationary μ) x := iInf_le _ _
    _ = ((hC.Jμ μ x : ℝ) : EReal) := hC.JπE_stationary μ Jbar x
    _ ≤ (r : EReal) := EReal.coe_le_coe_iff.2 h3
    _ ≤ y := hry.le

/-! ### C4 — optimality condition (ADP3 Prop. 2.1.1(c) and the remark on p. 56) -/

/-- **C4** (ADP3 Prop. 2.1.1(c)): `T_μ J* = T J*` if and only if `J_μ = J*`.
Contraction assumption only. -/
theorem Tμ_Jstar_eq_T_Jstar_iff (μ : M.Policy) :
    hC.Tμ μ hC.Jstar = hC.T hC.Jstar ↔ hC.Jμ μ = hC.Jstar := by
  constructor
  · intro h
    rw [hC.T_Jstar] at h
    exact (hC.eq_Jμ_of_Tμ_eq h).symm
  · intro h
    rw [hC.T_Jstar, ← h, hC.Tμ_Jμ]

/-- **C4** (ADP3 p. 56): there is a policy `μ` with `J_μ = J*` if and only if the minimum of
`H(x, u, J*)` over `U(x)` is attained for every `x`. Contraction assumption only. -/
theorem exists_optimal_iff_attained :
    (∃ μ : M.Policy, hC.Jμ μ = hC.Jstar) ↔
      ∀ x, ∃ u ∈ M.ctrl x, M.H x u hC.Jstar = hC.T hC.Jstar x := by
  constructor
  · rintro ⟨μ, hμ⟩ x
    exact ⟨μ x, μ.mem x, DFunLike.congr_fun ((hC.Tμ_Jstar_eq_T_Jstar_iff μ).2 hμ) x⟩
  · intro h
    choose f hf hf' using h
    exact ⟨⟨f, hf⟩, (hC.Tμ_Jstar_eq_T_Jstar_iff _).1 (WBdd.ext fun x => hf' x)⟩

/-- **C4** (ADP3 p. 56): if every `U(x)` is finite, an optimal stationary policy exists. -/
theorem exists_optimal_of_finite (hfin : ∀ x, (M.ctrl x).Finite) :
    ∃ μ : M.Policy, hC.Jμ μ = hC.Jstar := by
  refine hC.exists_optimal_iff_attained.2 fun x => ?_
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image (M.ctrl x) (fun u => M.H x u hC.Jstar)
    (hfin x) (M.ctrl_nonempty x)
  exact ⟨u, hu, le_antisymm (hC.le_T hmin) (hC.T_le_H hC.Jstar hu)⟩

/-! ### C5 — error bounds (ADP3 Props. 2.1.1(d),(e), 2.1.3, 2.1.4) -/

/-- **C5** (ADP3 Prop. 2.1.1(d), first bound): `‖J* − J‖ ≤ ‖T J − J‖ / (1 − α)`. -/
theorem norm_Jstar_sub_le (J : WBdd v) :
    ‖hC.Jstar - J‖ ≤ ‖hC.T J - J‖ / (1 - α) := by
  have h : dist J hC.Jstar ≤ dist J (hC.T J) / (1 - α) :=
    hC.contractingWith_T.dist_fixedPoint_le J
  rwa [dist_comm J hC.Jstar, dist_comm J (hC.T J), dist_eq_norm, dist_eq_norm] at h

/-- **C5** (ADP3 Prop. 2.1.1(d), second bound): `‖J* − T J‖ ≤ α ‖T J − J‖ / (1 − α)`. -/
theorem norm_Jstar_sub_T_le (J : WBdd v) :
    ‖hC.Jstar - hC.T J‖ ≤ α / (1 - α) * ‖hC.T J - J‖ := by
  have h1 := hC.norm_T_sub_le hC.Jstar J
  rw [hC.T_Jstar] at h1
  calc ‖hC.Jstar - hC.T J‖ ≤ α * ‖hC.Jstar - J‖ := h1
    _ ≤ α * (‖hC.T J - J‖ / (1 - α)) :=
      mul_le_mul_of_nonneg_left (hC.norm_Jstar_sub_le J) hC.α_nonneg
    _ = α / (1 - α) * ‖hC.T J - J‖ := by ring

/-- **C5** (ADP3 Prop. 2.1.1(e), first bound): `‖J_μ − J‖ ≤ ‖T_μ J − J‖ / (1 − α)`. -/
theorem norm_Jμ_sub_le (μ : M.Policy) (J : WBdd v) :
    ‖hC.Jμ μ - J‖ ≤ ‖hC.Tμ μ J - J‖ / (1 - α) := by
  have h := hC.norm_sub_Jμ_le_aux μ J
  rwa [norm_sub_rev J (hC.Jμ μ), norm_sub_rev J (hC.Tμ μ J)] at h

/-- **C5** (ADP3 Prop. 2.1.1(e), second bound): `‖J_μ − T_μ J‖ ≤ α ‖T_μ J − J‖ / (1 − α)`. -/
theorem norm_Jμ_sub_Tμ_le (μ : M.Policy) (J : WBdd v) :
    ‖hC.Jμ μ - hC.Tμ μ J‖ ≤ α / (1 - α) * ‖hC.Tμ μ J - J‖ := by
  have h1 := hC.norm_Tμ_sub_le μ (hC.Jμ μ) J
  rw [hC.Tμ_Jμ] at h1
  calc ‖hC.Jμ μ - hC.Tμ μ J‖ ≤ α * ‖hC.Jμ μ - J‖ := h1
    _ ≤ α * (‖hC.Tμ μ J - J‖ / (1 - α)) :=
      mul_le_mul_of_nonneg_left (hC.norm_Jμ_sub_le μ J) hC.α_nonneg
    _ = α / (1 - α) * ‖hC.Tμ μ J - J‖ := by ring

include hC in
/-- Pointwise form of ADP3 eq. (2.2) for `H`:
`J ≤ J' + c v ⇒ H(x,u,J) ≤ H(x,u,J') + α c v(x)` for `c ≥ 0`, `u ∈ U(x)`. -/
theorem H_le_H_add_of_le (hM : M.MonotoneOn (WBddSet v)) {J J' : WBdd v} {c : ℝ}
    (hc : 0 ≤ c) (h : J ≤ J' + c • WBdd.weight v) {x : X} {u : U} (hu : u ∈ M.ctrl x) :
    M.H x u J ≤ M.H x u J' + α * c * v x := by
  have h1 : M.H x u J ≤ M.H x u (J' + c • WBdd.weight v : WBdd v) :=
    hM J.coe_mem_WBddSet (J' + c • WBdd.weight v).coe_mem_WBddSet h x u hu
  have h2 := hC.H_le_H_add (J' + c • WBdd.weight v) J' hu
  have h3 : ‖J' + c • WBdd.weight v - J'‖ ≤ c := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc WBdd.norm_weight_le
  have h4 : α * ‖J' + c • WBdd.weight v - J'‖ * v x ≤ α * c * v x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hC.α_nonneg) (v.pos x).le
  linarith

/-- **C5** (ADP3 Prop. 2.1.3, "only if", eq. (2.2)):
`J ≤ J' + c v ⇒ T_μ J ≤ T_μ J' + α c v` for `c ≥ 0`. -/
theorem Tμ_le_Tμ_add (hM : M.MonotoneOn (WBddSet v)) (μ : M.Policy) {J J' : WBdd v} {c : ℝ}
    (hc : 0 ≤ c) (h : J ≤ J' + c • WBdd.weight v) :
    hC.Tμ μ J ≤ hC.Tμ μ J' + (α * c) • WBdd.weight v :=
  fun x => hC.H_le_H_add_of_le hM hc h (μ.mem x)

/-- **C5** (ADP3 p. 60, proof of Prop. 2.1.4): the same for `T`. -/
theorem T_le_T_add (hM : M.MonotoneOn (WBddSet v)) {J J' : WBdd v} {c : ℝ}
    (hc : 0 ≤ c) (h : J ≤ J' + c • WBdd.weight v) :
    hC.T J ≤ hC.T J' + (α * c) • WBdd.weight v := by
  intro x
  have h1 : hC.T J x - α * c * v x ≤ hC.T J' x := hC.le_T fun u hu => by
    have h2 := hC.H_le_H_add_of_le hM hc h hu
    have h3 := hC.T_le_H J hu
    linarith
  show hC.T J x ≤ hC.T J' x + α * c * v x
  linarith

/-- **C5** (ADP3 Prop. 2.1.3, "if", in the repaired form of ASSUMPTIONS_LOG A-005):
if every `T_μ` maps `B(X)` into `B(X)`, `T J` is real-valued for `J ∈ B(X)`, and the one-sided
condition (2.2) holds, then the contraction assumption holds and `H` is monotone on `B(X)`.
(That `T` maps `B(X)` into `B(X)` then follows: `Model.isWBdd_T_of_isWBdd_Tμ`.) -/
theorem of_one_sided {M : Model X U ℝ} {v : Weight X} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hTμ : ∀ (μ : M.Policy) {J : X → ℝ}, IsWBdd v J → IsWBdd v (M.Tμ μ J))
    (hbdd : ∀ {J : X → ℝ}, IsWBdd v J →
      ∀ x, BddBelow (Set.range fun u : M.ctrl x => M.H x u J))
    (h22 : ∀ (μ : M.Policy) (J J' : X → ℝ) (c : ℝ), IsWBdd v J → IsWBdd v J' → 0 ≤ c →
      (∀ x, J x ≤ J' x + c * v x) → ∀ x, M.Tμ μ J x ≤ M.Tμ μ J' x + α * c * v x) :
    M.Contractive v α ∧ M.MonotoneOn (WBddSet v) := by
  refine ⟨⟨hα0, hα1, hTμ, hbdd, ?_⟩, ?_⟩
  · intro μ J J'
    refine (WBdd.norm_sub_le_iff (mul_nonneg hα0 (norm_nonneg _))).2 fun x => ?_
    have h1 := h22 μ J J' ‖J - J'‖ J.isWBdd J'.isWBdd (norm_nonneg _) (WBdd.apply_le_add J J') x
    have h2 := h22 μ J' J ‖J' - J‖ J'.isWBdd J.isWBdd (norm_nonneg _) (WBdd.apply_le_add J' J) x
    rw [norm_sub_rev J' J] at h2
    show |M.Tμ μ J x - M.Tμ μ J' x| ≤ α * ‖J - J'‖ * v x
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · intro J J' hJ hJ' hle x u hu
    obtain ⟨μ, rfl⟩ := M.exists_policy_apply_eq hu
    have h := h22 μ J J' 0 hJ hJ' le_rfl (fun y => by simpa using hle y) x
    simpa using h

/-! #### Auxiliary: the algebra behind ADP3 Prop. 2.1.4(a),(b) -/

/-- If `F` satisfies the one-sided condition (2.2) and `F J ≤ J + c v`, then
`J + (c/(1−α)) v` is a super-solution of `F`. -/
private theorem super_of_le_add {F : WBdd v → WBdd v} (hα : α < 1)
    (hF : ∀ {J J' : WBdd v} {c : ℝ}, 0 ≤ c → J ≤ J' + c • WBdd.weight v →
      F J ≤ F J' + (α * c) • WBdd.weight v)
    {J : WBdd v} {c : ℝ} (hc : 0 ≤ c) (h : F J ≤ J + c • WBdd.weight v) :
    F (J + (c / (1 - α)) • WBdd.weight v) ≤ J + (c / (1 - α)) • WBdd.weight v := by
  have h1α : 0 < 1 - α := sub_pos.2 hα
  have key : c + α * (c / (1 - α)) = c / (1 - α) := by field_simp; ring
  have h1 := hF (div_nonneg hc h1α.le) (le_refl (J + (c / (1 - α)) • WBdd.weight v))
  intro x
  have h2 : F (J + (c / (1 - α)) • WBdd.weight v) x ≤ F J x + α * (c / (1 - α)) * v x := h1 x
  have h3 : F J x ≤ J x + c * v x := h x
  have h4 : c * v x + α * (c / (1 - α)) * v x = c / (1 - α) * v x := by
    rw [← add_mul, key]
  show F (J + (c / (1 - α)) • WBdd.weight v) x ≤ J x + c / (1 - α) * v x
  linarith

/-- If `F` satisfies the one-sided condition (2.2) and `J ≤ F J + c v`, then
`J − (c/(1−α)) v` is a sub-solution of `F`. -/
private theorem sub_of_le_add {F : WBdd v → WBdd v} (hα : α < 1)
    (hF : ∀ {J J' : WBdd v} {c : ℝ}, 0 ≤ c → J ≤ J' + c • WBdd.weight v →
      F J ≤ F J' + (α * c) • WBdd.weight v)
    {J : WBdd v} {c : ℝ} (hc : 0 ≤ c) (h : J ≤ F J + c • WBdd.weight v) :
    J - (c / (1 - α)) • WBdd.weight v ≤ F (J - (c / (1 - α)) • WBdd.weight v) := by
  have h1α : 0 < 1 - α := sub_pos.2 hα
  have key : c + α * (c / (1 - α)) = c / (1 - α) := by field_simp; ring
  have h0 : J ≤ J - (c / (1 - α)) • WBdd.weight v + (c / (1 - α)) • WBdd.weight v := by
    rw [sub_add_cancel]
  have h1 := hF (div_nonneg hc h1α.le) h0
  intro x
  have h2 : F J x ≤ F (J - (c / (1 - α)) • WBdd.weight v) x + α * (c / (1 - α)) * v x := h1 x
  have h3 : J x ≤ F J x + c * v x := h x
  have h4 : c * v x + α * (c / (1 - α)) * v x = c / (1 - α) * v x := by
    rw [← add_mul, key]
  show J x - c / (1 - α) * v x ≤ F (J - (c / (1 - α)) • WBdd.weight v) x
  linarith

/-- **C5** (ADP3 Prop. 2.1.4(a), first relation): `T J ≤ J + c v ⇒ J* ≤ J + (c/(1−α)) v`. -/
theorem Jstar_le_add_of_T_le (hM : M.MonotoneOn (WBddSet v)) {J : WBdd v} {c : ℝ} (hc : 0 ≤ c)
    (h : hC.T J ≤ J + c • WBdd.weight v) :
    hC.Jstar ≤ J + (c / (1 - α)) • WBdd.weight v :=
  hC.Jstar_le_of_T_le hM
    (super_of_le_add hC.α_lt_one (fun hc' h' => hC.T_le_T_add hM hc' h') hc h)

/-- **C5** (ADP3 Prop. 2.1.4(a), second relation): `J ≤ T J + c v ⇒ J ≤ J* + (c/(1−α)) v`. -/
theorem le_Jstar_add_of_le_T (hM : M.MonotoneOn (WBddSet v)) {J : WBdd v} {c : ℝ} (hc : 0 ≤ c)
    (h : J ≤ hC.T J + c • WBdd.weight v) :
    J ≤ hC.Jstar + (c / (1 - α)) • WBdd.weight v :=
  sub_le_iff_le_add.1 (hC.le_Jstar_of_le_T hM
    (sub_of_le_add hC.α_lt_one (fun hc' h' => hC.T_le_T_add hM hc' h') hc h))

/-- **C5** (ADP3 Prop. 2.1.4(b), first relation): `T_μ J ≤ J + c v ⇒ J_μ ≤ J + (c/(1−α)) v`. -/
theorem Jμ_le_add_of_Tμ_le (hM : M.MonotoneOn (WBddSet v)) (μ : M.Policy) {J : WBdd v} {c : ℝ}
    (hc : 0 ≤ c) (h : hC.Tμ μ J ≤ J + c • WBdd.weight v) :
    hC.Jμ μ ≤ J + (c / (1 - α)) • WBdd.weight v :=
  hC.Jμ_le_of_Tμ_le hM μ
    (super_of_le_add hC.α_lt_one (fun hc' h' => hC.Tμ_le_Tμ_add hM μ hc' h') hc h)

/-- **C5** (ADP3 Prop. 2.1.4(b), second relation): `J ≤ T_μ J + c v ⇒ J ≤ J_μ + (c/(1−α)) v`. -/
theorem le_Jμ_add_of_le_Tμ (hM : M.MonotoneOn (WBddSet v)) (μ : M.Policy) {J : WBdd v} {c : ℝ}
    (hc : 0 ≤ c) (h : J ≤ hC.Tμ μ J + c • WBdd.weight v) :
    J ≤ hC.Jμ μ + (c / (1 - α)) • WBdd.weight v :=
  sub_le_iff_le_add.1 (hC.le_Jμ_of_le_Tμ hM μ
    (sub_of_le_add hC.α_lt_one (fun hc' h' => hC.Tμ_le_Tμ_add hM μ hc' h') hc h))

/-- **C5** (ADP3 Prop. 2.1.4(c), first relation):
`T J ≤ J + c v ⇒ J* ≤ T^k J + (α^k c/(1−α)) v`. -/
theorem Jstar_le_iterate_T_add (hM : M.MonotoneOn (WBddSet v)) {J : WBdd v} {c : ℝ} (hc : 0 ≤ c)
    (h : hC.T J ≤ J + c • WBdd.weight v) (k : ℕ) :
    hC.Jstar ≤ hC.T^[k] J + (α ^ k * c / (1 - α)) • WBdd.weight v := by
  have hk : hC.T (hC.T^[k] J) ≤ hC.T^[k] J + (α ^ k * c) • WBdd.weight v := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hC.T_le_T_add hM (mul_nonneg (pow_nonneg hC.α_nonneg k) hc) ih
      rwa [← mul_assoc, ← pow_succ'] at h1
  exact hC.Jstar_le_add_of_T_le hM (mul_nonneg (pow_nonneg hC.α_nonneg k) hc) hk

/-- **C5** (ADP3 Prop. 2.1.4(c), second relation):
`J ≤ T J + c v ⇒ T^k J ≤ J* + (α^k c/(1−α)) v`. -/
theorem iterate_T_le_Jstar_add (hM : M.MonotoneOn (WBddSet v)) {J : WBdd v} {c : ℝ} (hc : 0 ≤ c)
    (h : J ≤ hC.T J + c • WBdd.weight v) (k : ℕ) :
    hC.T^[k] J ≤ hC.Jstar + (α ^ k * c / (1 - α)) • WBdd.weight v := by
  have hk : hC.T^[k] J ≤ hC.T (hC.T^[k] J) + (α ^ k * c) • WBdd.weight v := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := hC.T_le_T_add hM (mul_nonneg (pow_nonneg hC.α_nonneg k) hc) ih
      rwa [← mul_assoc, ← pow_succ'] at h1
  exact hC.le_Jstar_add_of_le_T hM (mul_nonneg (pow_nonneg hC.α_nonneg k) hc) hk

end Contractive

end Model

end AbstractDP
