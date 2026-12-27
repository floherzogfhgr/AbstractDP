/-
Track T1 — AbstractDP.  LQ/Stability.lean
Schur stability of real square matrices (`M ^ k → 0`), entrywise criteria, the direction
"Lyapunov inequality ⇒ Schur stable" of LQ0, the resulting sufficient condition
`F(K) ⪯ K`, `K ⪰ 0` for the one-step lookahead policy of an LQ problem to be stabilizing, and
minimality of a positive semidefinite solution of the Riccati equation and the fact that there
is at most one (existence is not addressed).

## Main definitions
* `SchurStable M` — `M ^ k → 0` as `k → ∞` (DP87 §2.1, p. 59: "stable matrix"). The definition
  is norm-free: the topology on matrices is the entrywise (product) topology.

## Main results
* `schurStable_iff_tendsto_entry` — Schur stability is entrywise convergence of the powers;
  `not_schurStable_of_not_tendsto_entry`, `not_schurStable_of_frequently_le_abs_entry`,
  `not_schurStable_of_one_le_abs_entry` — entrywise criteria for instability.
* `schurStable_zero`, `schurStable_of_isNilpotent`.
* `pow_apply_one_one_of_upperTriangular`, `not_schurStable_of_upperTriangular` — upper
  triangular `2 × 2` matrices (used by the counterexample in `LQ/Region.lean`).
* `schurStable_of_lyapunov` — if `P ⪰ 0` and `P − MᵀPM ≻ 0` then `M` is Schur stable
  (LQ0, direction ⇐; classical discrete-time Lyapunov/Stein inequality).
* `Data.schurStable_closedLoop_of_policyOp_le` — `K ⪰ 0`, `T_L K ⪯ K` ⇒ `A + BL` Schur stable;
  `Data.schurStable_closedLoop_gain_of_riccati_le` — `K ⪰ 0`, `F(K) ⪯ K` ⇒ `A + BL⁺(K)` Schur
  stable (matrix LQ form of LAZ (3.10) = NM22 (18), `T J̃ ≤ J̃`);
  `Data.IsRiccatiSolution.schurStable_closedLoop_gain` — the closed loop of a positive
  semidefinite Riccati solution is Schur stable (DP87 §2.1 Proposition (b), under `Q ≻ 0`).
* `le_zero_of_le_conj_of_schurStable` — comparison principle: `M` Schur stable and
  `D ⪯ MᵀDM` imply `D ⪯ 0`.
* `Data.IsRiccatiSolution.le_of_policyOp_le`, `Data.IsRiccatiSolution.le_of_riccati_le` —
  a positive semidefinite Riccati solution `K*` lies below every `K ⪰ 0` with `T_L K ⪯ K` for
  some `L`, in particular below every `K ⪰ 0` with `F(K) ⪯ K`;
  `Data.IsRiccatiSolution.eq_of_posSemidef` — the positive semidefinite solution of the
  Riccati equation is unique (DP87 §2.1 Proposition (a), uniqueness part, under `Q ≻ 0`).

The converse direction of LQ0 (Schur stable ⇒ existence of a Lyapunov certificate), the
spectral-radius characterization and the existence of a Riccati solution are not in this file.
-/
import AbstractDP.LQ.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open Matrix Filter Topology
open scoped MatrixOrder

namespace AbstractDP.LQ

variable {n m : ℕ}

/-- A real square matrix `M` is **Schur stable** if `M ^ k → 0` as `k → ∞`, i.e. every
trajectory of `x_{k+1} = M x_k` converges to `0` (DP87 §2.1, p. 59; AGENTS.md §3.5).
Norm-free: the topology on matrices is the entrywise one. Equivalent to "spectral radius
`< 1`" (NDP96 App. A.3), which is not used here. -/
def SchurStable (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0)

/-! ### Entrywise characterization -/

/-- If `M` is Schur stable then every entry of `M ^ k` tends to `0`. -/
theorem SchurStable.tendsto_entry {M : Matrix (Fin n) (Fin n) ℝ} (h : SchurStable M)
    (i j : Fin n) : Tendsto (fun k : ℕ => (M ^ k) i j) atTop (𝓝 0) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h i) j

/-- If every entry of `M ^ k` tends to `0` then `M` is Schur stable. -/
theorem schurStable_of_tendsto_entry {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, Tendsto (fun k : ℕ => (M ^ k) i j) atTop (𝓝 0)) : SchurStable M :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => h i j

/-- Schur stability is entrywise convergence of the powers to `0`. -/
theorem schurStable_iff_tendsto_entry {M : Matrix (Fin n) (Fin n) ℝ} :
    SchurStable M ↔ ∀ i j, Tendsto (fun k : ℕ => (M ^ k) i j) atTop (𝓝 0) :=
  ⟨fun h i j => h.tendsto_entry i j, schurStable_of_tendsto_entry⟩

/-- **Entrywise criterion for instability:** if some entry of `M ^ k` does not tend to `0`,
then `M` is not Schur stable. -/
theorem not_schurStable_of_not_tendsto_entry {M : Matrix (Fin n) (Fin n) ℝ} (i j : Fin n)
    (h : ¬ Tendsto (fun k : ℕ => (M ^ k) i j) atTop (𝓝 0)) : ¬ SchurStable M :=
  fun hM => h (hM.tendsto_entry i j)

/-- If some entry of `M ^ k` has absolute value `≥ ε > 0` for infinitely many `k`, then `M`
is not Schur stable. -/
theorem not_schurStable_of_frequently_le_abs_entry {M : Matrix (Fin n) (Fin n) ℝ}
    (i j : Fin n) {ε : ℝ} (hε : 0 < ε) (h : ∃ᶠ k in atTop, ε ≤ |(M ^ k) i j|) :
    ¬ SchurStable M := by
  intro hM
  have h0 : Tendsto (fun k : ℕ => |(M ^ k) i j|) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).1 (hM.tendsto_entry i j)
  exact h ((h0.eventually_lt_const hε).mono fun k hk => not_le.mpr hk)

/-- If some entry of `M ^ k` has absolute value `≥ 1` for every `k`, then `M` is not Schur
stable. -/
theorem not_schurStable_of_one_le_abs_entry {M : Matrix (Fin n) (Fin n) ℝ} (i j : Fin n)
    (h : ∀ k : ℕ, 1 ≤ |(M ^ k) i j|) : ¬ SchurStable M :=
  not_schurStable_of_frequently_le_abs_entry i j one_pos (Frequently.of_forall h)

/-! ### First examples -/

/-- The zero matrix is Schur stable. -/
theorem schurStable_zero : SchurStable (0 : Matrix (Fin n) (Fin n) ℝ) :=
  tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hk => zero_pow (Nat.pos_iff_ne_zero.mp hk)

/-- A nilpotent matrix is Schur stable (deadbeat behaviour: `M ^ k = 0` for all large `k`). -/
theorem schurStable_of_isNilpotent {M : Matrix (Fin n) (Fin n) ℝ} (h : IsNilpotent M) :
    SchurStable M := by
  obtain ⟨k₀, hk₀⟩ := h
  exact tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk => pow_eq_zero_of_le hk hk₀

/-! ### Upper triangular `2 × 2` matrices -/

/-- Powers of an upper triangular `2 × 2` matrix (`M 1 0 = 0`) are upper triangular, and their
`(1,1)` entry is the power of the `(1,1)` entry. -/
theorem pow_apply_one_of_upperTriangular {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 1 0 = 0)
    (k : ℕ) : (M ^ k) 1 0 = 0 ∧ (M ^ k) 1 1 = (M 1 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    constructor
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih0, h]
      ring
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih0, ih1]
      ring

/-- For an upper triangular `2 × 2` matrix (`M 1 0 = 0`), `(M ^ k) 1 1 = (M 1 1) ^ k`:
the diagonal entry `M 1 1` is an eigenvalue. -/
theorem pow_apply_one_one_of_upperTriangular {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 1 0 = 0)
    (k : ℕ) : (M ^ k) 1 1 = (M 1 1) ^ k :=
  (pow_apply_one_of_upperTriangular h k).2

/-- An upper triangular `2 × 2` matrix (`M 1 0 = 0`) whose diagonal entry `M 1 1` has absolute
value `≥ 1` is not Schur stable. -/
theorem not_schurStable_of_upperTriangular {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M 1 0 = 0)
    (h1 : 1 ≤ |M 1 1|) : ¬ SchurStable M :=
  not_schurStable_of_one_le_abs_entry 1 1 fun k => by
    rw [pow_apply_one_one_of_upperTriangular h, abs_pow]
    exact one_le_pow₀ h1

/-! ### Lyapunov inequality ⇒ Schur stability -/

/-- A positive definite real matrix dominates a positive multiple of the identity:
`W ≻ 0 → ∃ r > 0, r • 1 ⪯ W` (`r` can be taken to be the smallest eigenvalue). From Mathlib's
continuous functional calculus, `CFC.exists_pos_algebraMap_le_iff`. -/
theorem exists_pos_smul_one_le_of_posDef [Nonempty (Fin n)] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) : ∃ r : ℝ, 0 < r ∧ r • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ W := by
  obtain ⟨r, hr, hle⟩ := (CFC.exists_pos_algebraMap_le_iff W hW.isHermitian).2
    (fun x hx => hW.isStrictlyPositive.spectrum_pos hx)
  exact ⟨r, hr, by rwa [Algebra.algebraMap_eq_smul_one] at hle⟩

/-- **Lyapunov inequality ⇒ Schur stability** (LQ0, direction ⇐; the classical discrete-time
Lyapunov/Stein criterion — the strict inequality itself is not written in the local Bertsekas
sources, see `definitions/LQ.md`, remarks on ADP3 Example B.1). If `P ⪰ 0` and
`P − MᵀPM ≻ 0`, then `M ^ k → 0`.

Only `P ⪰ 0` is assumed; `P ≻ 0` then follows from `P = (P − MᵀPM) + MᵀPM`.
Proof: `V_k = (M^k)ᵀ P M^k ⪰ 0` has nonincreasing, hence convergent, diagonal entries, and
`V_k − V_{k+1} = (M^k)ᵀ (P − MᵀPM) M^k ⪰ r (M^k)ᵀ M^k` for some `r > 0`, so the squared column
norms of `M^k` are bounded by `(V_k − V_{k+1})_{jj} / r → 0`. -/
theorem schurStable_of_lyapunov {M P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (hW : (P - Mᵀ * P * M).PosDef) : SchurStable M := by
  refine schurStable_of_tendsto_entry fun i j => ?_
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨r, hr, hle⟩ := exists_pos_smul_one_le_of_posDef hW
  set a : ℕ → ℝ := fun k => ((M ^ k)ᵀ * P * M ^ k) j j with ha
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => by
    have h := hP.conjTranspose_mul_mul_same (M ^ k)
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.diag_nonneg
  have hstep : ∀ k, r * ((M ^ k) i j) ^ 2 ≤ a k - a (k + 1) := by
    intro k
    have h1 := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same (M ^ k)
    rw [conjTranspose_eq_transpose_of_trivial] at h1
    have h2 := h1.diag_nonneg (i := j)
    have h3 : ((M ^ k)ᵀ * (P - Mᵀ * P * M - r • 1) * M ^ k)
        = (M ^ k)ᵀ * P * M ^ k - (M ^ (k + 1))ᵀ * P * M ^ (k + 1)
          - r • ((M ^ k)ᵀ * M ^ k) := by
      rw [pow_succ']
      simp only [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [h3] at h2
    have h4 : ((M ^ k)ᵀ * M ^ k) j j = ∑ l, ((M ^ k) l j) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
    have h5 : ((M ^ k) i j) ^ 2 ≤ ∑ l, ((M ^ k) l j) ^ 2 :=
      Finset.single_le_sum (f := fun l => ((M ^ k) l j) ^ 2) (fun l _ => sq_nonneg _)
        (Finset.mem_univ i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h4] at h2
    nlinarith
  have hanti : Antitone a := antitone_nat_of_succ_le fun k => by
    have := hstep k
    nlinarith [sq_nonneg ((M ^ k) i j)]
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨k, rfl⟩; exact ha_nonneg k⟩
  have hdiff : Tendsto (fun k => (a k - a (k + 1)) / r) atTop (𝓝 0) := by
    have := (hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))).div_const r
    simpa using this
  have hsq : Tendsto (fun k => ((M ^ k) i j) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun k => sq_nonneg _)
      (fun k => by rw [le_div_iff₀ hr]; linarith [hstep k]) hdiff
  have habs : Tendsto (fun k => |(M ^ k) i j|) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at h
    exact h.congr fun k => Real.sqrt_sq_eq_abs _
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs

/-- **Comparison principle for the Stein inequality.** If `M` is Schur stable and
`D ⪯ Mᵀ D M` in the Loewner order, then `D ⪯ 0`. (Iterate: `D ⪯ (M^k)ᵀ D M^k → 0`; the
Loewner order is closed.) Classical; it is the step "the remainder `→ 0`" in
`definitions/LQ.md`, LQ4, step 6. -/
theorem le_zero_of_le_conj_of_schurStable {M D : Matrix (Fin n) (Fin n) ℝ}
    (hM : SchurStable M) (h : D ≤ Mᵀ * D * M) : D ≤ 0 := by
  have hk : ∀ k : ℕ, D ≤ (M ^ k)ᵀ * D * M ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      rw [Matrix.le_iff] at h ⊢
      have h' := h.conjTranspose_mul_mul_same (M ^ k)
      rw [conjTranspose_eq_transpose_of_trivial] at h'
      have e : (M ^ (k + 1))ᵀ * D * M ^ (k + 1) - (M ^ k)ᵀ * D * M ^ k
          = (M ^ k)ᵀ * (Mᵀ * D * M - D) * M ^ k := by
        rw [pow_succ']
        simp only [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rwa [e]
  have hlim : Tendsto (fun k : ℕ => (M ^ k)ᵀ * D * M ^ k) atTop (𝓝 0) := by
    have hM' : Tendsto (fun k : ℕ => M ^ k) atTop (𝓝 0) := hM
    have h1 : Tendsto (fun k : ℕ => (M ^ k)ᵀ) atTop (𝓝 0) :=
      (continuous_id.matrix_transpose.tendsto' (0 : Matrix (Fin n) (Fin n) ℝ) 0
        transpose_zero).comp hM'
    have := (h1.mul (tendsto_const_nhds (x := D))).mul hM'
    simpa using this
  exact ge_of_tendsto' hlim hk

/-! ### A sufficient condition for a stabilizing lookahead policy -/

namespace Data

variable (P : Data n m) {K : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}

/-- **Lyapunov certificate for a linear policy.** If `K ⪰ 0` and `T_L K ⪯ K`, i.e.
`Q + LᵀRL + A_LᵀKA_L ⪯ K`, then the closed loop `A_L = A + BL` is Schur stable. Indeed
`K − A_LᵀKA_L = (K − T_L K) + Q + LᵀRL ⪰ Q ≻ 0`, a strict Lyapunov inequality.
(Linear-policy form of the argument for LAZ (3.10): `T_μ J̃ ≤ J̃`, `J̃ ≥ 0` ⇒ `μ` stable;
uses `Q ≻ 0`.) -/
theorem schurStable_closedLoop_of_policyOp_le (hK : K.PosSemidef)
    (h : P.policyOp L K ≤ K) : SchurStable (P.closedLoop L) := by
  refine schurStable_of_lyapunov hK ?_
  have e : K - (P.closedLoop L)ᵀ * K * P.closedLoop L
      = P.Q + (Lᵀ * P.R * L + (K - P.policyOp L K)) := by
    simp only [policyOp]
    abel
  rw [e]
  exact P.hQ.add_posSemidef
    ((P.transpose_mul_R_mul_posSemidef L).add (Matrix.le_iff.mp h))

/-- **Sufficient condition for the region of stability** (LQ7): if `K ⪰ 0` and `F(K) ⪯ K`
then the one-step lookahead policy `u = L⁺(K) x` is stabilizing, i.e. `A + B L⁺(K)` is Schur
stable. Matrix LQ form of "`J̃ ≥ 0`, `T J̃ ≤ J̃` ⇒ `J̃` is in the region of stability"
(LAZ (3.10) = NM22 (18); MPC form LAZ (5.11); ROL20 Exercise 5.1(a)); see
`definitions/LQ.md`, "LQ7 — source status", fact (i). Uses `Q ≻ 0`, `R ≻ 0`.
The condition is sufficient, not necessary; the weaker condition `K ⪰ K*` is **not**
sufficient (`LQ/Region.lean`). -/
theorem schurStable_closedLoop_gain_of_riccati_le (hK : K.PosSemidef)
    (h : P.riccati K ≤ K) : SchurStable (P.closedLoop (P.gain K)) :=
  P.schurStable_closedLoop_of_policyOp_le hK (by rwa [P.policyOp_gain_of_posSemidef hK])

/-- **The optimal closed loop is Schur stable:** if `K* ⪰ 0` solves the Riccati equation
`K* = F(K*)`, then `A + B L⁺(K*)` is Schur stable (DP87 §2.1 Proposition (b), here under the
project's hypotheses `Q ≻ 0`, `R ≻ 0` instead of controllability/observability). -/
theorem IsRiccatiSolution.schurStable_closedLoop_gain {P : Data n m}
    (h : P.IsRiccatiSolution K) (hK : K.PosSemidef) :
    SchurStable (P.closedLoop (P.gain K)) :=
  P.schurStable_closedLoop_gain_of_riccati_le hK (le_of_eq h)

/-! ### Minimality and uniqueness of the positive semidefinite Riccati solution -/

/-- A positive semidefinite Riccati solution `K*` lies below every Lyapunov certificate: if
`K' ⪰ 0` and `T_L K' ⪯ K'` for some gain `L`, then `K* ⪯ K'`. In particular `K* ⪯ K_L` for the
cost matrix `K_L = T_L K_L ⪰ 0` of every linear policy (LQ3, "`K* ⪯ K_L` for every stabilizing
`L`"; `definitions/LQ.md`, LQ4, consequence (i)).
Proof: `K* ⪯ T_L K*` by (★) and `T_L K' ⪯ K'`, so
`K* − K' ⪯ T_L K* − T_L K' = A_Lᵀ (K* − K') A_L`; `A_L` is Schur stable by
`schurStable_closedLoop_of_policyOp_le`; conclude with `le_zero_of_le_conj_of_schurStable`. -/
theorem IsRiccatiSolution.le_of_policyOp_le {P : Data n m} {K' : Matrix (Fin n) (Fin n) ℝ}
    (h : P.IsRiccatiSolution K) (hK : K.PosSemidef) (hK' : K'.PosSemidef)
    (hL : P.policyOp L K' ≤ K') : K ≤ K' := by
  have hst := P.schurStable_closedLoop_of_policyOp_le hK' hL
  have hle : K - K' ≤ (P.closedLoop L)ᵀ * (K - K') * P.closedLoop L := by
    rw [← P.policyOp_sub]
    exact sub_le_sub (h.le_policyOp hK L) hL
  exact sub_nonpos.mp (le_zero_of_le_conj_of_schurStable hst hle)

/-- `{K ⪰ 0 : F(K) ⪯ K} ⊆ {K : K* ⪯ K}`: a positive semidefinite Riccati solution `K*` lies
below every `K' ⪰ 0` with `F(K') ⪯ K'` (matrix LQ form of "`T J ≤ J ⇒ J* ≤ J`"). The reverse
inclusion fails in the matrix case (`LQ/Region.lean`; cf. the remark under ROL20 Fig. 5.9.1). -/
theorem IsRiccatiSolution.le_of_riccati_le {P : Data n m} {K' : Matrix (Fin n) (Fin n) ℝ}
    (h : P.IsRiccatiSolution K) (hK : K.PosSemidef) (hK' : K'.PosSemidef)
    (h' : P.riccati K' ≤ K') : K ≤ K' :=
  h.le_of_policyOp_le hK hK' (L := P.gain K') (by rwa [P.policyOp_gain_of_posSemidef hK'])

/-- **Uniqueness of the positive semidefinite Riccati solution** (`Q ≻ 0`, `R ≻ 0`): two
positive semidefinite solutions of `K = F(K)` coincide (DP87 §2.1 Proposition (a), uniqueness
part; LAZ Example 2.1.1). Existence is not addressed here. -/
theorem IsRiccatiSolution.eq_of_posSemidef {P : Data n m} {K' : Matrix (Fin n) (Fin n) ℝ}
    (h : P.IsRiccatiSolution K) (hK : K.PosSemidef) (h' : P.IsRiccatiSolution K')
    (hK' : K'.PosSemidef) : K = K' :=
  le_antisymm (h.le_of_riccati_le hK hK' (le_of_eq h'))
    (h'.le_of_riccati_le hK' hK (le_of_eq h))

end Data

end AbstractDP.LQ
