/-
Track T1 — AbstractDP.  LQ/Region.lean
The region of stability of one-step lookahead for discrete-time LQ problems (LQ7), and a
machine-checked counterexample: `K ⪰ K*` does NOT imply that the one-step lookahead policy
`u = L⁺(K) x` is stabilizing.

The candidate conjecture (AGENTS.md §3.5, LQ7) was
        `K ⪰ K*`  (Loewner order)   ⟹   `A + B L⁺(K)` is Schur stable.
For scalar problems it is true: the region of stability is an interval `(S, ∞)` that contains
`K*` (LAZ Example A.3.1, LAZ p. 97; RLC2 p. 69). For matrices it is false. Counterexample
(`definitions/LQ.md`, "Candidate assumption findings", item 1; exact-arithmetic check in
`py/lq7_counterexample.py`; the example is the transcriber's, not from a source):

    A = [[0,1],[0,0]],   B = [0;1],   Q = I₂,   R = 1,
    K* = diag(1, 2),     K = K* + 4·vvᵀ = [[17,8],[8,6]],   v = (2,1)ᵀ.

Here `A` is nilpotent, `K*` is the (unique) positive semidefinite solution of the Riccati
equation, `L⁺(K*) = 0`, and `K ⪰ K*`, but `A + B L⁺(K) = [[0,1],[0,−8/7]]` has the eigenvalue
`−8/7` outside the unit disc. Mechanism: a large terminal weight in the direction `v` makes the
lookahead controller approximately null `vᵀ x_{k+1}`; the remaining dynamics are unstable.

## Main definitions
* `Data.stabilityRegion P = {K ⪰ 0 | A + B L⁺(K) Schur stable}` (AGENTS.md §3.5, LQ7; scalar:
  RLC2 pp. 68–69). It agrees with the cost-based region of LAZ §3.3 on quadratics because
  `Q ≻ 0`.

## Main results
* `Data.mem_stabilityRegion_of_riccati_le` — inner estimate `{K ⪰ 0 | F(K) ⪯ K} ⊆ region`;
  `Data.IsRiccatiSolution.mem_stabilityRegion` — `K*` belongs to the region.
* `RegionExample.*` — the explicit computations for the data above.
* `not_forall_ge_Kstar_stabilizing` — the counterexample in existential form.
* `exists_stabilityRegion_not_isUpperSet` — the region of stability need not be upward closed
  in the Loewner order.
-/
import AbstractDP.LQ.Basic
import AbstractDP.LQ.Stability

open Matrix
open scoped MatrixOrder

namespace AbstractDP.LQ

variable {n m : ℕ}

/-! ### The region of stability -/

/-- **Region of stability** of one-step lookahead (LQ7): the set of terminal cost matrices
`K ⪰ 0` whose one-step lookahead policy `u = L⁺(K) x` is stabilizing, i.e. `A + B L⁺(K)` is
Schur stable. Scalar definition: RLC2 pp. 68–69; abstract (cost-based) definition: LAZ §3.3 =
NM22 §3.2, which coincides with this one on quadratics because `Q ≻ 0`. No source defines or
analyses the matrix set (`definitions/LQ.md`, "LQ7 — source status"). -/
def Data.stabilityRegion (P : Data n m) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {K | K.PosSemidef ∧ SchurStable (P.closedLoop (P.gain K))}

/-- **Inner estimate of the region of stability:** every `K ⪰ 0` with `F(K) ⪯ K` belongs to
the region (LAZ (3.10) = NM22 (18) for quadratics; see
`Data.schurStable_closedLoop_gain_of_riccati_le`). -/
theorem Data.mem_stabilityRegion_of_riccati_le (P : Data n m)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (h : P.riccati K ≤ K) :
    K ∈ P.stabilityRegion :=
  ⟨hK, P.schurStable_closedLoop_gain_of_riccati_le hK h⟩

/-- A positive semidefinite solution `K*` of the Riccati equation belongs to the region of
stability. -/
theorem Data.IsRiccatiSolution.mem_stabilityRegion {P : Data n m}
    {K : Matrix (Fin n) (Fin n) ℝ} (h : P.IsRiccatiSolution K) (hK : K.PosSemidef) :
    K ∈ P.stabilityRegion :=
  ⟨hK, h.schurStable_closedLoop_gain hK⟩

/-! ### The counterexample -/

namespace RegionExample

/-- The LQ problem of the counterexample: a chain of two unit delays,
`x₁⁺ = x₂`, `x₂⁺ = u` (`A = [[0,1],[0,0]]`, `B = [0;1]`), with `Q = I₂`, `R = 1`. The open loop
`A` is nilpotent, hence already Schur stable. -/
def P : Data 2 1 where
  A := !![0, 1; 0, 0]
  B := !![0; 1]
  Q := 1
  R := 1
  hQ := Matrix.PosDef.one
  hR := Matrix.PosDef.one

/-- `K* = diag(1, 2)`: the positive semidefinite solution of the Riccati equation of `P`
(`riccati_Kstar`, `Kstar_unique`). -/
def Kstar : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

/-- `K = K* + 4·vvᵀ = [[17,8],[8,6]]` with `v = (2,1)ᵀ`: a terminal cost matrix above `K*`
in the Loewner order whose one-step lookahead policy is not stabilizing. -/
def K : Matrix (Fin 2) (Fin 2) ℝ := !![17, 8; 8, 6]

/-- `Bᵀ = [0, 1]`. -/
theorem B_transpose : P.Bᵀ = !![0, 1] := by
  ext i j
  fin_cases i; fin_cases j <;> rfl

/-- `Aᵀ = [[0,0],[1,0]]`. -/
theorem A_transpose : P.Aᵀ = !![0, 0; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Inverse of a nonzero `1 × 1` real matrix: `[a]⁻¹ = [a⁻¹]`. -/
theorem inv_fin_one (a : ℝ) (ha : a ≠ 0) :
    (!![a] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![a⁻¹] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, ha]

/-! #### The open loop and the Riccati solution `K*` -/

/-- `A² = 0`. -/
theorem A_sq : P.A ^ 2 = 0 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P]

/-- The open-loop matrix `A` is Schur stable (nilpotent). -/
theorem schurStable_A : SchurStable P.A := schurStable_of_isNilpotent ⟨2, A_sq⟩

/-- `R + BᵀK*B = [3]`. -/
theorem S_Kstar : P.S Kstar = !![3] := by
  rw [Data.S, B_transpose]
  ext i j
  fin_cases i; fin_cases j
  simp [P, Kstar]
  norm_num

/-- `K* = diag(1,2)` solves the Riccati equation: `F(K*) = K*`. -/
theorem riccati_Kstar : P.riccati Kstar = Kstar := by
  rw [Data.riccati, S_Kstar, inv_fin_one 3 (by norm_num), B_transpose, A_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Kstar]
  norm_num

/-- `K*` is a solution of the algebraic Riccati equation of `P`. -/
theorem isRiccatiSolution_Kstar : P.IsRiccatiSolution Kstar := riccati_Kstar

/-- `K* = diag(1,2) ≻ 0`. -/
theorem Kstar_posDef : Kstar.PosDef := by
  have h : Kstar = Matrix.diagonal ![1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Kstar]
  rw [h]
  exact Matrix.PosDef.diagonal fun i => by fin_cases i <;> simp

/-- `K*` is the **unique** positive semidefinite solution of the Riccati equation of `P`
(by `Data.IsRiccatiSolution.eq_of_posSemidef`); classically, `xᵀ K* x` is the optimal cost. -/
theorem Kstar_unique {K' : Matrix (Fin 2) (Fin 2) ℝ} (hK' : K'.PosSemidef)
    (h : P.riccati K' = K') : K' = Kstar :=
  Data.IsRiccatiSolution.eq_of_posSemidef h hK' isRiccatiSolution_Kstar Kstar_posDef.posSemidef

/-- The optimal gain is `L* = L⁺(K*) = 0`. -/
theorem gain_Kstar : P.gain Kstar = 0 := by
  rw [Data.gain, S_Kstar, inv_fin_one 3 (by norm_num), B_transpose]
  ext i j
  fin_cases i; fin_cases j <;> simp [P, Kstar]

/-- The optimal closed loop `A + B L*` equals `A`; it is nilpotent, hence Schur stable. -/
theorem schurStable_closedLoop_gain_Kstar : SchurStable (P.closedLoop (P.gain Kstar)) := by
  rw [gain_Kstar, Data.closedLoop_zero]
  exact schurStable_A

/-- `K*` belongs to the region of stability. -/
theorem Kstar_mem_stabilityRegion : Kstar ∈ P.stabilityRegion :=
  ⟨Kstar_posDef.posSemidef, schurStable_closedLoop_gain_Kstar⟩

/-! #### The terminal cost `K ⪰ K*` -/

/-- `K* ⪯ K` in the Loewner order: `K − K* = [[16,8],[8,4]] = wᵀw` with `w = [4, 2]`
(i.e. `4·vvᵀ`, `v = (2,1)ᵀ`). -/
theorem Kstar_le_K : Kstar ≤ K := by
  rw [Matrix.le_iff]
  have hT : (!![4, 2] : Matrix (Fin 1) (Fin 2) ℝ)ᴴ = !![4; 2] := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have e : K - Kstar
      = (!![4, 2] : Matrix (Fin 1) (Fin 2) ℝ)ᴴ * (!![4, 2] : Matrix (Fin 1) (Fin 2) ℝ) := by
    rw [hT]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Kstar] <;> norm_num
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `K ≻ 0` (as `K ⪰ K* ≻ 0`). -/
theorem K_posDef : K.PosDef := by
  have h := Kstar_posDef.add_posSemidef (Matrix.le_iff.mp Kstar_le_K)
  rwa [add_sub_cancel] at h

/-- `K ⪰ 0`. -/
theorem K_posSemidef : K.PosSemidef := K_posDef.posSemidef

/-- `R + BᵀKB = [7]`. -/
theorem S_K : P.S K = !![7] := by
  rw [Data.S, B_transpose]
  ext i j
  fin_cases i; fin_cases j
  simp [P, K]
  norm_num

/-- The one-step lookahead gain from `K` is `L⁺(K) = [0, −8/7]`. -/
theorem gain_K : P.gain K = !![0, -8 / 7] := by
  rw [Data.gain, S_K, inv_fin_one 7 (by norm_num), B_transpose]
  ext i j
  fin_cases i; fin_cases j <;> simp [P, K]
  norm_num

/-- The closed loop of the one-step lookahead policy from `K` is
`A + B L⁺(K) = [[0,1],[0,−8/7]]`. -/
theorem closedLoop_gain_K : P.closedLoop (P.gain K) = !![0, 1; 0, -8 / 7] := by
  rw [gain_K, Data.closedLoop]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P]

/-- **The one-step lookahead policy from `K` is not stabilizing:** the closed loop
`[[0,1],[0,−8/7]]` is upper triangular with diagonal entry `−8/7`, so the `(1,1)` entry of its
`k`-th power is `(−8/7)^k`, of absolute value `≥ 1`. -/
theorem not_schurStable_closedLoop_gain_K : ¬ SchurStable (P.closedLoop (P.gain K)) := by
  rw [closedLoop_gain_K]
  refine not_schurStable_of_upperTriangular (by simp) ?_
  norm_num [abs_of_neg]

/-- `K` is not in the region of stability. -/
theorem K_not_mem_stabilityRegion : K ∉ P.stabilityRegion :=
  fun h => not_schurStable_closedLoop_gain_K h.2

/-- Consistency with the sufficient condition `F(K) ⪯ K`: it fails for `K`
(contrapositive of `Data.schurStable_closedLoop_gain_of_riccati_le`). In particular
`{K ⪰ 0 | F(K) ⪯ K}` is strictly smaller than `{K | K ⪰ K*}` here, as warned in the remark
under ROL20 Fig. 5.9.1. -/
theorem not_riccati_K_le : ¬ P.riccati K ≤ K := fun h =>
  not_schurStable_closedLoop_gain_K (P.schurStable_closedLoop_gain_of_riccati_le K_posSemidef h)

/-! #### Two-step lookahead from `K` is stabilizing -/

/-- `F(K) = diag(1, 62/7)`. -/
theorem riccati_K : P.riccati K = !![1, 0; 0, 62 / 7] := by
  rw [Data.riccati, S_K, inv_fin_one 7 (by norm_num), B_transpose, A_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, K]
  norm_num

/-- `R + BᵀF(K)B = [69/7]`. -/
theorem S_riccati_K : P.S (P.riccati K) = !![69 / 7] := by
  rw [riccati_K, Data.S, B_transpose]
  ext i j
  fin_cases i; fin_cases j
  simp [P]
  norm_num

/-- The two-step lookahead gain from `K` is `L⁺(F(K)) = 0`. -/
theorem gain_riccati_K : P.gain (P.riccati K) = 0 := by
  rw [Data.gain, S_riccati_K, inv_fin_one (69 / 7) (by norm_num), riccati_K, B_transpose]
  ext i j
  fin_cases i; fin_cases j <;> simp [P]

/-- **Two-step lookahead from `K` is stabilizing:** `A + B L⁺(F(K)) = A` is Schur stable, so
`F(K)` belongs to the region of stability although `K` does not (an instance of "the region of
stability is enlarged as the length of the lookahead increases", RLC2 p. 69). -/
theorem riccati_K_mem_stabilityRegion : P.riccati K ∈ P.stabilityRegion := by
  refine ⟨(P.riccati_posDef K_posSemidef).posSemidef, ?_⟩
  rw [gain_riccati_K, Data.closedLoop_zero]
  exact schurStable_A

end RegionExample

/-! ### Summary -/

/-- **`K ⪰ K*` does not imply that one-step lookahead is stabilizing.** There is an LQ problem
with `n = 2` states and `m = 1` control, `Q ≻ 0`, `R ≻ 0` (built into `Data`), a positive
semidefinite solution `K*` of its Riccati equation `K* = F(K*)` and a matrix `K ⪰ K*` (Loewner
order) such that the closed loop `A + B L⁺(K)` of the one-step lookahead policy from `K` is
**not** Schur stable.

This refutes the candidate conjecture "`K ⪰ K*` ⇒ `A + B L⁺(K)` Schur stable" (AGENTS.md §3.5,
LQ7). The scalar picture — region of stability `=` an interval `(S, ∞)` containing `K*`
(LAZ Example A.3.1, LAZ p. 97; RLC2 p. 69) — does not generalize to matrices. The sources
never claim the matrix statement; LAZ p. 98 leaves the multidimensional analogue of its scalar
analysis as a question for further research.

Witness: `RegionExample.P`, `RegionExample.Kstar = diag(1,2)`,
`RegionExample.K = [[17,8],[8,6]]`, closed loop `[[0,1],[0,−8/7]]`. In addition, for this
witness: the open loop `A` is itself Schur stable (`RegionExample.schurStable_A`), `K*` is the
unique positive semidefinite Riccati solution (`RegionExample.Kstar_unique`) and lies in the
region of stability (`RegionExample.Kstar_mem_stabilityRegion`), and two-step lookahead from
`K` is stabilizing (`RegionExample.riccati_K_mem_stabilityRegion`). A correct sufficient
condition is `K ⪰ 0` together with `F(K) ⪯ K` (`Data.mem_stabilityRegion_of_riccati_le`);
positive semidefiniteness cannot be dropped (`riccati_le_not_sufficient_without_posSemidef`). -/
theorem not_forall_ge_Kstar_stabilizing :
    ∃ (P : Data 2 1) (Kstar K : Matrix (Fin 2) (Fin 2) ℝ),
      P.riccati Kstar = Kstar ∧ Kstar.PosSemidef ∧ Kstar ≤ K ∧
        ¬ SchurStable (P.closedLoop (P.gain K)) :=
  ⟨RegionExample.P, RegionExample.Kstar, RegionExample.K, RegionExample.riccati_Kstar,
    RegionExample.Kstar_posDef.posSemidef, RegionExample.Kstar_le_K,
    RegionExample.not_schurStable_closedLoop_gain_K⟩

/-- **The region of stability need not be upward closed** in the Loewner order: for the LQ
problem `RegionExample.P`, `K*` belongs to the region, `K ⪰ K*`, and `K` does not. Contrast
with the scalar case, where the region is an interval `(S, ∞)` (LAZ Example A.3.1). -/
theorem exists_stabilityRegion_not_isUpperSet :
    ∃ P : Data 2 1, ¬ IsUpperSet P.stabilityRegion :=
  ⟨RegionExample.P, fun h => RegionExample.K_not_mem_stabilityRegion
    (h RegionExample.Kstar_le_K RegionExample.Kstar_mem_stabilityRegion)⟩

/-! ### `F(K) ⪯ K` alone is not sufficient

The sufficient condition `Data.schurStable_closedLoop_gain_of_riccati_le` assumes `K ⪰ 0`.
The scalar example below (`a = 10`, `b = q = r = 1`, `K = −1/2`) shows that this cannot be
dropped, even when `R + BᵀKB` is positive. Found and proved by the second Reviewer
(`REVIEWS/R2_statements_review.md`, Finding 1 and Appendix A.2). -/

namespace NonPSDExample

/-- The scalar LQ problem `x⁺ = 10 x + u`, cost `x² + u²`. -/
def P : Data 1 1 where
  A := !![10]
  B := !![1]
  Q := 1
  R := 1
  hQ := Matrix.PosDef.one
  hR := Matrix.PosDef.one

/-- The (negative) terminal cost matrix `K = −1/2`. -/
noncomputable def K : Matrix (Fin 1) (Fin 1) ℝ := !![-1 / 2]

theorem B_transpose : P.Bᵀ = !![1] := by
  ext i j; fin_cases i; fin_cases j; rfl

theorem A_transpose : P.Aᵀ = !![10] := by
  ext i j; fin_cases i; fin_cases j; rfl

/-- `R + BᵀKB = 1/2`, which is positive. -/
theorem S_K : P.S K = !![1 / 2] := by
  rw [Data.S, B_transpose]
  ext i j; fin_cases i; fin_cases j
  simp [P, K]
  norm_num

/-- The lookahead gain is `L⁺(K) = 10`. -/
theorem gain_K : P.gain K = !![10] := by
  rw [Data.gain, S_K, RegionExample.inv_fin_one (1 / 2) (by norm_num), B_transpose]
  ext i j; fin_cases i; fin_cases j
  simp [P, K]
  norm_num

/-- `F(K) = −99`. -/
theorem riccati_K : P.riccati K = !![-99] := by
  rw [Data.riccati, S_K, RegionExample.inv_fin_one (1 / 2) (by norm_num), B_transpose,
    A_transpose]
  ext i j; fin_cases i; fin_cases j
  simp [P, K]
  norm_num

/-- `F(K) ⪯ K`. -/
theorem riccati_K_le : P.riccati K ≤ K := by
  rw [Matrix.le_iff, riccati_K]
  have e : K - !![-99] = Matrix.diagonal (fun _ : Fin 1 => (197 / 2 : ℝ)) := by
    ext i j; fin_cases i; fin_cases j
    simp [K]; norm_num
  rw [e]
  exact Matrix.PosSemidef.diagonal fun _ => by norm_num

/-- The closed loop under the lookahead gain is `A + B L⁺(K) = 20`. -/
theorem closedLoop_gain_K : P.closedLoop (P.gain K) = !![20] := by
  rw [gain_K, Data.closedLoop]
  ext i j; fin_cases i; fin_cases j
  simp [P]
  norm_num

theorem pow_fin_one (a : ℝ) (k : ℕ) :
    ((!![a] : Matrix (Fin 1) (Fin 1) ℝ) ^ k) 0 0 = a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply]; simp [ih, pow_succ]

end NonPSDExample

/-- **`F(K) ⪯ K` does not imply that one-step lookahead is stabilizing unless `K ⪰ 0`.**
For the scalar problem `NonPSDExample.P` and `K = −1/2`: `R + BᵀKB` is invertible (indeed
positive), `F(K) ⪯ K`, and the closed loop `A + B L⁺(K) = 20` is not Schur stable. -/
theorem riccati_le_not_sufficient_without_posSemidef :
    IsUnit (NonPSDExample.P.S NonPSDExample.K) ∧
      NonPSDExample.P.riccati NonPSDExample.K ≤ NonPSDExample.K ∧
      ¬ SchurStable (NonPSDExample.P.closedLoop (NonPSDExample.P.gain NonPSDExample.K)) := by
  refine ⟨?_, NonPSDExample.riccati_K_le, ?_⟩
  · rw [NonPSDExample.S_K, Matrix.isUnit_iff_isUnit_det]
    simp
  · rw [NonPSDExample.closedLoop_gain_K]
    refine not_schurStable_of_one_le_abs_entry 0 0 fun k => ?_
    rw [NonPSDExample.pow_fin_one, abs_pow]
    exact one_le_pow₀ (by norm_num)

end AbstractDP.LQ
