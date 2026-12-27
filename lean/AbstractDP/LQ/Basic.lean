/-
Track T1 — AbstractDP.  LQ/Basic.lean
Discrete-time linear-quadratic (LQ) control: problem data, the Riccati map, the Bellman operator
of a linear policy on quadratic cost functions, and the completion-of-squares identity (★) that
links them.

System `x_{k+1} = A x_k + B u_k`, cost `Σ_k (x_kᵀ Q x_k + u_kᵀ R u_k)` with `Q ≻ 0`, `R ≻ 0`
(AGENTS.md §3.5; Bertsekas, *Lessons from AlphaZero* (LAZ), Example 2.1.1, eqs. (2.5)–(2.6)).
A quadratic cost function `J(x) = xᵀ K x` is represented by its matrix `K`, a linear policy
`μ(x) = L x` by its gain `L`. Sign convention of all Bertsekas sources: `u = L x`, closed loop
`A + B L`.

## Main definitions (for `P : Data n m`)
* `P.closedLoop L = A + B L`               — the closed-loop matrix `A_L`;
* `P.S K = R + Bᵀ K B`                     — the Hessian in `u` of the one-step lookahead problem;
* `P.gain K = −(R + BᵀKB)⁻¹ BᵀKA`          — one-step lookahead / policy-improvement gain `L⁺(K)`;
* `P.riccati K`                            — the Riccati map `F` (LAZ (2.15));
* `P.policyOp L K = Q + LᵀRL + A_LᵀKA_L`   — the operator `T_L` restricted to quadratics;
* `P.IsRiccatiSolution K`                  — the algebraic Riccati equation `K = F(K)`.

## Main results
* `policyOp_eq_riccati_add` (★): for symmetric `K` with `R + BᵀKB` invertible and every `L`,
  `T_L K = F(K) + (L − L⁺(K))ᵀ (R + BᵀKB) (L − L⁺(K))`.
* `policyOp_gain`: `T_{L⁺(K)} K = F(K)`; `riccati_le_policyOp`: `F(K) ⪯ T_L K` for `K ⪰ 0`;
  `isLeast_riccati`: `F(K) = min_L T_L K` in the Loewner order.
* `policyOp_mono`, `riccati_mono`: monotonicity in the Loewner order.
* `riccati_posDef`, `Q_le_riccati`: `F(K) ⪰ Q ≻ 0` for `K ⪰ 0`.

The identity (★) is not printed in the Bertsekas sources; it is the "direct calculation" behind
DP87 (2.21) and the matrix form of RLC2 (1.52)–(1.53). A 12-line derivation is in
`definitions/LQ.md`, section "LQ4 — source status", steps 1–3. Hypotheses actually needed:
`K` symmetric and `R + BᵀKB` invertible; neither `K ⪰ 0` nor any stability assumption is used.

Over `ℝ` the Mathlib predicates `Matrix.PosDef`/`PosSemidef` are phrased with `conjTranspose`;
the bridge to `transpose` is `Matrix.conjTranspose_eq_transpose_of_trivial`.
-/
import Mathlib.Analysis.Matrix.Order

open Matrix
open scoped MatrixOrder

namespace AbstractDP.LQ

/-- Data of a discrete-time linear-quadratic problem: system `x_{k+1} = A x_k + B u_k` with
`n` states and `m` controls, stage cost `xᵀ Q x + uᵀ R u`, with `Q ≻ 0` and `R ≻ 0`
(AGENTS.md §3.5; LAZ Example 2.1.1, eqs. (2.5)–(2.6)). Positive definiteness includes
symmetry. -/
structure Data (n m : ℕ) where
  /-- State matrix `A` (`n × n`). -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input matrix `B` (`n × m`). -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- State cost weight `Q` (`n × n`). -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- Control cost weight `R` (`m × m`). -/
  R : Matrix (Fin m) (Fin m) ℝ
  /-- The state cost weight is positive definite, `Q ≻ 0`. -/
  hQ : Q.PosDef
  /-- The control cost weight is positive definite, `R ≻ 0`. -/
  hR : R.PosDef

namespace Data

variable {n m : ℕ} (P : Data n m)

/-! ### Definitions -/

/-- Closed-loop matrix `A_L = A + B L` of the linear policy `u = L x`
(DP87 (2.15); scalar: LAZ §4.1). -/
def closedLoop (L : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.A + P.B * L

/-- `S(K) = R + Bᵀ K B`: the Hessian (up to the factor 2) in `u` of the one-step lookahead
objective `xᵀQx + uᵀRu + (Ax + Bu)ᵀ K (Ax + Bu)`. It is positive definite for `K ⪰ 0`
(`S_posDef`). -/
def S (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  P.R + P.Bᵀ * K * P.B

/-- One-step lookahead (policy-improvement) gain `L⁺(K) = −(R + BᵀKB)⁻¹ BᵀKA`: the linear policy
`u = L⁺(K) x` minimizes `xᵀQx + uᵀRu + (Ax + Bu)ᵀ K (Ax + Bu)` over `u` when `R + BᵀKB ≻ 0`
(DP87 (2.16); LAZ Example 2.1.1; scalar: LAZ (4.9)). If `R + BᵀKB` is singular, Mathlib's
`⁻¹` returns `0` and the definition is a junk value. -/
noncomputable def gain (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  -((P.S K)⁻¹ * P.Bᵀ * K * P.A)

/-- The Riccati map `F(K) = Q + AᵀKA − AᵀKB (R + BᵀKB)⁻¹ BᵀKA` (LAZ (2.15); DP87 (2.13)–(2.14)):
the Bellman operator `T` restricted to quadratic cost functions `xᵀ K x`. Meaningful when
`R + BᵀKB` is invertible. -/
noncomputable def riccati (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.Q + P.Aᵀ * K * P.A - P.Aᵀ * K * P.B * (P.S K)⁻¹ * P.Bᵀ * K * P.A

/-- `T_L K = Q + LᵀRL + A_Lᵀ K A_L`: the Bellman operator `T_μ` of the linear policy `μ(x) = L x`
acting on the quadratic cost function `xᵀ K x` (scalar: `F_L` of LAZ (4.7)). For Schur-stable
`A_L` its unique fixed point is the policy cost matrix `K_L` (the Lyapunov equation of LQ1). -/
def policyOp (L : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  P.Q + Lᵀ * P.R * L + (P.closedLoop L)ᵀ * K * (P.closedLoop L)

/-- `K` solves the discrete-time algebraic Riccati equation `K = F(K)` (LAZ (2.14);
DP87 (2.14)). No symmetry or definiteness is built into the predicate. -/
def IsRiccatiSolution (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.riccati K = K

variable {K K' : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}

/-! ### Symmetry -/

/-- The state weight `Q` is symmetric. -/
theorem Q_isSymm : P.Q.IsSymm := P.hQ.isHermitian.isSymm

/-- The control weight `R` is symmetric. -/
theorem R_isSymm : P.R.IsSymm := P.hR.isHermitian.isSymm

/-- `S(K) = R + BᵀKB` is symmetric for symmetric `K`. -/
theorem S_isSymm (hK : K.IsSymm) : (P.S K).IsSymm := by
  refine P.R_isSymm.add ?_
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hK.eq, Matrix.mul_assoc]

/-- `(R + BᵀKB)⁻¹` is symmetric for symmetric `K` (no invertibility needed: Mathlib's inverse
of a singular matrix is `0`). -/
theorem S_inv_isSymm (hK : K.IsSymm) : ((P.S K)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, transpose_nonsing_inv, (P.S_isSymm hK).eq]

/-- `T_L K` is symmetric for symmetric `K`. -/
theorem policyOp_isSymm (hK : K.IsSymm) (L : Matrix (Fin m) (Fin n) ℝ) :
    (P.policyOp L K).IsSymm := by
  simp only [Matrix.IsSymm, policyOp, transpose_add, transpose_mul, transpose_transpose,
    P.Q_isSymm.eq, P.R_isSymm.eq, hK.eq, Matrix.mul_assoc]

/-- The Riccati map preserves symmetry: `F(K)` is symmetric for symmetric `K`. -/
theorem riccati_isSymm (hK : K.IsSymm) : (P.riccati K).IsSymm := by
  simp only [Matrix.IsSymm, riccati, transpose_add, transpose_sub, transpose_mul,
    transpose_transpose, P.Q_isSymm.eq, (P.S_inv_isSymm hK).eq, hK.eq, Matrix.mul_assoc]

/-! ### Positive definiteness and invertibility of `R + BᵀKB` -/

/-- For `K ⪰ 0` the matrix `S(K) = R + BᵀKB` is positive definite: the one-step lookahead
minimization is a strictly convex quadratic problem (scalar: RLC2 (1.47)–(1.48); cf.
`definitions/LQ.md`, finding 10). -/
theorem S_posDef (hK : K.PosSemidef) : (P.S K).PosDef := by
  have h := hK.conjTranspose_mul_mul_same P.B
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact P.hR.add_posSemidef h

/-- For `K ⪰ 0` the matrix `R + BᵀKB` is invertible. -/
theorem isUnit_S (hK : K.PosSemidef) : IsUnit (P.S K) := (P.S_posDef hK).isUnit

/-- For `K ⪰ 0` the determinant of `R + BᵀKB` is a unit (the form used by
`Matrix.nonsing_inv_mul`). -/
theorem isUnit_det_S (hK : K.PosSemidef) : IsUnit (P.S K).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (P.isUnit_S hK)

/-- `(R + BᵀKB)⁻¹ (R + BᵀKB) = 1` when `R + BᵀKB` is invertible. -/
theorem S_inv_mul_S (hS : IsUnit (P.S K)) : (P.S K)⁻¹ * P.S K = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)

/-- `(R + BᵀKB) (R + BᵀKB)⁻¹ = 1` when `R + BᵀKB` is invertible. -/
theorem S_mul_S_inv (hS : IsUnit (P.S K)) : P.S K * (P.S K)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)

/-! ### The lookahead gain -/

/-- First-order optimality condition of the one-step lookahead problem:
`(R + BᵀKB) L⁺(K) = −BᵀKA`. -/
theorem S_mul_gain (hS : IsUnit (P.S K)) : P.S K * P.gain K = -(P.Bᵀ * K * P.A) := by
  simp only [gain, Matrix.mul_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P.S K), P.S_mul_S_inv hS, Matrix.one_mul]

/-- Transpose of the lookahead gain for symmetric `K`: `L⁺(K)ᵀ = −AᵀKB (R + BᵀKB)⁻¹`. -/
theorem gain_transpose (hK : K.IsSymm) :
    (P.gain K)ᵀ = -(P.Aᵀ * K * P.B * (P.S K)⁻¹) := by
  simp only [gain, transpose_neg, transpose_mul, transpose_transpose, (P.S_inv_isSymm hK).eq,
    hK.eq, Matrix.mul_assoc]

/-- Transposed optimality condition: `L⁺(K)ᵀ (R + BᵀKB) = −AᵀKB` for symmetric `K`. -/
theorem gain_transpose_mul_S (hK : K.IsSymm) (hS : IsUnit (P.S K)) :
    (P.gain K)ᵀ * P.S K = -(P.Aᵀ * K * P.B) := by
  rw [P.gain_transpose hK, Matrix.neg_mul, Matrix.mul_assoc _ _ (P.S K), P.S_inv_mul_S hS,
    Matrix.mul_one]

/-- The closed-loop matrix of the zero gain is the open-loop matrix `A`. -/
@[simp] theorem closedLoop_zero : P.closedLoop 0 = P.A := by simp [closedLoop]

/-- `T_0 K = Q + AᵀKA`: the Bellman operator of the zero policy `u ≡ 0`. -/
@[simp] theorem policyOp_zero (K : Matrix (Fin n) (Fin n) ℝ) :
    P.policyOp 0 K = P.Q + P.Aᵀ * K * P.A := by simp [policyOp]

/-! ### Completion of squares -/

/-- **Completion of squares (★).** For a symmetric `K` with `R + BᵀKB` invertible and every
gain `L`,
`Q + LᵀRL + (A + BL)ᵀ K (A + BL) = F(K) + (L − L⁺(K))ᵀ (R + BᵀKB) (L − L⁺(K))`,
i.e. `T_L K = T K + (L − L⁺(K))ᵀ S(K) (L − L⁺(K))` on quadratics.

Classical; not printed in the Bertsekas sources (it is the "direct calculation" behind DP87
(2.21)). Derivation: `definitions/LQ.md`, section "LQ4 — source status", steps 1–3. Both
hypotheses are needed: symmetry of `K` (for the cross terms `AᵀKBL`, `LᵀBᵀKA`) and
invertibility of `R + BᵀKB` (otherwise `L⁺(K)` and `F(K)` are junk values). Neither `K ⪰ 0`
nor stability of any closed loop is used. -/
theorem policyOp_eq_riccati_add (hK : K.IsSymm) (hS : IsUnit (P.S K))
    (L : Matrix (Fin m) (Fin n) ℝ) :
    P.policyOp L K = P.riccati K + (L - P.gain K)ᵀ * P.S K * (L - P.gain K) := by
  have h1 := P.S_mul_gain hS
  have h2 := P.gain_transpose_mul_S hK hS
  have h3 : (P.gain K)ᵀ * P.S K * P.gain K
      = P.Aᵀ * K * P.B * (P.S K)⁻¹ * P.Bᵀ * K * P.A := by
    rw [h2]
    simp only [gain, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have expand : (L - P.gain K)ᵀ * P.S K * (L - P.gain K)
      = Lᵀ * P.S K * L - Lᵀ * (P.S K * P.gain K) - (P.gain K)ᵀ * P.S K * L
        + (P.gain K)ᵀ * P.S K * P.gain K := by
    simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [expand, h3, h1, h2]
  simp only [policyOp, riccati, closedLoop, S, transpose_add, transpose_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- (★) for `K ⪰ 0`, where symmetry of `K` and invertibility of `R + BᵀKB` are automatic. -/
theorem policyOp_eq_riccati_add_of_posSemidef (hK : K.PosSemidef)
    (L : Matrix (Fin m) (Fin n) ℝ) :
    P.policyOp L K = P.riccati K + (L - P.gain K)ᵀ * P.S K * (L - P.gain K) :=
  P.policyOp_eq_riccati_add hK.isHermitian.isSymm (P.isUnit_S hK) L

/-- **The lookahead gain attains the Riccati map:** `T_{L⁺(K)} K = F(K)`, i.e.
`T_μ̃ J̃ = T J̃` for the one-step lookahead policy `μ̃` on quadratics (LAZ §3.2; scalar:
RLC2 (1.47)–(1.48)). -/
theorem policyOp_gain (hK : K.IsSymm) (hS : IsUnit (P.S K)) :
    P.policyOp (P.gain K) K = P.riccati K := by
  rw [P.policyOp_eq_riccati_add hK hS, sub_self, Matrix.mul_zero, add_zero]

/-- `T_{L⁺(K)} K = F(K)` for `K ⪰ 0`. -/
theorem policyOp_gain_of_posSemidef (hK : K.PosSemidef) :
    P.policyOp (P.gain K) K = P.riccati K :=
  P.policyOp_gain hK.isHermitian.isSymm (P.isUnit_S hK)

/-- `F(K) ⪯ T_L K` in the Loewner order for `K ⪰ 0` and every gain `L`: on quadratics,
`T J ≤ T_μ J` for every linear policy `μ` (scalar: RLC2 (1.52)). -/
theorem riccati_le_policyOp (hK : K.PosSemidef) (L : Matrix (Fin m) (Fin n) ℝ) :
    P.riccati K ≤ P.policyOp L K := by
  rw [Matrix.le_iff, P.policyOp_eq_riccati_add_of_posSemidef hK, add_sub_cancel_left]
  have h := (P.S_posDef hK).posSemidef.conjTranspose_mul_mul_same (L - P.gain K)
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- **`F(K) = min_L T_L K`** in the Loewner order, for `K ⪰ 0`: the Riccati map is the least
element of `{T_L K | L}`, attained at `L = L⁺(K)` (matrix form of RLC2 (1.52)–(1.53)). -/
theorem isLeast_riccati (hK : K.PosSemidef) :
    IsLeast (Set.range fun L : Matrix (Fin m) (Fin n) ℝ => P.policyOp L K) (P.riccati K) :=
  ⟨⟨P.gain K, P.policyOp_gain_of_posSemidef hK⟩, by
    rintro _ ⟨L, rfl⟩
    exact P.riccati_le_policyOp hK L⟩

/-! ### Monotonicity -/

/-- `T_L` is affine with linear part `X ↦ A_Lᵀ X A_L`: `T_L K' − T_L K = A_Lᵀ (K' − K) A_L`. -/
theorem policyOp_sub (L : Matrix (Fin m) (Fin n) ℝ) (K K' : Matrix (Fin n) (Fin n) ℝ) :
    P.policyOp L K' - P.policyOp L K = (P.closedLoop L)ᵀ * (K' - K) * P.closedLoop L := by
  simp only [policyOp, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- **Monotonicity of `T_L`** in the Loewner order: `K ⪯ K' → T_L K ⪯ T_L K'`
(the monotonicity assumption of abstract DP, restricted to quadratics). -/
theorem policyOp_mono (L : Matrix (Fin m) (Fin n) ℝ) (h : K ≤ K') :
    P.policyOp L K ≤ P.policyOp L K' := by
  rw [Matrix.le_iff] at h ⊢
  rw [P.policyOp_sub]
  have h' := h.conjTranspose_mul_mul_same (P.closedLoop L)
  rwa [conjTranspose_eq_transpose_of_trivial] at h'

/-- **Monotonicity of the Riccati map** on the positive semidefinite cone:
`0 ⪯ K ⪯ K' → F(K) ⪯ F(K')`. Proof: `F(K) ⪯ T_{L⁺(K')} K ⪯ T_{L⁺(K')} K' = F(K')`. -/
theorem riccati_mono (hK : K.PosSemidef) (h : K ≤ K') : P.riccati K ≤ P.riccati K' := by
  have hK' : K'.PosSemidef := by
    have := hK.add (Matrix.le_iff.mp h)
    rwa [add_sub_cancel] at this
  calc P.riccati K ≤ P.policyOp (P.gain K') K := P.riccati_le_policyOp hK _
    _ ≤ P.policyOp (P.gain K') K' := P.policyOp_mono _ h
    _ = P.riccati K' := P.policyOp_gain_of_posSemidef hK'

/-! ### Positivity -/

/-- `LᵀRL ⪰ 0` for every gain `L`. -/
theorem transpose_mul_R_mul_posSemidef (L : Matrix (Fin m) (Fin n) ℝ) :
    (Lᵀ * P.R * L).PosSemidef := by
  have h := P.hR.posSemidef.conjTranspose_mul_mul_same L
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- `T_L K − Q = LᵀRL + A_LᵀKA_L ⪰ 0` for `K ⪰ 0`, i.e. `Q ⪯ T_L K`. -/
theorem Q_le_policyOp (hK : K.PosSemidef) (L : Matrix (Fin m) (Fin n) ℝ) :
    P.Q ≤ P.policyOp L K := by
  rw [Matrix.le_iff]
  have h := hK.conjTranspose_mul_mul_same (P.closedLoop L)
  rw [conjTranspose_eq_transpose_of_trivial] at h
  have e : P.policyOp L K - P.Q
      = Lᵀ * P.R * L + (P.closedLoop L)ᵀ * K * P.closedLoop L := by
    simp only [policyOp]
    abel
  rw [e]
  exact (P.transpose_mul_R_mul_posSemidef L).add h

/-- `T_L K ≻ 0` for `K ⪰ 0` (because `Q ≻ 0`). -/
theorem policyOp_posDef (hK : K.PosSemidef) (L : Matrix (Fin m) (Fin n) ℝ) :
    (P.policyOp L K).PosDef := by
  have h := P.hQ.add_posSemidef (Matrix.le_iff.mp (P.Q_le_policyOp hK L))
  rwa [add_sub_cancel] at h

/-- `Q ⪯ F(K)` for `K ⪰ 0`. -/
theorem Q_le_riccati (hK : K.PosSemidef) : P.Q ≤ P.riccati K := by
  rw [← P.policyOp_gain_of_posSemidef hK]
  exact P.Q_le_policyOp hK _

/-- `F(K) ≻ 0` for `K ⪰ 0`: the Riccati map sends the positive semidefinite cone into the
positive definite cone (because `Q ≻ 0`). -/
theorem riccati_posDef (hK : K.PosSemidef) : (P.riccati K).PosDef := by
  rw [← P.policyOp_gain_of_posSemidef hK]
  exact P.policyOp_posDef hK _

/-! ### Riccati solutions -/

namespace IsRiccatiSolution

variable {P}

/-- (★) at a symmetric Riccati solution `K* = F(K*)` with `R + BᵀK*B` invertible:
`Q + LᵀRL + A_Lᵀ K* A_L = K* + (L − L*)ᵀ (R + BᵀK*B) (L − L*)`, `L* = L⁺(K*)`
(`definitions/LQ.md`, LQ4, step 4). -/
theorem policyOp_eq (h : P.IsRiccatiSolution K) (hK : K.IsSymm) (hS : IsUnit (P.S K))
    (L : Matrix (Fin m) (Fin n) ℝ) :
    P.policyOp L K = K + (L - P.gain K)ᵀ * P.S K * (L - P.gain K) := by
  rw [P.policyOp_eq_riccati_add hK hS, h]

/-- A symmetric Riccati solution is a fixed point of the Bellman operator of its own lookahead
policy: `K* = Q + L*ᵀRL* + (A + BL*)ᵀ K* (A + BL*)` (DP87 (2.21)). -/
theorem policyOp_gain (h : P.IsRiccatiSolution K) (hK : K.IsSymm) (hS : IsUnit (P.S K)) :
    P.policyOp (P.gain K) K = K := by
  rw [P.policyOp_gain hK hS, h]

/-- A positive semidefinite Riccati solution satisfies `K* ⪯ T_L K*` for every gain `L`. -/
theorem le_policyOp (h : P.IsRiccatiSolution K) (hK : K.PosSemidef)
    (L : Matrix (Fin m) (Fin n) ℝ) : K ≤ P.policyOp L K := by
  have := P.riccati_le_policyOp hK L
  rwa [h] at this

/-- A positive semidefinite Riccati solution is positive definite and dominates `Q`
(because `Q ≻ 0`): `K* = F(K*) ⪰ Q ≻ 0`. -/
theorem posDef (h : P.IsRiccatiSolution K) (hK : K.PosSemidef) : K.PosDef := by
  have := P.riccati_posDef hK
  rwa [h] at this

end IsRiccatiSolution

end Data

end AbstractDP.LQ
