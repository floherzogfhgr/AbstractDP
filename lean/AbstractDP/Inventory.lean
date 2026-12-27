/-
Track T1 — AbstractDP.  Inventory.lean
Machine check of `MATHLIB_INVENTORY.md` against the pinned Mathlib (tag `v4.37.1`).

Protocol (MATHLIB_INVENTORY.md §9): every Mathlib declaration that the design relies on is
listed here with the local command `inventory_check`, so that the build fails if a name is renamed or removed by a
Mathlib bump. Rows that were only "inferred" or "unchecked" in the inventory are upgraded by the
`example`s at the end.
-/
import Mathlib

open Lean Elab Command in
/-- `inventory_check n` fails (at elaboration time, hence in `lake build`) if the constant `n`
does not exist in the current environment. (Mathlib's own `assert_exists` command is not
available under that name in the pinned version; see DECISIONS.md D-008.) -/
elab "inventory_check " n:ident : command => do
  unless (← getEnv).contains n.getId do
    throwErrorAt n "inventory: constant `{n.getId}` not found in the pinned Mathlib"

-- ## §1 Fixed points of contractions (Layer C)
inventory_check ContractingWith
inventory_check ContractingWith.fixedPoint
inventory_check ContractingWith.fixedPoint_isFixedPt
inventory_check ContractingWith.fixedPoint_unique
inventory_check ContractingWith.tendsto_iterate_fixedPoint
inventory_check ContractingWith.apriori_dist_iterate_fixedPoint_le
inventory_check ContractingWith.aposteriori_dist_iterate_fixedPoint_le
inventory_check ContractingWith.dist_fixedPoint_le
inventory_check ContractingWith.dist_le_of_fixedPoint
inventory_check ContractingWith.fixedPoint_lipschitz_in_map
inventory_check ContractingWith.dist_fixedPoint_fixedPoint_of_dist_le'
inventory_check ContractingWith.isFixedPt_fixedPoint_iterate
inventory_check ContractingWith.restrict
inventory_check ContractingWith.efixedPoint'
inventory_check ContractingWith.efixedPoint_mem'
inventory_check ContractingWith.tendsto_iterate_efixedPoint'
inventory_check ContractingWith.edist_efixedPoint_le'
inventory_check ContractingWith.efixedPoint
inventory_check ContractingWith.edist_efixedPoint_le
inventory_check ContractingWith.apriori_edist_iterate_efixedPoint_le
inventory_check ContractingWith.dist_inequality
inventory_check LipschitzWith.of_dist_le_mul

-- ## §2 Sequence spaces (alternative realization of `B(X)`; not used, see DESIGN.md D4)
inventory_check lp
inventory_check Memℓp
inventory_check memℓp_infty
inventory_check Memℓp.bddAbove
inventory_check lp.completeSpace
inventory_check lp.norm_eq_ciSup
inventory_check lp.norm_apply_le_norm
inventory_check lp.inftyNormedRing
inventory_check lp.inftyNormedAlgebra
inventory_check lp.inftyNormedCommRing
inventory_check BoundedContinuousFunction
inventory_check IsometryEquiv.completeSpace

-- ## §2' What `Contractive/Space.lean` actually uses
inventory_check AddGroupNorm.toNormedAddCommGroup
inventory_check Function.Injective.addCommGroup
inventory_check Function.Injective.module
inventory_check Metric.complete_of_cauchySeq_tendsto
inventory_check cauchySeq_iff_le_tendsto_0
inventory_check Real.iSup_le
inventory_check Real.iSup_nonneg
inventory_check ciInf_le
inventory_check le_ciInf
inventory_check exists_lt_of_ciInf_lt

-- ## §3 Order-theoretic fixed points (Layer N, proposed Layer 0)
inventory_check fixedPoints.lfp_eq_sSup_iterate
inventory_check OmegaCompletePartialOrder.ωScottContinuous
inventory_check OmegaCompletePartialOrder.ωScottContinuous_iff_monotone_map_ωSup
inventory_check OmegaCompletePartialOrder.ωScottContinuous_iff_map_ωSup_of_orderHom
inventory_check OmegaCompletePartialOrder.fixedPoints.iterateChain
inventory_check OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint
inventory_check OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_le_prefixedPoint
inventory_check OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_le_fixedPoint
inventory_check OrderHom.lfp
inventory_check OrderHom.gfp
inventory_check OrderHom.lfp_induction
inventory_check OrderHom.isLeast_lfp
inventory_check OrderHom.isGreatest_gfp
inventory_check OrderHom.map_lfp
inventory_check OrderHom.lfp_le
inventory_check OrderHom.le_gfp

-- ## §4 Extended reals (Layers N, SC)
inventory_check EReal
inventory_check ENNReal
inventory_check Filter.limsup
inventory_check Filter.limsup_le_of_le

-- ## §5 Probability layer (alignment with existing RL formalizations)
inventory_check ProbabilityTheory.Kernel.traj
inventory_check ProbabilityTheory.Kernel.trajMeasure
inventory_check ProbabilityTheory.Kernel.trajFun
inventory_check ProbabilityTheory.Kernel.trajContent
inventory_check ProbabilityTheory.Kernel.partialTraj
inventory_check ProbabilityTheory.Kernel.map_traj_succ_self
inventory_check ProbabilityTheory.Kernel.eq_traj
inventory_check ProbabilityTheory.Kernel.eq_traj'
inventory_check ProbabilityTheory.Kernel.traj_comp_partialTraj
inventory_check ProbabilityTheory.Kernel.condExp_traj
inventory_check ProbabilityTheory.Kernel.condDistrib_trajMeasure

-- ## §6 Matrices (Layer LQ)
inventory_check Matrix.PosDef
inventory_check Matrix.PosSemidef
inventory_check Matrix.PosSemidef.conjTranspose_mul_mul_same
inventory_check Matrix.PosSemidef.mul_mul_conjTranspose_same
inventory_check Matrix.PosDef.conjTranspose_mul_mul_same
inventory_check Matrix.PosDef.fromBlocks₁₁
inventory_check Matrix.PosDef.fromBlocks₂₂
inventory_check Matrix.PosDef.isUnit
inventory_check Matrix.PosDef.inv
inventory_check Matrix.PosDef.det_pos
inventory_check Matrix.PosDef.eigenvalues_pos
inventory_check Matrix.PosDef.add_posSemidef
inventory_check Matrix.PosSemidef.add
inventory_check Matrix.PosSemidef.isHermitian
inventory_check Matrix.PosSemidef.trace_nonneg
inventory_check Matrix.PosSemidef.dotProduct_mulVec_nonneg
inventory_check Matrix.posDef_iff_dotProduct_mulVec
inventory_check Matrix.posSemidef_conjTranspose_mul_self
inventory_check Matrix.instPartialOrder
inventory_check Matrix.instPreOrder
inventory_check Matrix.le_iff
inventory_check Matrix.nonneg_iff_posSemidef
inventory_check Matrix.instStarOrderedRing
inventory_check Matrix.instOrderClosedTopology
inventory_check Matrix.linftyOpNormedRing
inventory_check Matrix.frobeniusNormedAddCommGroup
inventory_check Matrix.frobeniusNormedRing
inventory_check Matrix.instL2OpNormedRing
inventory_check Matrix.nonsing_inv_mul
inventory_check Matrix.mul_nonsing_inv
inventory_check Matrix.IsHermitian.eigenvalues
inventory_check Matrix.IsHermitian.cfc
inventory_check CFC.sqrt
inventory_check summable_geometric_of_norm_lt_one
inventory_check tendsto_pow_atTop_nhds_zero_of_lt_one
inventory_check tendsto_pow_atTop_nhds_zero_iff_norm_lt_one
inventory_check tendsto_atTop_ciInf
inventory_check NormedSpace.exp
inventory_check Matrix.exp_add_of_commute
inventory_check Matrix.exp_transpose
inventory_check Matrix.exp_neg
inventory_check Matrix.isUnit_exp
inventory_check Matrix.IsHermitian.exp
inventory_check Matrix.exp_diagonal
inventory_check Matrix.BlockTriangular.exp
inventory_check spectralRadius
inventory_check gelfandRadius
inventory_check norm_pow_le_mul_pow_of_gelfandRadius_lt
inventory_check tendsto_gelfandRadius
inventory_check Matrix.gelfandRadius_mul_comm
inventory_check lpBCFₗᵢ
inventory_check spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius

-- ## §7 Descriptive set theory (Borel feasibility study, P8)
inventory_check MeasureTheory.AnalyticSet
inventory_check MeasurableSet.analyticSet
inventory_check MeasurableSet.analyticSet_image
inventory_check MeasureTheory.AnalyticSet.image_of_continuous
inventory_check MeasureTheory.AnalyticSet.iUnion
inventory_check MeasureTheory.AnalyticSet.iInter
inventory_check MeasureTheory.AnalyticSet.preimage
inventory_check MeasureTheory.analyticSet_iff_exists_polishSpace_range
inventory_check MeasureTheory.AnalyticSet.measurableSet_of_compl
inventory_check MeasureTheory.AnalyticSet.measurablySeparable
inventory_check MeasureTheory.NullMeasurableSet
inventory_check MeasureTheory.Measure.completion

-- ## Upgrades of "inferred" / "unchecked" inventory rows

section Upgrades

open scoped ENNReal MatrixOrder

/-- Inventory §2, row `lp.completeSpace`: the case `p = ∞` is covered. -/
example (X : Type) : CompleteSpace (lp (fun _ : X => ℝ) ∞) := inferInstance

/-- Inventory §4: `EReal` and `ℝ≥0∞` are complete linear orders. -/
noncomputable example : CompleteLinearOrder EReal := inferInstance
noncomputable example : CompleteLinearOrder ℝ≥0∞ := inferInstance

/-- Inventory §3: Kleene's theorem in the form needed for value iteration from `⊥`. -/
example {α : Type} [CompleteLattice α] (f : α →o α)
    (hf : OmegaCompletePartialOrder.ωScottContinuous f) :
    OrderHom.lfp f = ⨆ n, f^[n] ⊥ :=
  fixedPoints.lfp_eq_sSup_iterate f hf

/-- Inventory §6: the Loewner order on real square matrices (scoped `MatrixOrder`). -/
example (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) : A ≤ B ↔ (B - A).PosSemidef := Matrix.le_iff

/-- Inventory §6: the Loewner order is closed, so monotone limits stay ordered (LQ3). -/
example (n : ℕ) : OrderClosedTopology (Matrix (Fin n) (Fin n) ℝ) := inferInstance

example (n : ℕ) : StarOrderedRing (Matrix (Fin n) (Fin n) ℝ) := inferInstance

/-- Inventory §6: inverse of a positive definite matrix. -/
example (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (h : A.PosDef) : A⁻¹.PosDef := h.inv

/-- Inventory §6: congruence preserves positive semidefiniteness (every Lyapunov/Riccati step). -/
example (n m : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef)
    (B : Matrix (Fin n) (Fin m) ℝ) : (B.conjTranspose * K * B).PosSemidef :=
  hK.conjTranspose_mul_mul_same B

/-- Inventory §1: the a-posteriori bound that gives C5 directly. -/
example {E : Type} [MetricSpace E] [Nonempty E] [CompleteSpace E] {K : NNReal} {f : E → E}
    (hf : ContractingWith K f) (x : E) :
    dist x (ContractingWith.fixedPoint f hf) ≤ dist x (f x) / (1 - K) :=
  hf.dist_fixedPoint_le x

/-- A real-valued spectral-radius substitute exists for matrices (LQ0 stretch goal): geometric
decay of powers from `gelfandRadius a < r`. -/
example {A : Type} [SeminormedRing A] (a : A) {r : ℝ} (h : gelfandRadius a < r) :
    ∃ C > 0, ∀ n : ℕ, ‖a ^ n‖ ≤ C * r ^ n :=
  norm_pow_le_mul_pow_of_gelfandRadius_lt a h

/-- DESIGN.md D5: the interval `Set.Iic J̄` of a complete lattice is a complete lattice. (The
pinned Mathlib has no such instance for `Set.Ici J̄`; found by the P0 Reviewer.) -/
noncomputable example (X : Type) (Jbar : X → EReal) : CompleteLattice (Set.Iic Jbar) :=
  inferInstance

end Upgrades
