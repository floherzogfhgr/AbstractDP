# T1 Phase 0 — Mathlib Inventory for `AbstractDP`

> Deliverable `MATHLIB_INVENTORY.md` for Track T1 (see `01_ABSTRACT_DP_LEAN.md` §5, P0 step 3) · Checked 2026-12-17 against the Mathlib docs site and Loogle · **Agents must still `#check` every name against the pinned Mathlib version**

Legend: **✔ verified** (name and signature seen in Mathlib docs or Loogle on 2026-12-17) · **≈ inferred** (from a signature, not documented explicitly) · **✘ not found** (searched, absent) · **? unchecked**

---

## 1. Fixed points of contractions → Layer C (C1–C5, C8, C10)

Module: `Mathlib.Topology.MetricSpace.Contracting`

| Name | Content (paraphrased) | Status | Used for |
|---|---|---|---|
| `ContractingWith K f` | K < 1 ∧ `LipschitzWith K f` | ✔ | A-CON |
| `ContractingWith.fixedPoint` | Unique fixed point (nonempty complete metric space) | ✔ | C2, C3 |
| `ContractingWith.fixedPoint_isFixedPt`, `fixedPoint_unique` | Fixed-point property; uniqueness | ✔ | C2, C3 |
| `ContractingWith.tendsto_iterate_fixedPoint` | Iterates converge to the fixed point | ✔ | C3 (VI) |
| `ContractingWith.apriori_dist_iterate_fixedPoint_le` | dist(fⁿx, x*) ≤ dist(x, fx)·Kⁿ/(1−K) | ✔ | C3 rate |
| `ContractingWith.aposteriori_dist_iterate_fixedPoint_le` | dist(fⁿx, x*) ≤ dist(fⁿx, fⁿ⁺¹x)/(1−K) | ✔ | Stopping rules |
| `ContractingWith.dist_fixedPoint_le` | dist(x, x*) ≤ dist(x, fx)/(1−K) | ✔ | **C5 directly** |
| `ContractingWith.dist_le_of_fixedPoint` | Same bound for any fixed point y | ✔ | C5 |
| `ContractingWith.fixedPoint_lipschitz_in_map` | g also K-contracting and within C of f ⇒ dist of fixed points ≤ C/(1−K) | ✔ | **Perturbation bounds → C8/C10 building block** |
| `ContractingWith.dist_fixedPoint_fixedPoint_of_dist_le'` | Same idea, primed version | ✔ | " |
| `ContractingWith.isFixedPt_fixedPoint_iterate` | fⁿ contracting ⇒ its fixed point is fixed for f | ✔ | m-step contraction (optimistic PI, C9) |
| `ContractingWith.restrict`, `efixedPoint'`, `efixedPoint_mem'`, `tendsto_iterate_efixedPoint'`, `edist_efixedPoint_le'` | Versions on complete forward-invariant subsets (`Set.MapsTo f s s`) | ✔ | B(X) as a subset of `X → ℝ` with an extended metric — alternative to building a normed space |
| `ContractingWith.efixedPoint`, `edist_efixedPoint_le`, `apriori_edist_iterate_efixedPoint_le` | EMetric versions | ✔ | Unbounded functions (A-CON with weights) |

**Design note.** The primed `efixedPoint'` family may let Layer C avoid constructing a bespoke normed space. Put the weighted sup *extended* metric on `X → ℝ` and apply contraction on the complete invariant subset B(X). Compare with option D4 (isometry to `lp`) in `DESIGN.md`.

## 2. Sequence spaces → weighted sup-norm B(X)

Module: `Mathlib.Analysis.Normed.Lp.lpSpace`

| Name | Content | Status |
|---|---|---|
| `lp E p`, notation `ℓ^p(ι, E)` | Subtype of `Π i, E i` with `Memℓp f p` | ✔ |
| `Memℓp`, `memℓp_infty`, `Memℓp.bddAbove` | p = ∞ ⇔ bounded norms | ✔ |
| `lp.completeSpace` | Requires `[Fact (1 ≤ p)]` and complete fibres | ✔ signature; **≈ p = ∞ included** (allowed by `1 ≤ ∞`) |
| `lp.norm_eq_ciSup`, `lp.norm_apply_le_norm` | Sup characterization; pointwise bound | ? listed in index, statements not read |
| `lp.inftyNormedRing`, `lp.inftyNormedAlgebra`, `lp.inftyNormedCommRing` | Algebra structure at p = ∞ | ✔ (names) |

## 3. Order-theoretic fixed points → Layer 0 (Sargent–Stachurski) and Layer N (A-I / A-D)

| Name | Module | Content | Status |
|---|---|---|---|
| `fixedPoints.lfp_eq_sSup_iterate` | `Mathlib.Order.FixedPoints.Kleene` | For `f : α →o α` on a complete lattice with `ωScottContinuous f`: `OrderHom.lfp f = ⨆ n, f^[n] ⊥` | ✔ — **Kleene; the core of I1/I3 (VI from J̄ = ⊥)** |
| `OmegaCompletePartialOrder.ωScottContinuous` | `Mathlib.Order.OmegaCompletePartialOrder` | ω-Scott continuity (defined via `UpperScottContinuousOn` on chains) | ✔ |
| `ωScottContinuous_iff_monotone_map_ωSup` | " | ⇔ monotone and preserves ωSup of chains | ✔ — matches "continuity from below" in A-I |
| `ωScottContinuous_iff_map_ωSup_of_orderHom`, `.comp`, `.const`, `.apply₂`, … | " | Closure API | ✔ |
| `OmegaCompletePartialOrder.fixedPoints.iterateChain`, `ωSup_iterate_mem_fixedPoint`, `ωSup_iterate_le_prefixedPoint`, `ωSup_iterate_le_fixedPoint` | " | Kleene in ωCPOs (no complete lattice needed) | ✔ names; statements not read |
| `OrderHom.lfp`, `OrderHom.gfp`, `OrderHom.lfp_induction` | `Mathlib.Order.FixedPoints` | Knaster–Tarski | ✔ (`lfp` in the Kleene signature; `lfp_induction` cited by Bøving–Matheja) |
| `OrderDual` | core | Switch max ↔ min conventions | ✔ (standard) |

**Gap.** Order stability (Sargent–Stachurski: unique fixed point plus "Sv ≤ v ⇒ v̄ ≤ v" and dual), chain-complete/Dedekind-complete poset notions as used in their Thm 5.1–5.5, and Howard/optimistic policy operators are **not in Mathlib**; build them in Layer 0. Check whether Mathlib's `CompletePartialOrder`, `ConditionallyCompletePartialOrder` and ωCPO classes match "countably chain complete"; if not, define them and record the gap in `DESIGN.md`.

## 4. Extended reals for noncontractive / semicontractive layers

| Type | Use | Status |
|---|---|---|
| `EReal` | E(X) = X → [−∞, ∞], complete lattice | ✔ (standard). Caveat: addition is not a group; ⊤ + ⊥ conventions |
| `ENNReal` | Positive-cost models (A-I); used successfully for MDP costs by Bøving–Matheja | ✔ |

## 5. Probability layer (instances IM1–IM3; alignment with Zhang)

Module: `Mathlib.Probability.Kernel.IonescuTulcea.Traj`

| Name | Content | Status |
|---|---|---|
| `ProbabilityTheory.Kernel.traj κ a` | Kernel from trajectories up to time a to full trajectories (Ionescu–Tulcea) | ✔ |
| `trajMeasure μ₀ κ`, `trajFun`, `trajContent`, `partialTraj` | Trajectory measure and its construction | ✔ (names) |
| `map_traj_succ_self`, `eq_traj`, `eq_traj'`, `traj_comp_partialTraj` | One-step law; uniqueness; composition | ✔ |
| `condExp_traj`, `condDistrib_trajMeasure` | Conditional expectations and distributions along trajectories | ✔ |

Kernels take **history-dependent** inputs natively (`Π i ≤ n, X i`), so non-stationary and history-dependent policies π = (μ₀, μ₁, …) fit without extra work (observation in arXiv:2610.01527). Reference paper: *Markov kernels in Mathlib's probability library* (arXiv:2510.04070).

## 6. Matrices → Layer LQ

| Name | Module | Content | Status |
|---|---|---|---|
| `Matrix.PosDef`, `Matrix.PosSemidef` | `Mathlib.LinearAlgebra.Matrix.PosDef` | Definiteness | ✔ |
| `Matrix.PosSemidef.conjTranspose_mul_mul_same` | " | A ⪰ 0 ⇒ Bᴴ A B ⪰ 0 | ✔ — **every Lyapunov/Riccati monotonicity step** |
| `Matrix.PosDef.fromBlocks₁₁` | " | Block matrix [[A, B], [Bᴴ, D]] ⪰ 0 ⇔ D − Bᴴ A⁻¹ B ⪰ 0 (A ≻ 0) | ✔ — **Schur complement for the Riccati map** |
| `Matrix.instPartialOrder` (scoped `MatrixOrder`), `Matrix.instPreOrder` | `Mathlib.Analysis.Matrix.Order` | **Loewner order**: A ≤ B ⇔ (B − A).PosSemidef; needs `open scoped MatrixOrder` | ✔ |
| `Matrix.le_iff`, `Matrix.nonneg_iff_posSemidef` | " | Order ↔ PSD | ✔ |
| `Matrix.instStarOrderedRing` | " | For `RCLike 𝕜` entries | ✔ |
| `Matrix.instOrderClosedTopology` | " | Closed order → limits of monotone K_k sequences | ✔ — **LQ3 (Hewer monotone convergence)** |
| `Matrix.linftyOpNormedRing` | `Mathlib.Analysis.Matrix.Normed` | ℓ∞-operator norm as a `NormedRing` (a `def`; use as local instance) | ✔ |
| Frobenius / L2-operator matrix norms | " | Alternatives | ? (exist in Mathlib to my knowledge; `#check` before use) |
| `summable_geometric_of_norm_lt_one` | `Mathlib.Analysis.SpecificLimits.Normed` | ‖x‖ < 1 ⇒ Σ xⁿ summable in a `NormedRing` with `HasSummableGeomSeries` | ✔ — not directly the Lyapunov series Σ (Aᵀ)ᵏ M Aᵏ; needs a two-sided variant (build) |
| Matrix exponential lemmas: `exp_add_of_commute`, `exp_transpose`, `exp_neg`, `isUnit_exp`, `IsHermitian.exp`, `exp_diagonal`, `BlockTriangular.exp` | `Mathlib.Analysis.Normed.Algebra.MatrixExponential` | Via `NormedSpace.exp` | ✔; **det(exp A) = exp(tr A) is still a TODO; no derivative lemmas on that page** → LQ8 (Kleinman) needs extra work |
| `spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius` | `Mathlib.Analysis.Normed.Algebra.GelfandFormula` | Gelfand formula | ✔ but **ℂ-algebras only** → confirms decision D6: define real Schur stability by Mᵏ → 0 |

**Not found (build in LQ layer):** Schur/Hurwitz stability predicates for real matrices; discrete or continuous Lyapunov equations; Riccati map, DARE or CARE; LQR cost of a linear policy; Hewer/Kleinman iteration. A Lean artefact for Riccati *stability* (a different question) exists (Humpherys; Zenodo 10.5281/zenodo.23287150) and should be inspected.

## 7. Descriptive set theory → Borel feasibility study (P8)

Module: `Mathlib.MeasureTheory.Constructions.Polish.Basic` — 15 declarations on analytic sets (✔):

- `MeasureTheory.AnalyticSet`;
- `MeasurableSet.analyticSet` (Borel ⇒ analytic);
- `MeasurableSet.analyticSet_image` (measurable image of a measurable set is analytic);
- `AnalyticSet.image_of_continuous`, `.iUnion`, `.iInter`, `.preimage`;
- `analyticSet_iff_exists_polishSpace_range`;
- `AnalyticSet.measurableSet_of_compl` (Souslin-type);
- `AnalyticSet.measurablySeparable` (Lusin-type separation).

**✘ Not found in this pass:**
- universally measurable σ-algebra or completion-with-respect-to-all-measures API;
- lower semianalytic functions;
- measurable selection theorems (Kuratowski–Ryll-Nardzewski, Jankov–von Neumann).

These are exactly the Bertsekas–Shreve prerequisites, so the Borel layer would have to build them. Re-check on Zulip ("Is there code for X?") before estimating effort.

## 8. Mapping of T1 theorem IDs to Mathlib support

| T1 IDs | Mathlib support | Remaining work |
|---|---|---|
| C1 | `LipschitzWith` plumbing | Prove \|inf a − inf b\| ≤ sup \|a − b\| for `⨅` over U(x) (small `ForMathlib` lemma) |
| C2, C3, C5 | §1 almost verbatim | Weighted space or `efixedPoint'` setup |
| C4, C6, C7 | Monotonicity + C2/C3 | Genuine DP arguments (moderate) |
| C8, C10 | `fixedPoint_lipschitz_in_map` helps | limsup arguments; error-propagation recursion (moderate) |
| C9 | `isFixedPt_fixedPoint_iterate` | Optimistic PI monotone sandwich (moderate–hard) |
| C11 | — | Explicit finite MDP; exact arithmetic (moderate) |
| Layer 0 (M2 Thm 5.1–5.5) | Kleene, Tarski, ωCPO | Order stability, Howard/OPI operators (moderate) |
| I1–I3, D1–D3 | Kleene `lfp_eq_sSup_iterate`, `OrderHom.lfp/gfp` | Continuity hypotheses ↔ ωScott; compactness for I3 (moderate–hard) |
| SC0–SC4 | Order + limits | All new (hard) |
| LQ0–LQ6 | PosSemidef, Loewner order, Schur complement, closed order topology | Stability, Lyapunov series, Hewer (moderate–hard) |
| P8 Borel | Analytic sets | Universal measurability, selection (very hard) |

## 9. Verification protocol for agents

1. Pin the Mathlib commit in `lake-manifest.json`.
2. For every ✔ row, add an `example` or `#check` to `lean/AbstractDP/Inventory.lean` so CI fails if a name changes.
3. Upgrade **≈** and **?** rows by writing the smallest `example` that exercises the needed form (e.g. `CompleteSpace (lp (fun _ : X => ℝ) ∞)`).
4. Record any renamed or deprecated names in `DECISIONS.md`.

---

## 10. Verification against the pinned Mathlib (added 2026-12-27, Phase P0)

> Pinned: Lean `v4.37.1`, Mathlib tag `v4.37.1` (commit `58f6e1abecd1`). Machine check: `lean/AbstractDP/Inventory.lean`, part of every `lake build`.

**Result.** Every declaration marked ✔, ≈ or ? in §1–§7 above **exists under the stated name** in the pinned Mathlib (139 names checked, including the ones added below). No renaming was needed.

**Correction to §6** (from the literature re-check, verified by compilation): the row "Gelfand formula … ℂ-algebras only → confirms decision D6" is too pessimistic. The pinned Mathlib has a real-valued `gelfandRadius : A → ℝ` for any seminormed ring (module `Mathlib.Analysis.Normed.Algebra.GelfandRadius`), with `tendsto_gelfandRadius`, `norm_pow_le_mul_pow_of_gelfandRadius_lt : gelfandRadius a < r → ∃ C > 0, ∀ n, ‖a ^ n‖ ≤ C * r ^ n` and `Matrix.gelfandRadius_mul_comm`. Also present: `lpBCFₗᵢ : lp (fun _ => E) ∞ ≃ₗᵢ BoundedContinuousFunction α E` for discrete `α`. All five names are in `Inventory.lean`.

**Correction to §3** (Reviewer): the pinned Mathlib has a `CompleteLattice` instance for the interval `Set.Iic a` of a complete lattice but **none for `Set.Ici a`** (`Mathlib/Order/CompleteLatticeIntervals.lean`). `DESIGN.md` D5 is phrased to avoid it.

**For the next Mathlib bump:** on current master the `lp` declarations have moved from `Mathlib.Analysis.Normed.Lp.lpSpace` to `Mathlib.Analysis.Normed.Lp.LittleLp.{Defs,Basic,Complete}` (reported by the Librarian; in the pinned version they are still in `lpSpace`).

**Upgrades of ≈ / ? rows** (each is an `example` in `Inventory.lean`):

| Row | Was | Now |
|---|---|---|
| §2 `lp.completeSpace` at `p = ∞` | ≈ inferred | ✔ `CompleteSpace (lp (fun _ : X => ℝ) ∞)` is found by instance search |
| §2 `lp.norm_eq_ciSup`, `lp.norm_apply_le_norm` | ? | ✔ exist; `lp.norm_eq_ciSup : ‖f‖ = ⨆ i, ‖f i‖` for `f : lp E ∞` |
| §4 `EReal`, `ENNReal` complete lattices | ✔ (standard) | ✔ `CompleteLinearOrder EReal`, `CompleteLinearOrder ℝ≥0∞` by instance search |
| §6 Frobenius / L2-operator matrix norms | ? | ✔ `Matrix.frobeniusNormedAddCommGroup`, `Matrix.frobeniusNormedRing`, `Matrix.instL2OpNormedRing` |
| §6 Loewner order | ✔ | ✔ `Matrix.le_iff : A ≤ B ↔ (B - A).PosSemidef` under `open scoped MatrixOrder`; `OrderClosedTopology` and `StarOrderedRing` instances found for `Matrix (Fin n) (Fin n) ℝ` |
| §3 Kleene | ✔ | ✔ `fixedPoints.lfp_eq_sSup_iterate f hf : OrderHom.lfp f = ⨆ n, f^[n] ⊥` |

**Names added to the inventory** (needed by the design, verified): `ContractingWith.dist_inequality`, `LipschitzWith.of_dist_le_mul`, `AddGroupNorm.toNormedAddCommGroup`, `Function.Injective.addCommGroup`, `Function.Injective.module`, `Metric.complete_of_cauchySeq_tendsto`, `cauchySeq_iff_le_tendsto_0`, `Real.iSup_le`, `Real.iSup_nonneg`, `ciInf_le`, `le_ciInf`, `exists_lt_of_ciInf_lt`, `OrderHom.isLeast_lfp`, `OrderHom.isGreatest_gfp`, `OrderHom.map_lfp`, `OrderHom.lfp_le`, `OrderHom.le_gfp`, `Filter.limsup_le_of_le`, `Matrix.PosDef.isUnit`, `Matrix.PosDef.inv`, `Matrix.PosDef.det_pos`, `Matrix.PosDef.eigenvalues_pos`, `Matrix.PosDef.add_posSemidef`, `Matrix.PosSemidef.add`, `Matrix.PosSemidef.trace_nonneg`, `Matrix.PosSemidef.dotProduct_mulVec_nonneg`, `Matrix.posDef_iff_dotProduct_mulVec`, `Matrix.posSemidef_conjTranspose_mul_self`, `Matrix.PosSemidef.mul_mul_conjTranspose_same`, `Matrix.PosDef.conjTranspose_mul_mul_same`, `Matrix.PosDef.fromBlocks₂₂`, `Matrix.IsHermitian.cfc`, `CFC.sqrt`, `tendsto_pow_atTop_nhds_zero_iff_norm_lt_one`, `tendsto_atTop_ciInf`, `spectralRadius`, `MeasureTheory.NullMeasurableSet`, `MeasureTheory.Measure.completion`, `IsometryEquiv.completeSpace`, `BoundedContinuousFunction`.

**Names tried and NOT found** (do not use):

| Tried | Outcome |
|---|---|
| `assert_exists` (as a command) | Not available in the pinned Mathlib; `Inventory.lean` defines its own `inventory_check` |
| `EReal.instCompleteLinearOrder` | Wrong name; the instance is `instCompleteLinearOrderEReal` (use instance search) |
| `Matrix.PosSemidef.sqrt`, `Matrix.PosDef.posDef_sqrt`, `Matrix.PosSemidef.posSemidef_sqrt` | Not found; matrix square roots go through `CFC.sqrt` / `Matrix.IsHermitian.cfc` |
| `NormedRing.summable_geometric_of_norm_lt_one` | Not found; the root-namespace `summable_geometric_of_norm_lt_one` exists |
| `Matrix.spectrum` | Not found |
| `Antitone.tendsto_atTop_ciInf` | Not found; `tendsto_atTop_ciInf` (root namespace) exists |
| `UniversallyMeasurableSet`, `MeasureTheory.exists_measurable_selection` | Not found — consistent with §7 (no universal measurability or measurable-selection API) |
| `Matrix.SchurStable`-type predicates, discrete Lyapunov / Riccati equations | Not searched exhaustively by name; none appeared among the declarations inspected. See the literature re-check |

**Gotchas met while prototyping.**
1. `DFunLike` has the field `coe_injective` (not `coe_injective'`) in this version.
2. `⨅ u ∈ s, f u` over `ℝ` is not the infimum over `s` (the inner `⨅` over a false proposition is `0`); use `⨅ u : s, f u`.
3. A `Submodule` of `X → ℝ` used as a type inherits the product topology; a normed structure on it creates two different topologies (`DESIGN.md` D4).
4. Section variables that occur only in a proof are not included automatically; use `include hC in`.
5. `positivity` does not see through a bundled weight `v x`; pass `(v.pos x).le` explicitly.
