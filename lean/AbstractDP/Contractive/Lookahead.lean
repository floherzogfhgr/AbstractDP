/-
Track T1 — AbstractDP.  Contractive/Lookahead.lean
Result C6: one-step lookahead error bounds; greedy policies for finitely many policies.

Source: ADP3 §2.2 (pp. 61–62): Prop. 2.2.1, eqs. (2.4)–(2.8); §2.3 (p. 67): Prop. 2.3.1.
All results in this file use the contraction assumption only (no monotonicity), as in ADP3.
Statements transcribed from DEFINITIONS.md §2 (C6); not frozen by the PI (DECISIONS.md D-019).
-/
import AbstractDP.Contractive.Bellman

open Filter Topology

namespace AbstractDP

namespace Model

namespace Contractive

variable {X U : Type*} {M : Model X U ℝ} {v : Weight X} {α : ℝ} (hC : M.Contractive v α)

/-- **C6** (ADP3 Prop. 2.2.1, eq. (2.5)): if `μ̄` is a one-step lookahead policy for `J̃`,
i.e. `T_μ̄ J̃ = T J̃`, then `‖J_μ̄ − T J̃‖ ≤ (α/(1−α)) ‖T J̃ − J̃‖`. -/
theorem norm_Jμ_sub_T_le_of_greedy {Jt : WBdd v} {μ : M.Policy}
    (hμ : hC.Tμ μ Jt = hC.T Jt) :
    ‖hC.Jμ μ - hC.T Jt‖ ≤ α / (1 - α) * ‖hC.T Jt - Jt‖ := by
  have h := hC.norm_Jμ_sub_Tμ_le μ Jt
  rwa [hμ] at h

/-- Auxiliary form of `norm_Jμ_sub_Jstar_le_of_approx_greedy`, stated first so that (2.6) can be
derived from it (ADP3 proof of Prop. 2.2.1, p. 62, with the middle term
`‖T_μ J − T J‖ ≤ ε` kept):
`‖J_μ − J*‖ ≤ ‖T_μ J* − J*‖/(1−α)` and
`‖T_μ J* − J*‖ ≤ ‖T_μ J* − T_μ J‖ + ‖T_μ J − T J‖ + ‖T J − T J*‖ ≤ ε + 2α ‖J − J*‖`. -/
private theorem norm_Jμ_sub_Jstar_le_aux {J : WBdd v} {μ : M.Policy} {ε : ℝ}
    (hμ : ‖hC.Tμ μ J - hC.T J‖ ≤ ε) :
    ‖hC.Jμ μ - hC.Jstar‖ ≤ ε / (1 - α) + 2 * α / (1 - α) * ‖J - hC.Jstar‖ := by
  have hpos := hC.one_sub_α_pos
  have h1 := hC.norm_Jμ_sub_le μ hC.Jstar
  have h2 : ‖hC.Tμ μ hC.Jstar - hC.Jstar‖ ≤ ε + 2 * α * ‖J - hC.Jstar‖ := by
    have e : hC.Tμ μ hC.Jstar - hC.Jstar =
        (hC.Tμ μ hC.Jstar - hC.Tμ μ J) + (hC.Tμ μ J - hC.T J) + (hC.T J - hC.T hC.Jstar) := by
      rw [hC.T_Jstar]; abel
    have a1 := hC.norm_Tμ_sub_le μ hC.Jstar J
    rw [norm_sub_rev hC.Jstar J] at a1
    have a2 := hC.norm_T_sub_le J hC.Jstar
    have a3 : ‖(hC.Tμ μ hC.Jstar - hC.Tμ μ J) + (hC.Tμ μ J - hC.T J) + (hC.T J - hC.T hC.Jstar)‖ ≤
        ‖hC.Tμ μ hC.Jstar - hC.Tμ μ J‖ + ‖hC.Tμ μ J - hC.T J‖ + ‖hC.T J - hC.T hC.Jstar‖ :=
      norm_add₃_le
    rw [e]
    linarith
  calc ‖hC.Jμ μ - hC.Jstar‖ ≤ ‖hC.Tμ μ hC.Jstar - hC.Jstar‖ / (1 - α) := h1
    _ ≤ (ε + 2 * α * ‖J - hC.Jstar‖) / (1 - α) := div_le_div_of_nonneg_right h2 hpos.le
    _ = ε / (1 - α) + 2 * α / (1 - α) * ‖J - hC.Jstar‖ := by ring

/-- **C6** (ADP3 Prop. 2.2.1, eq. (2.6)): `‖J_μ̄ − J*‖ ≤ (2α/(1−α)) ‖J̃ − J*‖`.
The bound is attained in ADP3 Example 2.2.1. -/
theorem norm_Jμ_sub_Jstar_le_of_greedy {Jt : WBdd v} {μ : M.Policy}
    (hμ : hC.Tμ μ Jt = hC.T Jt) :
    ‖hC.Jμ μ - hC.Jstar‖ ≤ 2 * α / (1 - α) * ‖Jt - hC.Jstar‖ := by
  have h0 : ‖hC.Tμ μ Jt - hC.T Jt‖ ≤ 0 := by rw [hμ, sub_self, norm_zero]
  have h := hC.norm_Jμ_sub_Jstar_le_aux h0
  rwa [zero_div, zero_add] at h

/-- **C6** (ADP3 Prop. 2.2.1, eq. (2.7)): `‖J_μ̄ − J*‖ ≤ (2/(1−α)) ‖T J̃ − J̃‖`. -/
theorem norm_Jμ_sub_Jstar_le_of_greedy' {Jt : WBdd v} {μ : M.Policy}
    (hμ : hC.Tμ μ Jt = hC.T Jt) :
    ‖hC.Jμ μ - hC.Jstar‖ ≤ 2 / (1 - α) * ‖hC.T Jt - Jt‖ := by
  have hpos := hC.one_sub_α_pos
  have h1 := hC.norm_Jμ_sub_T_le_of_greedy hμ
  have h2 := hC.norm_Jstar_sub_T_le Jt
  rw [norm_sub_rev] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (hC.Jμ μ) (hC.T Jt) hC.Jstar
  have h4 : α / (1 - α) * ‖hC.T Jt - Jt‖ ≤ 1 / (1 - α) * ‖hC.T Jt - Jt‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC.α_lt_one.le hpos.le)
      (norm_nonneg _)
  calc ‖hC.Jμ μ - hC.Jstar‖ ≤ ‖hC.Jμ μ - hC.T Jt‖ + ‖hC.T Jt - hC.Jstar‖ := h3
    _ ≤ 1 / (1 - α) * ‖hC.T Jt - Jt‖ + 1 / (1 - α) * ‖hC.T Jt - Jt‖ := by linarith
    _ = 2 / (1 - α) * ‖hC.T Jt - Jt‖ := by ring

/-- A sharper form of ADP3 eq. (2.7), not stated in the book:
`‖J_μ̄ − J*‖ ≤ (2α/(1−α)) ‖T J̃ − J̃‖`, smaller than the printed bound by the factor `α`.
It follows from (2.5) and the second bound of Prop. 2.1.1(d), `‖J* − T J̃‖ ≤ (α/(1−α)) ‖T J̃ − J̃‖`
(the book's proof instead goes through `J̃`). See ASSUMPTIONS_LOG A-014. -/
theorem norm_Jμ_sub_Jstar_le_of_greedy'' {Jt : WBdd v} {μ : M.Policy}
    (hμ : hC.Tμ μ Jt = hC.T Jt) :
    ‖hC.Jμ μ - hC.Jstar‖ ≤ 2 * α / (1 - α) * ‖hC.T Jt - Jt‖ := by
  have h1 := hC.norm_Jμ_sub_T_le_of_greedy hμ
  have h2 := hC.norm_Jstar_sub_T_le Jt
  rw [norm_sub_rev] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (hC.Jμ μ) (hC.T Jt) hC.Jstar
  calc ‖hC.Jμ μ - hC.Jstar‖ ≤ ‖hC.Jμ μ - hC.T Jt‖ + ‖hC.T Jt - hC.Jstar‖ := h3
    _ ≤ α / (1 - α) * ‖hC.T Jt - Jt‖ + α / (1 - α) * ‖hC.T Jt - Jt‖ := add_le_add h1 h2
    _ = 2 * α / (1 - α) * ‖hC.T Jt - Jt‖ := by ring

/-- (ADP3 proof of Prop. 2.3.2, p. 68–69) The `ε`-greedy version of (2.6): if
`‖T_μ J − T J‖ ≤ ε` then `‖J_μ − J*‖ ≤ ε/(1−α) + (2α/(1−α)) ‖J − J*‖`. -/
theorem norm_Jμ_sub_Jstar_le_of_approx_greedy {J : WBdd v} {μ : M.Policy} {ε : ℝ}
    (hμ : ‖hC.Tμ μ J - hC.T J‖ ≤ ε) :
    ‖hC.Jμ μ - hC.Jstar‖ ≤ ε / (1 - α) + 2 * α / (1 - α) * ‖J - hC.Jstar‖ :=
  hC.norm_Jμ_sub_Jstar_le_aux hμ

/-- (ADP3 Prop. 2.3.1, p. 67; not on the T1 target list.) If the set of policies is finite, then
for every `J ∈ B(X)` there is `k̄` such that every policy that is greedy for `T^k J`, `k ≥ k̄`,
is optimal. -/
theorem exists_forall_greedy_optimal [Finite M.Policy] (J : WBdd v) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ μ : M.Policy,
      hC.Tμ μ (hC.T^[k] J) = hC.T (hC.T^[k] J) → hC.Jμ μ = hC.Jstar := by
  -- `(2α/(1−α)) ‖T^k J − J*‖ → 0`
  have hlim : Tendsto (fun k => 2 * α / (1 - α) * ‖hC.T^[k] J - hC.Jstar‖) atTop (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 (hC.tendsto_iterate_T J)).const_mul
      (2 * α / (1 - α))
    rwa [mul_zero] at h
  -- for each policy, a threshold beyond which "greedy" forces "optimal"
  have hex : ∀ μ : M.Policy, ∃ kμ : ℕ, ∀ k ≥ kμ,
      hC.Tμ μ (hC.T^[k] J) = hC.T (hC.T^[k] J) → hC.Jμ μ = hC.Jstar := by
    intro μ
    by_cases hopt : hC.Jμ μ = hC.Jstar
    · exact ⟨0, fun _ _ _ => hopt⟩
    · have hd : 0 < ‖hC.Jμ μ - hC.Jstar‖ := norm_pos_iff.2 (sub_ne_zero.2 hopt)
      obtain ⟨kμ, hkμ⟩ := eventually_atTop.1 (hlim.eventually_lt_const hd)
      refine ⟨kμ, fun k hk hgr => ?_⟩
      exact absurd (hC.norm_Jμ_sub_Jstar_le_of_greedy hgr) (not_le.2 (hkμ k hk))
  choose kf hkf using hex
  obtain ⟨k₀, hk₀⟩ := Finite.bddAbove_range kf
  exact ⟨k₀, fun k hk μ => hkf μ k ((hk₀ (Set.mem_range_self μ)).trans hk)⟩

end Contractive

end Model

end AbstractDP
