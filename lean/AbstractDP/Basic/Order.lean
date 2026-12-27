/-
Track T1 — AbstractDP.  Basic/Order.lean
Order-theoretic consequences of the monotonicity assumption: `T ≤ T_μ`, `T = inf_μ T_μ`,
monotonicity of `T_μ`, `T`, their iterates and the compositions `T_{μ₀} ⋯ T_{μ_{N-1}}`,
bundled order homomorphisms, the cost function `J_μ` of a stationary policy, and the
monotone-limit description of `J_π`, `J_μ`.

Nothing in this file uses a topology, a contraction assumption, or extended-real arithmetic:
the value type `V` is a preorder (for statements about `T_μ` only) or a complete lattice
(for statements about `T`, `J_π`, `J_μ`, `J*`). `V = EReal` (ADP3 Chapters 3–4) is an instance.

Source: D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd ed., Athena Scientific 2022
("ADP3"), §1.2.2 (p. 7), §2.1 (p. 55, p. 58), §3.2 (p. 143), §4.3 (p. 242),
§4.3.1 (pp. 249–251: the comparison halves of Props. 4.3.4, 4.3.6, 4.3.7).
-/
import AbstractDP.Basic.Model
import Mathlib.Order.Iterate
import Mathlib.Order.Hom.Basic
import Mathlib.Order.CompleteLattice.Lemmas

namespace AbstractDP

universe u v w

/-! ### Two order-theoretic facts about `limsup` along `ℕ`

These are stated for an arbitrary complete lattice and do not use a topology. They are
candidates for `AbstractDP/ForMathlib`. -/

section Limsup

variable {V : Type w} [CompleteLattice V]

/-- In a complete lattice the `limsup` of a nondecreasing sequence is its supremum.
(ADP3 App. A.2, p. 380: a monotonically nondecreasing sequence "always has a (pointwise) limit
within `E(X)`"; in a complete lattice that limit is the supremum.) -/
theorem limsup_eq_iSup_of_monotone {a : ℕ → V} (h : Monotone a) :
    Filter.limsup a Filter.atTop = ⨆ n, a n := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat']
  simp only [h.iSup_nat_add, iInf_const]

/-- In a complete lattice the `limsup` of a nonincreasing sequence is its infimum.
(ADP3 App. A.2, p. 380.) -/
theorem limsup_eq_iInf_of_antitone {a : ℕ → V} (h : Antitone a) :
    Filter.limsup a Filter.atTop = ⨅ n, a n := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat']
  refine iInf_congr fun n => le_antisymm (iSup_le fun i => h (Nat.le_add_left n i)) ?_
  exact le_iSup_of_le 0 (by simp)

/-- A lower bound of all terms of a sequence is a lower bound of its `limsup`. -/
theorem le_limsup_of_forall_le {a : ℕ → V} {c : V} (h : ∀ n, c ≤ a n) :
    c ≤ Filter.limsup a Filter.atTop :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall h)

/-- An upper bound of all terms of a sequence is an upper bound of its `limsup`. -/
theorem limsup_le_of_forall_le {a : ℕ → V} {c : V} (h : ∀ n, a n ≤ c) :
    Filter.limsup a Filter.atTop ≤ c :=
  Filter.limsup_le_of_le (h := Filter.Eventually.of_forall h)

end Limsup

namespace Model

variable {X : Type u} {U : Type v} {V : Type w}

/-! ### The tail of a policy and the outer recursion for `T_{μ₀} ⋯ T_{μ_{N-1}}` -/

section Tail

variable (M : Model X U V)

/-- The tail `π₁ = {μ₁, μ₂, …}` of a policy `π = {μ₀, μ₁, …}` (ADP3 p. 247; Exercise 3.1,
p. 222). -/
def tail (π : M.NSPolicy) : M.NSPolicy := fun k => π (k + 1)

/-- The `k`-th member of the tail `π₁` is `μ_{k+1}` (ADP3 p. 222, p. 247). -/
@[simp] theorem tail_apply (π : M.NSPolicy) (k : ℕ) : M.tail π k = π (k + 1) := rfl

/-- The tail of a stationary policy is the same stationary policy. -/
@[simp] theorem tail_stationary (μ : M.Policy) : M.tail (M.stationary μ) = M.stationary μ := rfl

/-- Outer recursion: `T_{μ₀} ⋯ T_{μ_N} J = T_{μ₀} (T_{μ₁} ⋯ T_{μ_N} J)` (ADP3 p. 58:
"`T_{μ₀} ⋯ T_{μ_k} J = T_{μ₀}(T_{μ₁} ⋯ (T_{μ_{k-1}}(T_{μ_k} J)) ⋯)`"). `Model.Tπ` is defined by
the inner recursion `Tπ_succ`. -/
theorem Tπ_succ' (π : M.NSPolicy) (N : ℕ) (J : X → V) :
    M.Tπ π (N + 1) J = M.Tμ (π 0) (M.Tπ (M.tail π) N J) := by
  induction N generalizing J with
  | zero => rfl
  | succ N ih =>
    calc M.Tπ π (N + 1 + 1) J = M.Tπ π (N + 1) (M.Tμ (π (N + 1)) J) := rfl
      _ = M.Tμ (π 0) (M.Tπ (M.tail π) N (M.Tμ (π (N + 1)) J)) := ih _
      _ = M.Tμ (π 0) (M.Tπ (M.tail π) (N + 1) J) := rfl

end Tail

/-! ### Monotonicity of `T_μ` and of `T_{μ₀} ⋯ T_{μ_{N-1}}` (value type: a preorder) -/

section Preorder

variable [Preorder V] {M : Model X U V}

/-- Under the monotonicity assumption, `T_μ` is a monotone map on functions:
`J ≤ J' ⇒ T_μ J ≤ T_μ J'` (ADP3 p. 7; Assumption 1.2.1 = 2.1.1 = 3.2.1 = 4.1.1). -/
theorem Monotone.monotone_Tμ (hM : M.Monotone) (μ : M.Policy) : _root_.Monotone (M.Tμ μ) :=
  fun _ _ h => hM.Tμ_mono μ h

/-- `J ≤ J' ⇒ T_μ^k J ≤ T_μ^k J'` (ADP3 p. 55; p. 143). -/
theorem Monotone.iterate_Tμ_mono (hM : M.Monotone) (μ : M.Policy) (k : ℕ) {J J' : X → V}
    (h : J ≤ J') : (M.Tμ μ)^[k] J ≤ (M.Tμ μ)^[k] J' :=
  (hM.monotone_Tμ μ).iterate k h

/-- If `J ≤ T_μ J` then the sequence `k ↦ T_μ^k J` is nondecreasing.
(The `T_μ`-analogue of the second implication on ADP3 p. 55 / p. 143, with the hypothesis on
`T_μ` instead of `T`; for the book's form see `Monotone.iterate_Tμ_le_succ_of_le_T`.) -/
theorem Monotone.monotone_iterate_Tμ_of_le (hM : M.Monotone) (μ : M.Policy) {J : X → V}
    (h : J ≤ M.Tμ μ J) : _root_.Monotone fun k => (M.Tμ μ)^[k] J :=
  (hM.monotone_Tμ μ).monotone_iterate_of_le_map h

/-- `J ≤ T_μ J ⇒ T_μ^k J ≤ T_μ^{k+1} J` (cf. ADP3 p. 55, p. 143). -/
theorem Monotone.iterate_Tμ_le_succ (hM : M.Monotone) (μ : M.Policy) {J : X → V}
    (h : J ≤ M.Tμ μ J) (k : ℕ) : (M.Tμ μ)^[k] J ≤ (M.Tμ μ)^[k + 1] J :=
  hM.monotone_iterate_Tμ_of_le μ h (Nat.le_succ k)

/-- If `T_μ J ≤ J` then the sequence `k ↦ T_μ^k J` is nonincreasing
(dual of `Monotone.monotone_iterate_Tμ_of_le`). -/
theorem Monotone.antitone_iterate_Tμ_of_le (hM : M.Monotone) (μ : M.Policy) {J : X → V}
    (h : M.Tμ μ J ≤ J) : Antitone fun k => (M.Tμ μ)^[k] J :=
  (hM.monotone_Tμ μ).antitone_iterate_of_map_le h

/-- `T_μ J ≤ J ⇒ T_μ^{k+1} J ≤ T_μ^k J` (dual of `Monotone.iterate_Tμ_le_succ`). -/
theorem Monotone.iterate_Tμ_succ_le (hM : M.Monotone) (μ : M.Policy) {J : X → V}
    (h : M.Tμ μ J ≤ J) (k : ℕ) : (M.Tμ μ)^[k + 1] J ≤ (M.Tμ μ)^[k] J :=
  hM.antitone_iterate_Tμ_of_le μ h (Nat.le_succ k)

/-- Under monotonicity the composition `T_{μ₀} ⋯ T_{μ_{N-1}}` is a monotone map
(ADP3 p. 6, p. 58). -/
theorem Monotone.monotone_Tπ (hM : M.Monotone) (π : M.NSPolicy) (N : ℕ) :
    _root_.Monotone (M.Tπ π N) := by
  induction N with
  | zero => exact fun _ _ h => h
  | succ N ih => exact fun _ _ h => ih (hM.Tμ_mono (π N) h)

/-- `J ≤ J' ⇒ T_{μ₀} ⋯ T_{μ_{N-1}} J ≤ T_{μ₀} ⋯ T_{μ_{N-1}} J'`. -/
theorem Monotone.Tπ_mono (hM : M.Monotone) (π : M.NSPolicy) (N : ℕ) {J J' : X → V}
    (h : J ≤ J') : M.Tπ π N J ≤ M.Tπ π N J' :=
  hM.monotone_Tπ π N h

/-- If `J ≤ T_μ J` for every policy `μ`, then
`T_{μ₀} ⋯ T_{μ_{N-1}} J ≤ T_{μ₀} ⋯ T_{μ_N} J` (ADP3 p. 242, the chain displayed under
Assumption I, for a general `J` in place of `J̄`). -/
theorem Monotone.Tπ_le_succ (hM : M.Monotone) (π : M.NSPolicy) {J : X → V}
    (h : ∀ μ : M.Policy, J ≤ M.Tμ μ J) (N : ℕ) : M.Tπ π N J ≤ M.Tπ π (N + 1) J :=
  hM.Tπ_mono π N (h (π N))

/-- If `J ≤ T_μ J` for every policy `μ`, then `N ↦ T_{μ₀} ⋯ T_{μ_{N-1}} J` is nondecreasing
(ADP3 p. 242). -/
theorem Monotone.monotone_Tπ_of_le (hM : M.Monotone) (π : M.NSPolicy) {J : X → V}
    (h : ∀ μ : M.Policy, J ≤ M.Tμ μ J) : _root_.Monotone fun N => M.Tπ π N J :=
  monotone_nat_of_le_succ (hM.Tπ_le_succ π h)

/-- If `T_μ J ≤ J` for every policy `μ`, then
`T_{μ₀} ⋯ T_{μ_N} J ≤ T_{μ₀} ⋯ T_{μ_{N-1}} J` (ADP3 p. 242, the chain displayed under
Assumption D, for a general `J` in place of `J̄`). -/
theorem Monotone.Tπ_succ_le (hM : M.Monotone) (π : M.NSPolicy) {J : X → V}
    (h : ∀ μ : M.Policy, M.Tμ μ J ≤ J) (N : ℕ) : M.Tπ π (N + 1) J ≤ M.Tπ π N J :=
  hM.Tπ_mono π N (h (π N))

/-- If `T_μ J ≤ J` for every policy `μ`, then `N ↦ T_{μ₀} ⋯ T_{μ_{N-1}} J` is nonincreasing
(ADP3 p. 242). -/
theorem Monotone.antitone_Tπ_of_le (hM : M.Monotone) (π : M.NSPolicy) {J : X → V}
    (h : ∀ μ : M.Policy, M.Tμ μ J ≤ J) : Antitone fun N => M.Tπ π N J :=
  antitone_nat_of_succ_le (hM.Tπ_succ_le π h)

variable (M) in
/-- `T_μ` bundled as an order homomorphism of `X → V` (pointwise order), available under the
monotonicity assumption (ADP3 p. 7). Intended for use with `OrderHom.lfp` / `OrderHom.gfp`
when `V` is a complete lattice. -/
def TμHom (hM : M.Monotone) (μ : M.Policy) : (X → V) →o (X → V) :=
  ⟨M.Tμ μ, hM.monotone_Tμ μ⟩

/-- The underlying function of `TμHom` is `T_μ` (ADP3 p. 5). -/
@[simp] theorem coe_TμHom (hM : M.Monotone) (μ : M.Policy) : ⇑(M.TμHom hM μ) = M.Tμ μ := rfl

/-- `TμHom` applied to `J` is `T_μ J` (ADP3 p. 5). -/
theorem TμHom_apply (hM : M.Monotone) (μ : M.Policy) (J : X → V) :
    M.TμHom hM μ J = M.Tμ μ J := rfl

end Preorder

/-! ### The mapping `T` (value type: a complete lattice) -/

section CompleteLattice

variable [CompleteLattice V] (M : Model X U V)

/-- `(T J)(x) ≤ H(x, u, J)` for every admissible control `u ∈ U(x)` (ADP3 p. 5, definition of
`T` as an infimum). -/
theorem T_le_H (J : X → V) {x : X} {u : U} (hu : u ∈ M.ctrl x) : M.T J x ≤ M.H x u J :=
  iInf_le (fun u : M.ctrl x => M.H x u J) ⟨u, hu⟩

/-- `T J ≤ T_μ J` for every policy `μ` (ADP3 p. 7; used e.g. on p. 57, p. 58, p. 147). -/
theorem T_le_Tμ (μ : M.Policy) (J : X → V) : M.T J ≤ M.Tμ μ J :=
  fun x => M.T_le_H J (μ.mem x)

/-- A lower bound of `H(x, u, J)` over all `u ∈ U(x)` is a lower bound of `(T J)(x)`
(ADP3 p. 5, definition of `T` as an infimum). -/
theorem le_T {J : X → V} {x : X} {c : V} (h : ∀ u ∈ M.ctrl x, c ≤ M.H x u J) : c ≤ M.T J x :=
  le_iInf fun u => h u u.2

/-- `c ≤ (T J)(x)` iff `c ≤ H(x, u, J)` for all `u ∈ U(x)`. -/
theorem le_T_iff {J : X → V} {x : X} {c : V} :
    c ≤ M.T J x ↔ ∀ u ∈ M.ctrl x, c ≤ M.H x u J :=
  ⟨fun h _ hu => h.trans (M.T_le_H J hu), M.le_T⟩

/-- "Infimum over `u` is equivalent to infimum over `μ`":
`(T J)(x) = inf_{μ ∈ 𝓜} (T_μ J)(x)` (ADP3 p. 7). Uses that `𝓜` is the Cartesian product of
the sets `U(x)` (`Model.exists_policy_apply_eq`, axiom of choice). -/
theorem T_apply_eq_iInf_Tμ (J : X → V) (x : X) : M.T J x = ⨅ μ : M.Policy, M.Tμ μ J x := by
  refine le_antisymm (le_iInf fun μ => M.T_le_Tμ μ J x) (M.le_T fun u hu => ?_)
  obtain ⟨μ, rfl⟩ := M.exists_policy_apply_eq hu
  exact iInf_le (fun μ : M.Policy => M.Tμ μ J x) μ

/-- `T J = inf_{μ ∈ 𝓜} T_μ J`, the infimum being pointwise (ADP3 p. 7: "We will be writing
this relation as `TJ = inf_{μ∈𝓜} T_μ J`"). -/
theorem T_eq_iInf_Tμ (J : X → V) : M.T J = ⨅ μ : M.Policy, M.Tμ μ J := by
  funext x
  rw [iInf_apply]
  exact M.T_apply_eq_iInf_Tμ J x

variable {M}

/-- Under the monotonicity assumption, `J ≤ J' ⇒ T J ≤ T J'` (ADP3 p. 7). -/
theorem Monotone.T_mono (hM : M.Monotone) {J J' : X → V} (h : J ≤ J') : M.T J ≤ M.T J' :=
  fun x => M.le_T fun u hu => (M.T_le_H J hu).trans (hM h x u hu)

/-- Under the monotonicity assumption, `T` is a monotone map on functions (ADP3 p. 7). -/
theorem Monotone.monotone_T (hM : M.Monotone) : _root_.Monotone M.T :=
  fun _ _ h => hM.T_mono h

/-- `J ≤ J' ⇒ T^k J ≤ T^k J'` (ADP3 p. 55; p. 143). -/
theorem Monotone.iterate_T_mono (hM : M.Monotone) (k : ℕ) {J J' : X → V} (h : J ≤ J') :
    M.T^[k] J ≤ M.T^[k] J' :=
  hM.monotone_T.iterate k h

/-- If `J ≤ T J` then the value-iteration sequence `k ↦ T^k J` is nondecreasing
(ADP3 p. 55; p. 143). -/
theorem Monotone.monotone_iterate_T_of_le (hM : M.Monotone) {J : X → V} (h : J ≤ M.T J) :
    _root_.Monotone fun k => M.T^[k] J :=
  hM.monotone_T.monotone_iterate_of_le_map h

/-- `J ≤ T J ⇒ T^k J ≤ T^{k+1} J` (ADP3 p. 55; p. 143). -/
theorem Monotone.iterate_T_le_succ (hM : M.Monotone) {J : X → V} (h : J ≤ M.T J) (k : ℕ) :
    M.T^[k] J ≤ M.T^[k + 1] J :=
  hM.monotone_iterate_T_of_le h (Nat.le_succ k)

/-- `J ≤ T J ⇒ T_μ^k J ≤ T_μ^{k+1} J` for every policy `μ` (ADP3 p. 55; p. 143), because
`T J ≤ T_μ J`. -/
theorem Monotone.iterate_Tμ_le_succ_of_le_T (hM : M.Monotone) (μ : M.Policy) {J : X → V}
    (h : J ≤ M.T J) (k : ℕ) : (M.Tμ μ)^[k] J ≤ (M.Tμ μ)^[k + 1] J :=
  hM.iterate_Tμ_le_succ μ (h.trans (M.T_le_Tμ μ J)) k

/-- If `T J ≤ J` then the value-iteration sequence `k ↦ T^k J` is nonincreasing
(dual of `Monotone.monotone_iterate_T_of_le`). -/
theorem Monotone.antitone_iterate_T_of_le (hM : M.Monotone) {J : X → V} (h : M.T J ≤ J) :
    Antitone fun k => M.T^[k] J :=
  hM.monotone_T.antitone_iterate_of_map_le h

/-- `T J ≤ J ⇒ T^{k+1} J ≤ T^k J` (dual of `Monotone.iterate_T_le_succ`). -/
theorem Monotone.iterate_T_succ_le (hM : M.Monotone) {J : X → V} (h : M.T J ≤ J) (k : ℕ) :
    M.T^[k + 1] J ≤ M.T^[k] J :=
  hM.antitone_iterate_T_of_le h (Nat.le_succ k)

/-- `T^N J ≤ T_{μ₀} ⋯ T_{μ_{N-1}} J` for every policy `π = {μ₀, μ₁, …}`
(ADP3 p. 58: "`T_{μ₀} T_{μ₁} ⋯ T_{μ_k} J̄ ≥ T^{k+1} J̄`"; also eq. (4.4), p. 235). -/
theorem Monotone.iterate_T_le_Tπ (hM : M.Monotone) (π : M.NSPolicy) (N : ℕ) (J : X → V) :
    M.T^[N] J ≤ M.Tπ π N J := by
  induction N generalizing J with
  | zero => exact le_rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply, Tπ_succ]
    exact (hM.iterate_T_mono N (M.T_le_Tμ (π N) J)).trans (ih _)

/-- `T^k J ≤ T_μ^k J` for every policy `μ` (ADP3 p. 148: "`T^k J̃ ≤ T_μ^k J̃`", proof of
Prop. 3.2.1(b); p. 164: "`J ≤ T^k J ≤ T_μ^k J`", proof of Prop. 3.2.9). -/
theorem Monotone.iterate_T_le_iterate_Tμ (hM : M.Monotone) (μ : M.Policy) (k : ℕ)
    (J : X → V) : M.T^[k] J ≤ (M.Tμ μ)^[k] J := by
  rw [← M.Tπ_stationary μ k J]
  exact hM.iterate_T_le_Tπ (M.stationary μ) k J

variable (M) in
/-- `T` bundled as an order homomorphism of the complete lattice `X → V` (pointwise order),
available under the monotonicity assumption (ADP3 p. 7). Intended for use with
`OrderHom.lfp` / `OrderHom.gfp`. -/
def THom (hM : M.Monotone) : (X → V) →o (X → V) :=
  ⟨M.T, hM.monotone_T⟩

/-- The underlying function of `THom` is `T` (ADP3 p. 5). -/
@[simp] theorem coe_THom (hM : M.Monotone) : ⇑(M.THom hM) = M.T := rfl

/-- `THom` applied to `J` is `T J` (ADP3 p. 5). -/
theorem THom_apply (hM : M.Monotone) (J : X → V) : M.THom hM J = M.T J := rfl

/-! ### Cost functions `J_π`, `J_μ`, `J*` (value type: a complete lattice) -/

variable (M)

/-- The cost function of a stationary policy,
`J_μ(x) = limsup_{k→∞} (T_μ^k J̄)(x)` (ADP3 p. 143, the display following Definition 3.2.1;
§4.1, p. 234: "For a stationary policy `π = {μ, μ, …}` we also write `J_π` as `J_μ`").
It is the cost `J_π` of `π = {μ, μ, …}`: see `Jμ_eq_Jπ_stationary`. -/
noncomputable def Jμ (Jbar : X → V) (μ : M.Policy) : X → V :=
  fun x => Filter.limsup (fun k => (M.Tμ μ)^[k] Jbar x) Filter.atTop

/-- Unfolding of `J_μ(x) = limsup_{k→∞} (T_μ^k J̄)(x)` (ADP3 p. 143). -/
theorem Jμ_apply (Jbar : X → V) (μ : M.Policy) (x : X) :
    M.Jμ Jbar μ x = Filter.limsup (fun k => (M.Tμ μ)^[k] Jbar x) Filter.atTop := rfl

/-- `J_μ = J_π` for the stationary policy `π = {μ, μ, …}` (ADP3 p. 143; p. 234). -/
theorem Jμ_eq_Jπ_stationary (Jbar : X → V) (μ : M.Policy) :
    M.Jμ Jbar μ = M.Jπ Jbar (M.stationary μ) := by
  funext x
  simp only [Jμ, Jπ, Tπ_stationary]

/-- The index convention of the book: from Chapter 2 on, ADP3 writes
`J_π(x) = limsup_{k→∞} (T_{μ₀} ⋯ T_{μ_k} J̄)(x)` (p. 58; Definition 3.2.1, p. 143; p. 234),
composing `k + 1` maps, whereas `Model.Jπ` composes `N` maps (as ADP3 does on p. 6). The two
`limsup`s agree. -/
theorem Jπ_apply_eq_limsup_succ (Jbar : X → V) (π : M.NSPolicy) (x : X) :
    M.Jπ Jbar π x = Filter.limsup (fun k => M.Tπ π (k + 1) Jbar x) Filter.atTop :=
  (Filter.limsup_nat_add (fun N => M.Tπ π N Jbar x) 1).symm

/-- `J* ≤ J_π` for every policy `π` (ADP3 p. 6: `J*` is the infimum over `π ∈ Π`). -/
theorem Jopt_le_Jπ (Jbar : X → V) (π : M.NSPolicy) : M.Jopt Jbar ≤ M.Jπ Jbar π :=
  fun x => iInf_le (fun π : M.NSPolicy => M.Jπ Jbar π x) π

/-- `J* ≤ J_μ` for every stationary policy `μ` (stationary policies are policies; ADP3 p. 6,
p. 58). -/
theorem Jopt_le_Jμ (Jbar : X → V) (μ : M.Policy) : M.Jopt Jbar ≤ M.Jμ Jbar μ := by
  rw [Jμ_eq_Jπ_stationary]
  exact M.Jopt_le_Jπ Jbar _

/-- A lower bound of all `J_π` is a lower bound of `J*` (ADP3 p. 6). -/
theorem le_Jopt {Jbar J : X → V} (h : ∀ π : M.NSPolicy, J ≤ M.Jπ Jbar π) : J ≤ M.Jopt Jbar :=
  fun x => le_iInf fun π => h π x

/-- If `N ↦ T_{μ₀} ⋯ T_{μ_{N-1}} J̄` is nondecreasing, then `J_π` is its pointwise supremum,
i.e. the `limsup` in the definition of `J_π` is a monotone limit (ADP3 p. 242). -/
theorem Jπ_eq_iSup_of_monotone {Jbar : X → V} {π : M.NSPolicy}
    (h : _root_.Monotone fun N => M.Tπ π N Jbar) : M.Jπ Jbar π = ⨆ N, M.Tπ π N Jbar := by
  funext x
  rw [iSup_apply]
  exact limsup_eq_iSup_of_monotone fun _ _ hab => h hab x

/-- If `N ↦ T_{μ₀} ⋯ T_{μ_{N-1}} J̄` is nonincreasing, then `J_π` is its pointwise infimum
(ADP3 p. 242). -/
theorem Jπ_eq_iInf_of_antitone {Jbar : X → V} {π : M.NSPolicy}
    (h : Antitone fun N => M.Tπ π N Jbar) : M.Jπ Jbar π = ⨅ N, M.Tπ π N Jbar := by
  funext x
  rw [iInf_apply]
  exact limsup_eq_iInf_of_antitone fun _ _ hab => h hab x

/-- If `k ↦ T_μ^k J̄` is nondecreasing, then `J_μ` is its pointwise supremum (ADP3 p. 242). -/
theorem Jμ_eq_iSup_of_monotone {Jbar : X → V} {μ : M.Policy}
    (h : _root_.Monotone fun k => (M.Tμ μ)^[k] Jbar) :
    M.Jμ Jbar μ = ⨆ k, (M.Tμ μ)^[k] Jbar := by
  funext x
  rw [iSup_apply]
  exact limsup_eq_iSup_of_monotone fun _ _ hab => h hab x

/-- If `k ↦ T_μ^k J̄` is nonincreasing, then `J_μ` is its pointwise infimum (ADP3 p. 242). -/
theorem Jμ_eq_iInf_of_antitone {Jbar : X → V} {μ : M.Policy}
    (h : Antitone fun k => (M.Tμ μ)^[k] Jbar) :
    M.Jμ Jbar μ = ⨅ k, (M.Tμ μ)^[k] Jbar := by
  funext x
  rw [iInf_apply]
  exact limsup_eq_iInf_of_antitone fun _ _ hab => h hab x

variable {M}

/-- If `J̄ ≤ T_μ J̄` for all `μ` (part (a) of Assumption I without the condition `J̄ > -∞`),
then under monotonicity `J_π = sup_N T_{μ₀} ⋯ T_{μ_{N-1}} J̄` for every `π` (ADP3 p. 242). -/
theorem Monotone.Jπ_eq_iSup (hM : M.Monotone) {Jbar : X → V}
    (h : ∀ μ : M.Policy, Jbar ≤ M.Tμ μ Jbar) (π : M.NSPolicy) :
    M.Jπ Jbar π = ⨆ N, M.Tπ π N Jbar :=
  M.Jπ_eq_iSup_of_monotone (hM.monotone_Tπ_of_le π h)

/-- If `T_μ J̄ ≤ J̄` for all `μ` (part (a) of Assumption D), then under monotonicity
`J_π = inf_N T_{μ₀} ⋯ T_{μ_{N-1}} J̄` for every `π` (ADP3 p. 242). -/
theorem Monotone.Jπ_eq_iInf (hM : M.Monotone) {Jbar : X → V}
    (h : ∀ μ : M.Policy, M.Tμ μ Jbar ≤ Jbar) (π : M.NSPolicy) :
    M.Jπ Jbar π = ⨅ N, M.Tπ π N Jbar :=
  M.Jπ_eq_iInf_of_antitone (hM.antitone_Tπ_of_le π h)

/-- If `J̄ ≤ T_μ J̄`, then under monotonicity `J_μ = sup_k T_μ^k J̄` (ADP3 p. 242, p. 243:
"`T_μ^k J̄ ↑ J_μ`"). -/
theorem Monotone.Jμ_eq_iSup (hM : M.Monotone) {Jbar : X → V} {μ : M.Policy}
    (h : Jbar ≤ M.Tμ μ Jbar) : M.Jμ Jbar μ = ⨆ k, (M.Tμ μ)^[k] Jbar :=
  M.Jμ_eq_iSup_of_monotone (hM.monotone_iterate_Tμ_of_le μ h)

/-- If `T_μ J̄ ≤ J̄`, then under monotonicity `J_μ = inf_k T_μ^k J̄` (ADP3 p. 242). -/
theorem Monotone.Jμ_eq_iInf (hM : M.Monotone) {Jbar : X → V} {μ : M.Policy}
    (h : M.Tμ μ Jbar ≤ Jbar) : M.Jμ Jbar μ = ⨅ k, (M.Tμ μ)^[k] Jbar :=
  M.Jμ_eq_iInf_of_antitone (hM.antitone_iterate_Tμ_of_le μ h)

/-- If `J' ≤ J̄` and `J' ≤ T J'`, then `J' ≤ J_π` for every policy `π`. This is the chain
`J_π ≥ lim_N T^N J' ≥ J'` in the proof of ADP3 Prop. 4.3.6 (p. 250); it uses only the
monotonicity assumption. -/
theorem Monotone.le_Jπ_of_le_T (hM : M.Monotone) {Jbar J' : X → V} (h₁ : J' ≤ Jbar)
    (h₂ : J' ≤ M.T J') (π : M.NSPolicy) : J' ≤ M.Jπ Jbar π := fun x =>
  le_limsup_of_forall_le fun N =>
    calc J' x ≤ (M.T^[N] J') x := hM.monotone_iterate_T_of_le h₂ (Nat.zero_le N) x
      _ ≤ (M.T^[N] Jbar) x := hM.iterate_T_mono N h₁ x
      _ ≤ M.Tπ π N Jbar x := hM.iterate_T_le_Tπ π N Jbar x

/-- **Comparison half of ADP3 Prop. 4.3.6** (p. 250): if `J' ≤ J̄` and `J' ≤ T J'`, then
`J' ≤ J*`.

The book states this under Assumption D, and its printed proof uses D(a) to write `J_π` as a
limit. The argument goes through with `limsup` in place of `lim`, using only the monotonicity
assumption, which is all this theorem assumes. The first assertion of Prop. 4.3.6,
`J* = T J*`, is *not* formalized here. -/
theorem Monotone.le_Jopt_of_le_T (hM : M.Monotone) {Jbar J' : X → V} (h₁ : J' ≤ Jbar)
    (h₂ : J' ≤ M.T J') : J' ≤ M.Jopt Jbar :=
  M.le_Jopt fun π => hM.le_Jπ_of_le_T h₁ h₂ π

/-- **Comparison half of ADP3 Prop. 4.3.7** (p. 251): if `J' ≤ J̄` and `J' ≤ T_μ J'`, then
`J' ≤ J_μ`.

The book states this under Assumption D; only the monotonicity assumption is used. -/
theorem Monotone.le_Jμ_of_le_Tμ (hM : M.Monotone) {Jbar J' : X → V} {μ : M.Policy}
    (h₁ : J' ≤ Jbar) (h₂ : J' ≤ M.Tμ μ J') : J' ≤ M.Jμ Jbar μ := fun x =>
  le_limsup_of_forall_le fun k =>
    calc J' x ≤ ((M.Tμ μ)^[k] J') x := hM.monotone_iterate_Tμ_of_le μ h₂ (Nat.zero_le k) x
      _ ≤ ((M.Tμ μ)^[k] Jbar) x := hM.iterate_Tμ_mono μ k h₁ x

/-- **Comparison half of ADP3 Prop. 4.3.4** (p. 249): if `J' ≥ J̄` and `J' ≥ T_μ J'`, then
`J' ≥ J_μ`.

The book states this under Assumption I and derives it from Prop. 4.3.3; the direct argument
`T_μ^k J̄ ≤ T_μ^k J' ≤ J'` uses only the monotonicity assumption. -/
theorem Monotone.Jμ_le_of_Tμ_le (hM : M.Monotone) {Jbar J' : X → V} {μ : M.Policy}
    (h₁ : Jbar ≤ J') (h₂ : M.Tμ μ J' ≤ J') : M.Jμ Jbar μ ≤ J' := fun x =>
  limsup_le_of_forall_le fun k =>
    calc ((M.Tμ μ)^[k] Jbar) x ≤ ((M.Tμ μ)^[k] J') x := hM.iterate_Tμ_mono μ k h₁ x
      _ ≤ J' x := hM.antitone_iterate_Tμ_of_le μ h₂ (Nat.zero_le k) x

end CompleteLattice

end Model

end AbstractDP
