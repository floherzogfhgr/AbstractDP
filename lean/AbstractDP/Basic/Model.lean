/-
Track T1 — AbstractDP.  Basic/Model.lean
Abstract dynamic programming model: states, controls, the mapping `H`, policies,
the operators `T_μ` and `T`, the cost functions `J_π`, `J*`, and the monotonicity assumption.

Source: D. P. Bertsekas, *Abstract Dynamic Programming*, 3rd ed., Athena Scientific 2022
("ADP3"), §1.2.1 (pp. 5–6), §1.2.2 (p. 7), §2.1 (pp. 54–55, 58), App. A.2 (p. 379).
-/
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.EReal.Basic

namespace AbstractDP

universe u v w

/-- **Abstract DP model** (ADP3 §1.2.1, p. 5).

* `X` is the set of states, `U` the set of controls;
* `ctrl x` is the nonempty constraint set `U(x) ⊂ U`;
* `H x u J` is the mapping `H : X × U × R(X) → ℝ` (value type `V = ℝ`, Chapters 1–2) or
  `H : X × U × E(X) → [-∞, ∞]` (value type `V = EReal`, Chapters 3–4).

`H x u J` is a total function of `u : U`; only its values for `u ∈ ctrl x` are ever used. -/
structure Model (X : Type u) (U : Type v) (V : Type w) where
  /-- The control constraint set `U(x) ⊂ U`. -/
  ctrl : X → Set U
  /-- `U(x)` is nonempty for every state `x` (ADP3 p. 5). -/
  ctrl_nonempty : ∀ x, (ctrl x).Nonempty
  /-- The mapping `H(x, u, J)`. -/
  H : X → U → (X → V) → V

namespace Model

variable {X : Type u} {U : Type v} {V : Type w} (M : Model X U V)

/-- The set `𝓜` of (stationary) policies: functions `μ : X → U` with `μ(x) ∈ U(x)` for all `x`
(ADP3 §1.2.1, p. 5). -/
def Policy : Type (max u v) := {μ : X → U // ∀ x, μ x ∈ M.ctrl x}

instance : CoeFun M.Policy (fun _ => X → U) := ⟨Subtype.val⟩

theorem Policy.mem {M : Model X U V} (μ : M.Policy) (x : X) : μ x ∈ M.ctrl x := μ.2 x

@[ext] theorem Policy.ext {M : Model X U V} {μ μ' : M.Policy} (h : ∀ x, μ x = μ' x) : μ = μ' :=
  Subtype.ext (funext h)

/-- `𝓜` is nonempty because every `U(x)` is nonempty (uses the axiom of choice). -/
instance : Nonempty M.Policy :=
  ⟨⟨fun x => (M.ctrl_nonempty x).some, fun x => (M.ctrl_nonempty x).some_mem⟩⟩

/-- For every state `x` and admissible control `u ∈ U(x)` there is a policy `μ` with `μ(x) = u`.
This is the fact "`𝓜` can be viewed as the Cartesian product `Π_x U(x)`" (ADP3 p. 7). -/
theorem exists_policy_apply_eq {x : X} {u : U} (hu : u ∈ M.ctrl x) :
    ∃ μ : M.Policy, μ x = u := by
  classical
  obtain ⟨μ₀⟩ := (inferInstance : Nonempty M.Policy)
  refine ⟨⟨Function.update μ₀.1 x u, fun y => ?_⟩, by simp [Function.update_self]⟩
  by_cases h : y = x
  · subst h; simpa using hu
  · simpa [Function.update_of_ne h] using μ₀.2 y

/-- `(T_μ J)(x) = H(x, μ(x), J)` (ADP3 §1.2.1, p. 5). -/
def Tμ (μ : M.Policy) (J : X → V) : X → V := fun x => M.H x (μ x) J

/-- `(T J)(x) = inf_{u ∈ U(x)} H(x, u, J)` (ADP3 §1.2.1, p. 5).

For `V = ℝ` this is the infimum in the conditionally complete lattice `ℝ`; it has its intended
meaning only when `{H(x,u,J) | u ∈ U(x)}` is bounded below, which ADP3 assumes in Chapters 1–2
(footnote ‡ on p. 5) and which appears as an explicit hypothesis in `Model.Contractive`. -/
def T [InfSet V] (J : X → V) : X → V := fun x => ⨅ u : M.ctrl x, M.H x u J

@[simp] theorem Tμ_apply (μ : M.Policy) (J : X → V) (x : X) : M.Tμ μ J x = M.H x (μ x) J := rfl

theorem T_apply [InfSet V] (J : X → V) (x : X) : M.T J x = ⨅ u : M.ctrl x, M.H x u J := rfl

/-- A nonstationary policy `π = {μ₀, μ₁, …}` (ADP3 §1.2.1, p. 5). -/
abbrev NSPolicy : Type (max u v) := ℕ → M.Policy

/-- The stationary policy `{μ, μ, …}`. -/
def stationary (μ : M.Policy) : M.NSPolicy := fun _ => μ

/-- The composition `T_{μ₀} T_{μ₁} ⋯ T_{μ_{N-1}}` applied to `J`
(ADP3 p. 6; `N = 0` gives `J`). -/
def Tπ (π : M.NSPolicy) : ℕ → (X → V) → (X → V)
  | 0, J => J
  | N + 1, J => Tπ π N (M.Tμ (π N) J)

@[simp] theorem Tπ_zero (π : M.NSPolicy) (J : X → V) : M.Tπ π 0 J = J := rfl

theorem Tπ_succ (π : M.NSPolicy) (N : ℕ) (J : X → V) :
    M.Tπ π (N + 1) J = M.Tπ π N (M.Tμ (π N) J) := rfl

/-- For a stationary policy, `T_μ ⋯ T_μ` (`N` times) is the `N`-th iterate of `T_μ`. -/
theorem Tπ_stationary (μ : M.Policy) (N : ℕ) (J : X → V) :
    M.Tπ (M.stationary μ) N J = (M.Tμ μ)^[N] J := by
  induction N generalizing J with
  | zero => rfl
  | succ N ih => rw [Tπ_succ, ih, Function.iterate_succ_apply]; rfl

section Cost

variable [CompleteLattice V]

/-- The cost function of a nonstationary policy,
`J_π(x) = limsup_{N→∞} (T_{μ₀} ⋯ T_{μ_{N-1}} J̄)(x)` (ADP3 p. 6; restated on p. 58 with the
index shifted by one, which does not change the `limsup`). `Jbar` is the function `J̄`.

The value type is required to be a **complete** lattice (e.g. `EReal`, as in ADP3 Chapters 3–4).
For real-valued models use `Model.JπE`: a `limsup` in `ℝ` of a sequence that is not bounded
above is a junk value, and under the contraction assumption of Chapter 2 the sequence
`(T_{μ₀} ⋯ T_{μ_{N-1}} J̄)(x)` need not be bounded (ASSUMPTIONS_LOG A-013). -/
noncomputable def Jπ (Jbar : X → V) (π : M.NSPolicy) : X → V :=
  fun x => Filter.limsup (fun N => M.Tπ π N Jbar x) Filter.atTop

/-- The optimal cost function `J*(x) = inf_{π ∈ Π} J_π(x)` (ADP3 p. 6), for a complete-lattice
value type. -/
noncomputable def Jopt (Jbar : X → V) : X → V :=
  fun x => ⨅ π : M.NSPolicy, M.Jπ Jbar π x

end Cost

section RealCost

/-- For a **real-valued** model: the cost function of a nonstationary policy as an extended
real, `J_π(x) = limsup_{N→∞} (T_{μ₀} ⋯ T_{μ_{N-1}} J̄)(x) ∈ [-∞, ∞]` (ADP3 p. 6, p. 58).
Even under Assumptions 2.1.1–2.1.2 the value `+∞` can occur, because the bound `‖T_μ J‖ < ∞`
is not uniform in `μ` (ASSUMPTIONS_LOG A-013). -/
noncomputable def JπE (M : Model X U ℝ) (Jbar : X → ℝ) (π : M.NSPolicy) : X → EReal :=
  fun x => Filter.limsup (fun N => ((M.Tπ π N Jbar x : ℝ) : EReal)) Filter.atTop

/-- For a real-valued model: `J*(x) = inf_{π ∈ Π} J_π(x)` as an extended real (ADP3 p. 6).
In Chapter 2 of ADP3, `J*` instead *denotes* the unique fixed point of `T` in `B(X)`
(`Model.Contractive.Jstar`); that the two agree is a claim on p. 58, formalized as
`Model.Contractive.Jstar_eq_JoptE`. -/
noncomputable def JoptE (M : Model X U ℝ) (Jbar : X → ℝ) : X → EReal :=
  fun x => ⨅ π : M.NSPolicy, M.JπE Jbar π x

end RealCost

/-- **Monotonicity assumption** (ADP3 Assumption 1.2.1 = 2.1.1 for `V = ℝ`;
Assumption 3.2.1 = 4.1.1 for `V = EReal`):
if `J ≤ J'` pointwise then `H(x,u,J) ≤ H(x,u,J')` for all `x ∈ X`, `u ∈ U(x)`. -/
def Monotone [LE V] : Prop :=
  ∀ ⦃J J' : X → V⦄, J ≤ J' → ∀ x, ∀ u ∈ M.ctrl x, M.H x u J ≤ M.H x u J'

/-- Monotonicity restricted to a set `S` of functions: the assumption is required only for
`J, J' ∈ S`. With `S = B(X)` this is all that the proofs of ADP3 Chapter 2 use
(ASSUMPTIONS_LOG A-004). -/
def MonotoneOn [LE V] (S : Set (X → V)) : Prop :=
  ∀ ⦃J J' : X → V⦄, J ∈ S → J' ∈ S → J ≤ J' → ∀ x, ∀ u ∈ M.ctrl x, M.H x u J ≤ M.H x u J'

/-- The monotonicity assumption of ADP3 (over all functions) implies its restriction to any set. -/
theorem Monotone.monotoneOn [LE V] {M : Model X U V} (hM : M.Monotone) (S : Set (X → V)) :
    M.MonotoneOn S :=
  fun _ _ _ _ h => hM h

/-- Under monotonicity each `T_μ` is monotone (ADP3 p. 7). -/
theorem Monotone.Tμ_mono [LE V] {M : Model X U V} (hM : M.Monotone) (μ : M.Policy)
    {J J' : X → V} (h : J ≤ J') : M.Tμ μ J ≤ M.Tμ μ J' :=
  fun x => hM h x (μ x) (μ.mem x)

end Model

end AbstractDP
