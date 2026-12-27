# Track T1 — Lean 4 Library for Abstract Dynamic Programming (`AbstractDP`)

> Agent instructions · Version 2026-12-17 · Place in repo root as `AGENTS.md` · PI gates: G0–G5
>
> **AMENDED 2026-12-27** — see the box below. The text after the box is the original track file, unchanged (also kept as `docs/history/AGENTS_v2026-12-17.md`). Where the box and the original text disagree, the box wins.

---

## Amendments of 2026-12-27 (re-scope after Phase P0)

*Drafted by the Builder from the PI's decisions D-018 and D-019 (`DECISIONS.md`); to be confirmed or edited by the PI.*

**A1. The novelty premise of §0 is withdrawn.** Lean 4 libraries covering the contractive core (LMLExplore), the order-theoretic layer and Hewer's policy iteration (LeanEconomics/DynamicProgramming) and discounted MDPs, the DARE and Schur stability (Tau Ceti) exist (`LITERATURE.md` §9). Sentence "As of 2026-12-17 none exists in Lean" is false.

**A2. Mission (replaces §0).** Provide, as a public resource, the basic Lean 4 + Mathlib machinery for formalized research in dynamic programming in Bertsekas's abstract form — a general `H(x,u,J)` with constraint sets `U(x)`, arbitrary state spaces, weighted sup-norms, and extended-real cost functions — together with (i) the assumption audit of *Abstract Dynamic Programming* and (ii) a documented method and tooling for AI-assisted formalization tracks. The two outputs of §0 (infrastructure, robustness findings) stay; a third is added: reusability by others (`README.md`, `docs/METHOD.md`, `docs/ROADMAP.md`, `paper/`, `templates/`).

**A3. Scope.**

| Part | Status after the re-scope |
|---|---|
| Layer C (C1–C10) | Kept as a **thin substrate** in Bertsekas form; not claimed as new. C8 (approximate PI) and C11 (tightness) are the items not found elsewhere |
| IM1 (finite discounted MDP) | Kept as a worked example of instantiation; several discounted-MDP layers exist elsewhere |
| Layer N (I1–I3, D1–D3, N0), Layer SC (SC0–SC4), IM2, IM3 | **Main targets.** Nothing found elsewhere |
| LQ0–LQ3 | Dropped as independent developments: cite or bridge to existing libraries; only the definitions and algebraic identities needed for LQ4–LQ7 are built |
| LQ4–LQ7 | Kept. **LQ7's candidate conjecture "`K ⪰ K*` ⇒ `K ∈ R`" is false** (`CLAIMS.md` P-4); replaced by: the counterexample; the sufficient condition `F(K) ⪯ K`; the open question of describing `R` |
| "Layer 0" (order-theoretic ADP) | Dropped (exists elsewhere) |
| Assumption audit (`ASSUMPTIONS_LOG.md`) | Kept; independent of prior Lean work |

**A4. Corrections to the working assumptions of §3.2** (the sources win, rule 2.4; full list in `DEFINITIONS.md` §7):
- **(A-I) has a third part**, omitted in §3.2: there is `α ∈ (0,∞)` with `H(x,u,J + r e) ≤ H(x,u,J) + α r` for all `r > 0` and `J ≥ J̄`. Target I1 is false without it.
- (A-CON): "`J̄ ∈ B(X)`" is not part of the assumption; "`T J ∈ B(X)`" is implied by the rest given real-valuedness of `T J`.
- §3.1: Chapters 1–2 of the book use real-valued `J`; the cost `J_π` of a nonstationary policy is nevertheless extended-real-valued.
- C3: the uniform `ε`-optimality claim holds only in the weighted form (`ASSUMPTIONS_LOG.md` A-001).
- I1, D1: use the super-/sub-solution form of the book (Props. 4.3.3, 4.3.6).

**A5. Process.** Rules of §2 stay binding. Statement freeze: see `DECISIONS.md` D-020 for how the rule is applied while the basic machinery is built. Hygiene: the binding check is `scripts/hygiene.sh` (whole-package axiom audit). Nothing is pushed or announced without the PI (rule 8 of the program).

---

---

## 0. Mission

Build a machine-checked Lean 4 + Mathlib library for the **abstract dynamic programming** framework of D. P. Bertsekas (*Abstract Dynamic Programming*, 3rd ed., 2022). It covers:

- contractive models;
- noncontractive models (monotone increase and decrease);
- semicontractive models (S-regular policies);
- concrete instances: finite discounted MDPs, stochastic shortest path (SSP), affine monotonic/risk-sensitive models, and **discrete-time LQ**, where Hewer's policy iteration is Newton's method on the Riccati equation.

Two outputs matter equally:

1. **Infrastructure.** A reusable, documented, sorry-free library. As of 2026-12-17 none exists in Lean; re-verify this in Phase 0.
2. **Robustness findings.** Every place where a textbook statement needs an extra or different hypothesis before it can be proved goes into `ASSUMPTIONS_LOG.md`. This is a publishable result in its own right.

### Success criteria (program level)

- Layers **C** (contractive) and **LQ** are complete, sorry-free and axiom-clean, with CI green.
- Layers **N** (noncontractive) and **SC** (semicontractive) have at least the core results and the SSP instance.
- `BOOK_MAP.md` maps every formalized result to the book's numbering.
- A paper draft describes the library and the assumption findings.

---

## 1. Context and prior work

| Item | What it gives us | Where |
|---|---|---|
| Zhang, *Towards Formalizing RL Theory* (RLC 2026) | Lean 4/Mathlib proofs of a.s. convergence of Q-learning and linear TD with Markovian samples; Robbins–Siegmund; uses Mathlib's Ionescu–Tulcea construction | github.com/ShangtongZhang/rl-theory-in-lean · arXiv:2511.03618 |
| Doll & Shames, *Foundations of Machine-Checked Control Theory in Lean* (2026) | Lyapunov stability (continuous, discrete, hybrid), LaSalle, small-gain for relations. **No** LTI/LQR/HJB/PMP | arXiv:2607.19727 · mcdoll.github.io/DynamicalSystems |
| Isabelle AFP *Markov Decision Processes with Rewards* (Schäffeler & Abdulaziz) | Puterman ch. 5–6: Bellman operator, optimality equations, optimal stationary deterministic policies; verified solvers | isa-afp.org |
| CertRL (Coq) | Value and policy iteration convergence for finite MDPs | arXiv:2009.11403 |
| Chevallier & Fleuriot (Isabelle) | Finite MDP foundations, Bellman equation, VI/PI | arXiv:2112.05996 |

Primary mathematical sources (transcribe exact hypotheses from these, not from this file):

- Bertsekas, *Abstract Dynamic Programming*, 3rd ed., Athena Scientific 2022. Free text: https://web.mit.edu/dimitrib/www/AbstractDP_ED3_TEXT_2021.pdf
- Bertsekas, *Regular Policies in Abstract Dynamic Programming*, SIAM J. Optim. 27(3), 2017 (arXiv:1609.03115).
- Bertsekas, *Stable Optimal Control and Semicontractive Dynamic Programming* (arXiv:1712.06659).
- Bertsekas, *Affine Monotonic and Risk-Sensitive Models in Dynamic Programming* (arXiv:1608.01393).
- Bertsekas, *Newton's method for reinforcement learning and model predictive control*, Results in Control and Optimization 7 (2022).
- Bertsekas & Tsitsiklis, *Neuro-Dynamic Programming*, 1996 (Example 6.4: tightness of the approximate policy iteration bound).
- Scherrer & Lesner (arXiv:1211.6898); Lesner & Scherrer (arXiv:1304.5610): tightness and non-stationary policies.
- Hewer, IEEE TAC 1971 (discrete Riccati, policy iteration); Kleinman, IEEE TAC 1968 (continuous-time).

---

## 2. Operating rules (binding)

1. **Truth labels** on every claim: `[LEAN]`, `[PAPER]`, `[PROOF-DRAFT]`, `[REVIEWED]`, `[NUMERICAL]`, `[CONJECTURE]`.
2. **Statement freeze.** Lean statements are written first, with `sorry` proofs, in a dedicated PR and frozen at the PI gate. After the freeze, any change requires a new sign-off and a `DECISIONS.md` entry. This includes adding a hypothesis, changing a definition, or weakening a conclusion. **Never adjust a statement to make a proof go through without logging it.**
3. **Lean hygiene.**
   - Pinned `lean-toolchain` and `lake-manifest.json`; Mathlib bumps only in dedicated PRs.
   - CI fails on `sorry`, `admit`, `axiom` declarations, `native_decide`, or a global `set_option maxHeartbeats 0`.
   - For each headline theorem, store `#print axioms` output in `AXIOMS.txt`. Allowed: `propext`, `Classical.choice`, `Quot.sound`.
   - Verify every Mathlib name before use with `#check`, Loogle or LeanSearch.
   - Each theorem has a docstring citing its source (book section, equation or proposition).
4. **Book wins.** Where this file and the book or papers disagree, the source wins; log the discrepancy.
5. **Assumption log.** For every result, record in `ASSUMPTIONS_LOG.md`:
   - the source statement;
   - the Lean statement;
   - any extra hypothesis that was needed;
   - whether the source proof has a gap;
   - severity: `cosmetic` / `implicit-but-standard` / `genuinely-missing` / `statement-false-as-written`.
6. **Escalate** when a source statement appears false, when a gate's scope must change, or when you want an axiom or `native_decide`.
7. **Provenance** goes in `AI_LOG.md`.

---

## 3. Mathematical specification

### 3.1 Abstract model (Bertsekas, ADP Ch. 1)

- **Sets.**
  - X: state set.
  - U: control set, with nonempty constraint sets U(x) ⊆ U.
  - 𝓜: stationary policies μ with μ(x) ∈ U(x).
  - Π: non-stationary policies π = (μ₀, μ₁, …).
- **Functions.**
  - E(X): functions J : X → [−∞, +∞].
  - Mapping H : X × U × E(X) → [−∞, +∞].
- **Operators.**
  - (T_μ J)(x) = H(x, μ(x), J).
  - (T J)(x) = inf_{u ∈ U(x)} H(x, u, J).
- **Costs.** Given J̄ ∈ E(X):
  - J_π(x) = limsup_{N→∞} (T_{μ₀} ⋯ T_{μ_{N−1}} J̄)(x).
  - J*(x) = inf_{π∈Π} J_π(x).
  - J_μ := J_{(μ,μ,…)}.
- **(A-MON) Monotonicity:** J ≤ J′ ⇒ H(x,u,J) ≤ H(x,u,J′) for all x, u.

### 3.2 Assumption catalogue

The versions below are **working versions**. In Phase 0, transcribe the exact hypotheses with page and equation references into `DEFINITIONS.md`.

- **(A-CON) Contraction, weighted sup-norm.** v : X → (0,∞), with ‖J‖ = sup_x |J(x)|/v(x) and B(X) = {J : X → ℝ : ‖J‖ < ∞}.
  - (a) J̄ ∈ B(X).
  - (b) T_μ J ∈ B(X) and T J ∈ B(X) for all J ∈ B(X) and all μ.
  - (c) There is α ∈ (0,1) with ‖T_μ J − T_μ J′‖ ≤ α‖J − J′‖ for all μ.
- **(A-I) Monotone increase** (generalizes positive-cost DP):
  - J̄(x) > −∞;
  - J̄ ≤ T_μ J̄ for all μ;
  - continuity from below: if J_k ↑ J with J̄ ≤ J_k, then H(x,u,J_k) → H(x,u,J).
- **(A-D) Monotone decrease** (generalizes negative-cost DP):
  - J̄ ≥ T_μ J̄ for all μ;
  - continuity from above: if J_k ↓ J with J_k ≤ J̄, then H(x,u,J_k) → H(x,u,J).
- **(A-SC) Semicontractive.** Given S ⊆ E(X):
  - μ is **S-regular** if J_μ ∈ S and T_μ^k J → J_μ for every J ∈ S.
  - J*_S(x) = inf over S-regular μ of J_μ(x).
  - Well-behaved region W_S = {J ∈ E(X) : J*_S ≤ J ≤ J̃ for some J̃ ∈ S}.
  - The precise main assumptions come from ADP Ch. 3 and the 2017 SIAM paper.
- **(A-AM) Affine monotonic** (finite X): H(x,u,J) = b(x,u) + Σ_y A_{xy}(u) J(y), with b ≥ 0 and A(u) ≥ 0 entrywise. The regular policies are the "contractive" ones (A_μ^k → 0); confirm the exact notion in arXiv:1608.01393.

### 3.3 Target theorems

IDs are stable; use them as Lean namespaces or tags and in `BOOK_MAP.md`. The "Source" column is a pointer; the exact proposition numbers are resolved in Phase 0.

**Layer C — contractive models** (A-MON + A-CON unless noted)

| ID | Statement (informal) | Source | Prio |
|---|---|---|---|
| C1 | T is an α-contraction on B(X) (uses \|inf a_u − inf b_u\| ≤ sup \|a_u − b_u\|) | ADP Ch. 2 | P1 |
| C2 | J_μ is the unique fixed point of T_μ in B(X), and T_μ^k J → J_μ for all J ∈ B(X) | ADP Ch. 2 | P1 |
| C3 | J* ∈ B(X) is the unique fixed point of T in B(X), and ‖T^k J − J*‖ ≤ α^k ‖J − J*‖ | ADP Ch. 2 | P1 |
| C4 | J_μ = J* ⇔ T_μ J* = T J*. If the inf in (T J*)(x) is attained for every x, an optimal stationary policy exists | ADP Ch. 2 | P1 |
| C5 | Error bounds ‖J − J*‖ ≤ ‖TJ − J‖/(1−α), and the analogue for T_μ, J_μ | ADP Ch. 2 | P1 |
| C6 | One-step lookahead: T_μ J̃ = T J̃ ⇒ ‖J_μ − J*‖ ≤ 2α‖J̃ − J*‖/(1−α) | ADP Ch. 2; NDP | P1 |
| C7 | Policy iteration: J_{μ^{k+1}} ≤ J_{μ^k}; J_{μ^k} → J*; finite termination if 𝓜 is finite | ADP Ch. 2 | P1 |
| C8 | Approximate PI: if ‖J_k − J_{μ^k}‖ ≤ δ and ‖T_{μ^{k+1}} J_k − T J_k‖ ≤ ε for all k, then limsup ‖J_{μ^k} − J*‖ ≤ (ε + 2αδ)/(1−α)² | ADP Ch. 2; NDP §6.2 | P2 |
| C9 | Optimistic PI (m_k ≥ 1 evaluation steps) converges to J* | ADP §2.5 (verify) | P2 |
| C10 | Approximate VI: ‖J_{k+1} − TJ_k‖ ≤ δ ⇒ limsup ‖J_k − J*‖ ≤ δ/(1−α), and greedy μ_k satisfy limsup ‖J_{μ_k} − J*‖ ≤ 2αδ/(1−α)² | ADP Ch. 2 (verify form) | P2 |
| C11 | Tightness: an explicit finite MDP family for which the C8 bound is attained or approached | NDP Ex. 6.4; arXiv:1304.5610 | P2 |
| C12 | Asynchronous VI convergence (stretch) | ADP Ch. 2; Bertsekas 1982/83 | P4 |

**Layer N — noncontractive models**

| ID | Statement (informal; verify against ADP Ch. 4) | Prio |
|---|---|---|
| I1 | (A-MON, A-I) J* = TJ*, and J* is the smallest fixed point of T in {J ≥ J̄} | P2 |
| I2 | (A-MON, A-I) μ is optimal ⇔ T_μ J* = T J* ("conserving") | P2 |
| I3 | (A-MON, A-I) + compactness (e.g. U(x) finite, or compact level sets and lsc in u): T^k J̄ → J* and an optimal stationary policy exists | P3 |
| D1 | (A-MON, A-D) J* = TJ*, and J* is the largest fixed point of T in {J ≤ J̄} | P2 |
| D2 | (A-MON, A-D) μ is optimal ⇔ T_μ J_μ = T J_μ ("unimprovable") | P2 |
| D3 | (A-MON, A-D) T^k J̄ → J* | P2 |
| N0 | Formalized counterexamples from ADP/Bertsekas–Shreve showing that VI fails under A-I without compactness and that PI can fail under A-D | P3 |

**Layer SC — semicontractive models.** These are statement *shapes*; the exact hypotheses come from the sources and are frozen at gate G4.

| ID | Statement shape | Source | Prio |
|---|---|---|---|
| SC0 | Definitions: S-regular policy, J*_S, well-behaved region W_S | ADP Ch. 3 | P3 |
| SC1 | If J*_S is a fixed point of T, it is the unique fixed point of T in W_S, and T^k J → J*_S for every J ∈ W_S | SIAM J. Optim. 2017 | P3 |
| SC2 | Conditions (e.g. S-irregular policies incur infinite cost from some state, plus compactness) under which J* = J*_S and an optimal S-regular policy exists | ADP Ch. 3 | P3 |
| SC3 | PI started from an S-regular policy stays S-regular and converges | ADP Ch. 3 | P3 |
| SC4 | Perturbation: adding δ > 0 to the stage cost gives J*_δ → J*_S as δ ↓ 0 (shape) | ADP Ch. 3; arXiv:1712.06659 | P4 |

### 3.4 Instances

| ID | Instance | Content | Prio |
|---|---|---|---|
| IM1 | Finite discounted MDP | H(x,u,J) = g(x,u) + α Σ_y p_{xy}(u) J(y). Prove that A-CON holds with v ≡ 1, then derive C1–C8 as corollaries. Cross-check with Zhang's Lean definitions | P1 |
| IM2 | Finite SSP (Bertsekas–Tsitsiklis 1991) | Proper policies = S-regular with S = ℝⁿ. Under "∃ proper policy, and every improper policy has infinite cost from some state": J* is the unique solution of Bellman's equation, and VI and PI converge. Derive from Layer SC | P3 |
| IM3 | Affine monotonic / exponential-cost SSP | From arXiv:1608.01393; Layer SC instance | P4 |
| IM4 | Deterministic stable optimal control | From arXiv:1712.06659; regions of convergence of VI/PI (stretch) | P4 |
| LQ | Discrete-time LQ | Layer LQ below | P1–P2 |

### 3.5 Layer LQ — discrete-time linear-quadratic control

**Data and closed loop.**
- System: x_{k+1} = A x_k + B u_k.
- Cost: Σ_k (x_kᵀ Q x_k + u_kᵀ R u_k), starting with **Q ≻ 0, R ≻ 0**. Relaxing to Q ⪰ 0 with detectability is a later stretch goal.
- Linear policy u = L x, with closed loop A_L = A + B L.

**Definitions.**
- **Schur stable:** M^k → 0. This is norm-independent; avoid the spectral radius over ℝ at first.
- **Policy cost:** K_L = Σ_{k≥0} (A_Lᵀ)^k (Q + LᵀRL) A_L^k.
- **Improvement step:** L⁺(K) = −(R + BᵀKB)⁻¹ BᵀK A.
- **Riccati map:** F(K) = Q + AᵀKA − AᵀKB(R + BᵀKB)⁻¹BᵀKA.
- **DARE:** K = F(K).

| ID | Statement | Prio |
|---|---|---|
| LQ0 | Schur stable ⇔ ∃ P ≻ 0 with P − MᵀPM ≻ 0. Stretch: ⇔ spectral radius < 1 | P1 |
| LQ1 | For Schur-stable A_L: the series K_L converges, K_L ≻ 0, K_L is the unique solution of K = Q + LᵀRL + A_LᵀKA_L, and the closed-loop cost from x₀ is x₀ᵀK_Lx₀ | P1 |
| LQ2 | Improvement: if A_L is Schur stable, so is A + B L⁺(K_L), and K_{L⁺(K_L)} ⪯ K_L (Loewner order) | P1 |
| LQ3 | Hewer: from a stabilizing L₀, K_k ↓ K*, where K* = F(K*), A + BL* is Schur stable, and K* ⪯ K_L for every stabilizing L | P1 |
| LQ4 | Cost-difference identity: K_L − K* = Σ_k (A_Lᵀ)^k (L − L*)ᵀ(R + BᵀK*B)(L − L*) A_L^k | P1 |
| LQ5 | Quadratic convergence: ‖K_{k+1} − K*‖ ≤ c‖K_k − K*‖² | P2 |
| LQ6 | Newton interpretation (Bertsekas 2022): K_L ↦ K_{L⁺(K_L)} is Newton's method on the residual K − F(K). For K near K*, A + BL⁺(K) is Schur stable and ‖K_{L⁺(K)} − K*‖ ≤ c‖K − K*‖² | P2 |
| LQ7 | **Research item.** Stability region R = {K ⪰ 0 : A + BL⁺(K) Schur stable}. Prove explicit inner estimates; test numerically the `[CONJECTURE]` "K ⪰ K* ⇒ K ∈ R" and similar candidates (e.g. K with F(K) ⪯ K) before attempting proofs | P3 |
| LQ8 | Continuous-time Kleinman iteration (needs matrix exponential) — stretch | P4 |

LQ1–LQ6 are classical. LQ7 is where new, if modest, results can come from: quantitative versions of the "region of convergence" of one-step lookahead and rollout in Bertsekas's Newton framework.

---

## 4. Lean design

### 4.1 Package layout

```
lean/AbstractDP/
  Basic/Model.lean          -- Model, Policy, Tμ, T, Jπ, J*; A-MON
  Basic/Order.lean          -- monotonicity consequences, iterates
  Contractive/Space.lean    -- weighted sup-norm space B(X), completeness
  Contractive/Bellman.lean  -- C1–C5
  Contractive/Lookahead.lean-- C6
  Contractive/PI.lean       -- C7, C9
  Contractive/Approx.lean   -- C8, C10
  Contractive/Tight.lean    -- C11
  Noncontractive/Increase.lean, Decrease.lean, Examples.lean
  Semicontractive/Regular.lean, Main.lean, PI.lean, Perturbation.lean
  Instances/FiniteMDP.lean, SSP.lean, AffineMonotonic.lean
  LQ/Stability.lean, Lyapunov.lean, PolicyCost.lean, Hewer.lean, Newton.lean, Region.lean
  ForMathlib/               -- general lemmas to upstream
docs/BOOK_MAP.md            -- ID ↔ book numbering ↔ Lean name
```

### 4.2 Design decisions to settle in `DESIGN.md` (gate G0)

- **D1 Value type.** Option (a): `X → EReal` throughout. Option (b): ℝ-valued functions with explicit `BddBelow` hypotheses for Layer C, and `EReal` or `ENNReal` for Layers N and SC. *Recommendation: (b).* EReal addition is not a group, and ⊤ + ⊥ conventions complicate contraction arguments.
- **D2 Infimum.** `⨅ u ∈ ctrl x, …` in a complete lattice (EReal), or `sInf` in ℝ with a proof of boundedness. Pick one and give a single API lemma set.
- **D3 Policies.** Subtype `{μ : X → U // ∀ x, μ x ∈ ctrl x}`. Non-stationary policies are `ℕ → Policy`.
- **D4 B(X).** Either a custom normed space of weighted-bounded functions, or the isometry J ↦ J / v onto Mathlib's `lp (fun _ : X => ℝ) ∞` to inherit completeness. Verify the instance names. Banach fixed point via `ContractingWith` and its fixed-point API (verify names).
- **D5 Fixed points in Layer N.** Knaster–Tarski style API (`OrderHom.lfp`/`gfp`, verify) versus explicit iteration limits. Prefer explicit limits for VI statements.
- **D6 Matrices.** `Matrix (Fin n) (Fin n) ℝ` with the Loewner order defined via `PosSemidef` of differences. Choose and document one matrix norm, as a local instance; Schur stability itself is norm-free.
- **D7 Generality vs. effort.** Layers C and N are fully general in X and U (no measurability is needed in the abstract layer). Stochastic instances are finite. Borel models (Bertsekas–Shreve: lower semianalytic functions, universally measurable policies) are a Phase-8 feasibility study only.

### 4.3 Illustrative skeleton (not compiled — the agent must validate every name)

```lean
import Mathlib

namespace AbstractDP

/-- Abstract DP model (Bertsekas, *Abstract Dynamic Programming*, 3rd ed., §1.2). -/
structure Model (X U : Type*) where
  ctrl : X → Set U
  ctrl_nonempty : ∀ x, (ctrl x).Nonempty
  H : X → U → (X → ℝ) → ℝ

namespace Model
variable {X U : Type*} (M : Model X U)

/-- Stationary admissible policies. -/
def Policy := {μ : X → U // ∀ x, μ x ∈ M.ctrl x}

/-- `T_μ J (x) = H(x, μ x, J)`. -/
def Tμ (μ : M.Policy) (J : X → ℝ) : X → ℝ := fun x => M.H x (μ.1 x) J

/-- (A-MON) -/
def Monotone' : Prop :=
  ∀ x u (J J' : X → ℝ), J ≤ J' → M.H x u J ≤ M.H x u J'

end Model

namespace LQ
variable {n m : ℕ}

structure Data (n m : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin m) ℝ
  Q : Matrix (Fin n) (Fin n) ℝ
  R : Matrix (Fin m) (Fin m) ℝ
  hQ : Q.PosDef
  hR : R.PosDef

/-- Schur stability, norm-free. -/
def SchurStable (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => M ^ k) Filter.atTop (nhds 0)

/-- Policy-improvement (one-step lookahead) gain from a quadratic cost `xᵀ K x`. -/
noncomputable def improve (P : Data n m) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  -((P.R + P.Bᵀ * K * P.B)⁻¹ * P.Bᵀ * K * P.A)

end LQ
end AbstractDP
```

---

## 5. Phases, gates and acceptance criteria

Each phase ends with a Reviewer report in `REVIEWS/` and a `STATUS.md` update. "Accepted" requires the following:
- delivered files are sorry-free;
- `AXIOMS.txt` is updated;
- `BOOK_MAP.md` and `ASSUMPTIONS_LOG.md` are updated;
- CI is green;
- the Reviewer sign-off is complete.

**P0 — Setup, literature, design (gate G0)**
1. Create the repo skeleton, pinned toolchain, and a CI with the hygiene checks from §2.
2. Librarian: search Lean, Isabelle and Coq for formalizations of abstract DP, MDPs, SSP, LQR/Riccati and Hewer/Kleinman. Write the dated results to `LITERATURE.md`. If an `AbstractDP`-like Lean library exists, stop and report.
3. Mathlib inventory, written to `MATHLIB_INVENTORY.md`, covering:
   - contraction and fixed points;
   - `lp` at ∞ and its completeness;
   - EReal/ENNReal infima;
   - order fixed points;
   - `Matrix.PosDef` / `PosSemidef`, Loewner-order lemmas, the matrix topology, `Matrix.inv`;
   - Neumann-type series;
   - Ionescu–Tulcea/trajectory kernels (for alignment with Zhang).
4. Transcribe A-CON, A-I, A-D, A-SC and A-AM and every targeted proposition from the book and papers into `DEFINITIONS.md`, with page and equation references.
5. Write `DESIGN.md`, resolving D1–D7.
6. **G0:** the PI approves `DEFINITIONS.md` and `DESIGN.md`.

**P1 — Statement freeze, Layer C + IM1 (gate G1)**
- Write all statements C1–C8 and the IM1 statements as Lean theorems with `sorry`.
- The Reviewer checks each against `DEFINITIONS.md`, including quantifier order and which hypotheses are used.
- **G1:** the PI freezes the statements.

**P2 — Proofs, Layer C + IM1**
- Prove C1–C8 and IM1. Then C9 and C10.
- Acceptance: as above. Derive IM1 corollaries *from* the abstract layer; do not re-prove them.

**P3 — Approximate DP and tightness**
- C11: formalize the Bertsekas–Tsitsiklis Ex. 6.4 / Lesner–Scherrer instance showing the C8 bound is tight (attained or approached as k → ∞).
- Optional: the non-stationary-policy bound 2γε/(1−γ) (Scherrer–Lesner).

**P4 — Layer LQ (gate G2 before proofs)**
- G2 freezes the LQ0–LQ6 statements.
- Prove them in order LQ0 → LQ1 → LQ4 → LQ2 → LQ3 → LQ5 → LQ6.
- LQ7: build a Python notebook that samples (A, B, Q, R) and random K ⪰ 0 and tests the candidate conjectures. Report counterexamples or support as `[NUMERICAL]`. Only then attempt proofs of the surviving inner estimates.

**P5 — Layer N (gate G3)**
- Freeze I1–I3 and D1–D3, then prove them. Formalize at least two N0 counterexamples.

**P6 — Layer SC + IM2 + IM3 (gate G4)**
- Freeze SC0–SC3 with exact hypotheses, prove them, then instantiate IM2 (SSP) and IM3.
- Record in `ASSUMPTIONS_LOG.md` every place where S-regularity arguments rely on implicit measurability or finiteness.

**P7 — Write-up (gate G5)**
- Paper draft covering: library architecture, coverage table, the assumption findings (the main scientific content), LQ7 results and lessons on agent-driven formalization.
- Assemble the AI-disclosure statement from `AI_LOG.md`.
- G5 is PI approval to submit.

**P8 — Stretch**
- C12 (asynchronous VI), SC4, IM4, LQ8.
- Borel-model feasibility study (`BOREL_FEASIBILITY.md`): what Mathlib offers for analytic sets and universally measurable sets, what would be needed, and an effort estimate.

---

## 6. Research outputs beyond the library

- **`ASSUMPTIONS_LOG.md`.** Format per entry:
  - ID;
  - source statement (verbatim reference, not copied text);
  - Lean statement;
  - extra hypotheses;
  - gap description;
  - severity;
  - Reviewer verdict.
- **LQ7.** Explicit stability-region estimates for one-step lookahead and rollout in LQ. Candidate extension: truncated rollout with m-step lookahead.
- **Bridge to T2.** IM1's finite-MDP layer should expose Bellman operators and stationary distributions in a form that Track T2 can reuse.

## 7. Out of scope

- Sample-based RL convergence (Zhang's repository covers it; align, don't duplicate).
- Continuous-time HJB (Track T3).
- Function approximation beyond the abstract approximate-DP bounds C8 and C10.

## 8. Reporting

- `STATUS.md` after every session.
- A weekly summary for the PI covering: phase, IDs completed, IDs blocked, and new `ASSUMPTIONS_LOG.md` entries with their severity.
- Immediately escalate any `statement-false-as-written` finding.
