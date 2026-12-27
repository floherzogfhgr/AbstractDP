# P0 transcription — discrete-time LQ: Riccati equation, policy iteration (Hewer), Newton step, region of stability

Transcriber notes for T1 targets LQ0–LQ8. No Lean. Prose is paraphrased; mathematics is reproduced as printed.

## 0. Conventions, sources, page offsets

**Notation of the sources.** A prime denotes transposition (`A'` = Aᵀ). All Bertsekas sources use the sign convention
`u = Lx`, `L = −(B'KB + R)⁻¹B'KA`, closed loop `A + BL` (same as the project). The cost matrix is called `K` (LAZ, RLC2, DP87) or `P` (ADP3, SOC18, DPOC2). Hewer's paper and the web source PJ21 use `u = −Kx` (gain `K`, cost matrix `P` or `V`), closed loop `A − BK`.
"Stable matrix" in DP87 means `D^k → 0`; elsewhere "eigenvalues strictly within the unit circle".
"Stable policy" in LAZ / NM22 / RLC2 means `J_μ(x) < ∞` for all `x` (an optimization-based definition), which for linear policies coincides with Schur stability of `A + BL` only when the state cost is positive definite (see findings).

| Short name | Document | Local file (in the project's local copy of the Bertsekas library, not redistributed here) | printed page ↔ PDF page |
|---|---|---|---|
| **NM22** | Bertsekas, "Newton's method for reinforcement learning and model predictive control", Results in Control and Optimization 7 (2022) 100121 | `_MIT_archive/Newton'sMethodforRLMPC.pdf` | printed = PDF |
| **LAZ** | Bertsekas, *Lessons from AlphaZero for Optimal, Model Predictive, and Adaptive Control*, 2022 | `Lessons from AlphaZero/Lessons_from_AlphaZero.pdf` | printed = PDF − 13 |
| **ADP3** | Bertsekas, *Abstract Dynamic Programming*, 3rd ed., 2022 | `Abstract Dynamic Programming/Abstract_DP_3rd_edition.pdf` | printed = PDF − 16 |
| **RLC2** | Bertsekas, *A Course in Reinforcement Learning*, 2nd ed., 2025 | `A Course in Reinforcement Learning/A_Course_in_RL_2nd_edition_complete.pdf` | printed = PDF − 20 |
| **DPOC2** | Bertsekas, *DP and Optimal Control*, Vol. II, 4th ed., Chapter 4 "Noncontractive Total Cost Problems", UPDATED/ENLARGED (last updated Oct. 2024) | `Dynamic Programming and Optimal Control/DP_Vol2_Chapter4_updated.pdf` | printed = PDF + 215 |
| **DP87** | Bertsekas, *Dynamic Programming: Deterministic and Stochastic Models*, 1987 (scan) | `Dynamic Programming (early editions)/Dynamic_Programming_Deterministic_and_Stochastic_Models_1987.pdf` | printed = PDF − 9 |
| **SOC18** | Bertsekas, "Stable Optimal Control and Semicontractive Dynamic Programming", SIAM J. Control Optim. 56 (2018) 231–252 (arXiv:1712.06659) | `_MIT_archive/Stable_Opt_Control.pdf` | printed = PDF + 230 |
| **ROL20** | Bertsekas, *Rollout, Policy Iteration, and Distributed RL*, 2020 | `Rollout Policy Iteration and Distributed RL/Rollout_complete_book.pdf` | printed = PDF − 15 |
| **NDP96** | Bertsekas & Tsitsiklis, *Neuro-Dynamic Programming*, 1996 | `Neuro-Dynamic Programming/Neuro-Dynamic_Programming.pdf` | printed = PDF − 15 |

**Not in the local library** (checked: file names, and full-text grep of the extracted texts of all sources above for "Hewer", "Kleinman"; only citations were found):
- Hewer, IEEE TAC 16 (1971) 382–384 — cited as [Hew71] / [52].
- Kleinman, IEEE TAC AC-13 (1968) 114–115 — cited as [Kle68] / [48]; Kleinman's thesis [Kle67].
- DPOC Vol. I, Section 3.1 "Linear Systems and Quadratic Cost" (4th ed.; the place every other source points to as "[Ber17a], Section 3.1", incl. "Prop. 3.1.1") — the local `DP_Vol1_sample_chapters.pdf` contains only Chapter 1 plus the table of contents. The same proposition, with full proof, is in DP87 §2.1 and is transcribed from there.
- *Reinforcement Learning and Optimal Control* (2019): only errata/slides are local.

**Web / memory material** is confined to the entries marked `[WEB]` or `[MEMORY]`. Web sources used (only for Hewer's theorem):
- **PJ21** — B. Pang, Z.-P. Jiang, "Robust Reinforcement Learning: A Case Study in Linear Quadratic Regulation", arXiv:2008.11592v3 (restates Hewer's Theorems 1 and 2).
- **LAM21** — V. G. Lopez, M. Alsalti, M. A. Müller, "Efficient Off-Policy Q-Learning for Data-Based Discrete-Time LQR Problems", arXiv:2105.07761 (IEEE TAC 2023, DOI 10.1109/TAC.2023.3235967) — this is the reference [LAM21] / [64] that LAZ and NM22 cite for "a recent proof of quadratic convergence".
- Bibliographic record of Hewer's paper (DOI 10.1109/TAC.1971.1099755). The full text of Hewer's correspondence could not be obtained.

Entries marked `[TRANSCRIBER]` are my own derivations or numerical checks (scripts in the session scratchpad, not part of the project); they are not source statements.

---

## 1. Source statements

### DP87 §2.1 Definitions — controllable, observable, stable matrix   (T1: LQ0, LQ3)
- **Where:** DP87, Section 2.1 "Linear Systems and Quadratic Cost", subsection "The Riccati Equation and Its Asymptotic Behavior", printed pp. 58–59 (PDF 67–68), Eqs. (2.11)–(2.12).
- **Setting / standing assumptions:** `A` is n×n, `B` is n×m, `C` is m×n (as printed).
- **Statement:** Definitions only.
  - `(A, B)` is *controllable* if the n×nm matrix `[B, AB, A²B, …, A^{n−1}B]` has full rank (linearly independent rows). `(A, C)` is *observable* if `(A', C')` is controllable.
  - Shown in the text: if `(A,B)` is controllable then for any `x_0` there are `u_0, …, u_{n−1}` driving `x_{k+1} = Ax_k + Bu_k` to `x_n = 0` [from `x_n − Aⁿx_0 = [B, AB, …, A^{n−1}B](u_{n−1}; …; u_0)`, Eq. (2.12)].
  - An n×n matrix `D` is *stable* if `lim_{k→∞} D^k = 0`. Then `x_{k+1} = Dx_k` gives `x_k → 0` for every `x_0`.
- **Proof ingredients:** none beyond (2.12).
- **Remarks / ambiguities:** DP87 uses `D^k → 0` as the definition; the eigenvalue characterization is not stated in this section.

### NDP96 App. A.3 — powers of a matrix and eigenvalues   (T1: LQ0)
- **Where:** NDP96, Appendix A, Sec. A.3 "Matrices", paragraph "Eigenvalues", printed p. 461 (PDF 476). No equation number.
- **Setting:** square n×n real matrix `A`.
- **Statement:** The eigenvalues of `A^k` are `γ_1^k, …, γ_n^k`; "from this it follows" that `lim_{k→∞} A^k = 0` if and only if all eigenvalues of `A` lie strictly within the unit circle; if so, `x_{k+1} = Ax_k + b` converges to `x̄ = (I − A)⁻¹b`, the unique solution of `x = Ax + b`. **Stated without proof** (background appendix).
- **Remarks:** No Lyapunov-inequality form here.

### ADP3 Example B.1 — linear contraction ⇔ spectral radius < 1 (weighted Euclidean norm)   (T1: LQ0)
- **Where:** ADP3, Appendix B "Contraction Mappings", Example B.1 (Linear Contraction Mappings in ℜⁿ), printed pp. 381–382 (PDF 397–398), Eqs. (B.1)–(B.2) and footnote on p. 382.
- **Setting:** `F y = b + Ay`, `A` n×n real; `σ(A)` = spectral radius.
- **Statement:**
  - `A` is a contraction mapping with respect to some norm if and only if `σ(A) < 1`.
  - Given `ε > 0` there is a norm `‖·‖_s` with `‖Ay‖_s ≤ (σ(A) + ε)‖y‖_s` for all `y ∈ ℜⁿ` (B.1); hence if `σ(A) < 1`, `‖Fy − Fz‖_s ≤ ρ‖y − z‖_s` with `ρ = σ(A) + ε < 1` (B.2).
  - The norm can be taken to be a weighted Euclidean norm `‖y‖_s = ‖My‖`, `M` square invertible, `‖·‖` the standard Euclidean norm.
  - Conversely, if (B.2) holds for some norm then `σ(A) ≤ ρ < 1`.
  - **Proved** (sketch in footnote + text).
- **Proof ingredients:** Jordan form `P⁻¹AP = J`; rescale with `D = diag(1, δ, …, δ^{n−1})` so that the off-diagonal entries of `Ĵ = D⁻¹JD` equal `δ`; with `P̂ = PD`, `‖y‖_s = ‖P̂⁻¹y‖` gives `‖Ay‖_s ≤ (σ(A) + βδ)‖y‖_s`. Converse: apply (B.2) to an eigenvector with `|λ| = σ(A)` (complex extension of the norm).
- **Remarks:** This is LQ0 in disguise: `‖My‖` contraction with modulus `ρ < 1` ⇔ `A'PA ⪯ ρ²P` with `P = M'M ≻ 0` ⇔ `P − A'PA ⪰ (1 − ρ²)P ≻ 0`. The strict Lyapunov inequality itself is **not written** in any local source.

### DP87 §2.1 Proposition — convergence of the Riccati iteration, uniqueness, stability of the optimal closed loop   (T1: LQ3, LQ1, LQ0)
- **Where:** DP87, Section 2.1, unnumbered "Proposition", statement on printed pp. 59–60 (PDF 68–69), proof pp. 60–63 (PDF 69–72), relaxation remark pp. 63–64 (PDF 72–73); Eqs. (2.13)–(2.29). (This is the result later cited as "Prop. 3.1.1 of Section 3.1, Vol. I" in DPOC2, and as "[Ber17a], Section 3.1" in LAZ, ADP3, SOC18.) The bottom of p. 59 is blurred in the scan; the first sentence of the statement was read from the text layer and is consistent with the rendered page.
- **Setting / standing assumptions:** matrix case. `A` n×n, `B` n×m, `Q` n×n symmetric **positive semidefinite**, `R` m×m symmetric **positive definite**. `(A, B)` **controllable**. `Q = C'C` with `(A, C)` **observable** (footnote: if `r = rank Q` there is an r×n `C` of rank r with `Q = C'C`).
- **Statement:** Consider the Riccati iteration (time index reversed)
  `P_{k+1} = A'[P_k − P_kB(B'P_kB + R)⁻¹B'P_k]A + Q,  k = 0, 1, …`  (2.13)
  with `P_0` an arbitrary positive semidefinite symmetric matrix. Then:
  - (a) There exists a **positive definite** symmetric `P` such that for every positive semidefinite symmetric `P_0`, `lim_{k→∞} P_k = P`. Furthermore `P` is the **unique** solution of
    `P = A'[P − PB(B'PB + R)⁻¹B'P]A + Q`  (2.14)
    within the class of positive semidefinite symmetric matrices.
  - (b) The matrix `D = A + BL` (2.15), where `L = −(B'PB + R)⁻¹B'PA` (2.16), is a stable matrix.
  - **Proved in full.**
- **Proof ingredients:**
  1. `P_0 = 0`: `x_0'P_k(0)x_0` is the optimal k-stage cost, nondecreasing in `k`, bounded above by the cost of a sequence driving `x_0` to the origin in `n` steps (controllability) ⇒ `P_k(0) → P ⪰ 0`, and `P` satisfies (2.19) = (2.14).
  2. Identity `P = D'PD + Q + L'RL` (2.21) ("by direct calculation") ⇒ `x'_{k+1}Px_{k+1} − x_k'Px_k = −x_k'(Q + L'RL)x_k`, so `x_k'(Q + L'RL)x_k → 0`, i.e. `Cx_k → 0`, `Lx_k → 0` (2.24); observability (rank of the stacked matrix `[CA^{n−1}; …; CA; C]`, Eq. (2.25)) ⇒ `x_k → 0`, so `D` is stable.
  3. `P ≻ 0`: if `x_0'Px_0 = 0` then `Cx_k = 0`, `Lx_k = 0` for all `k`, and observability forces `x_0 = 0`.
  4. Arbitrary `P_0 ⪰ 0`: sandwich `x'P_k(0)x ≤ x'P_k(P_0)x ≤ x'[D^k'P_0D^k + Σ_{i=0}^{k−1} D^i'(Q + L'RL)D^i]x` (2.27), both ends → `x'Px`.
  5. Uniqueness: another PSD solution `P̄` is a fixed point, so `P̄ = P_k(P̄) → P`.
- **Remarks / ambiguities:**
  - Relaxation stated in prose after the proof (p. 63–64), **without separate proof**: if `(A,B)` is only *stabilizable* (∃ m×n `G` with `A + BG` stable) and `(A,C)` only *detectable* (`u_k → 0` and `Cx_k → 0` imply `x_k → 0`), the conclusions hold **except positive definiteness of `P`**, which can only be guaranteed positive semidefinite. Example given: `A = 0, B = 0, C = 0, R > 0` satisfies both relaxed assumptions but `P = 0`.
  - Step 4 contains the formula for the cost of a linear policy with terminal cost: `x'[D^k'P_0D^k + Σ_{i=0}^{k−1} D^i'(Q + L'RL)D^i]x` — the finite-horizon form of LQ1's series.
  - (2.21) is exactly the Lyapunov equation of LQ1 for `L = L*`.

### DP87 Ch. 7 Problem 4 — policy iteration for LQ (exercise)   (T1: LQ1, LQ2, LQ3)
- **Where:** DP87, Chapter 7 (average cost) Problems, Problem 4 "Policy Iteration for Linear-Quadratic Problems", printed pp. 334–335 (PDF 343–344). Refers to "the problem of Section 7.4 under the usual controllability, observability, and positive (semi)definiteness assumptions".
- **Setting:** matrix case, stochastic system `x_{k+1} = Ax_k + Bu_k + w_k`, average cost per stage; `L_0` an m×n matrix with `(A + BL_0)` stable.
- **Statement (exercise, no solution in the book):**
  - (a) The average cost of `μ_0(x) = L_0x` is `J_{μ_0} = E{w'K_0w}`, with `K_0` positive semidefinite satisfying the linear equation `K_0 = (A + BL_0)'K_0(A + BL_0) + Q + L_0'RL_0`.
  - (b) With `μ_1(x) = L_1x = (R + B'K_0B)⁻¹B'K_0Ax` [printed without a minus sign] attaining the minimum in `min_u {u'Ru + (Ax + Bu)'K_0(Ax + Bu)}`: show `J_{μ_1} = E{w'K_1w} ≤ J_{μ_0}` with `K_1` some positive semidefinite matrix.
  - (c) Repeating gives `{K_k}` with `K_k → K`, the optimal cost matrix.
- **Remarks / ambiguities:** Sign typo in (b): the minimizer is `−(R + B'K_0B)⁻¹B'K_0Ax` (consistent with the closed loop `A + BL_0` in (a) and with DP87 (2.10)). The problem states `J_{μ_1} ≤ J_{μ_0}` only as a trace-type inequality `E{w'K_1w} ≤ E{w'K_0w}`; the matrix inequality `K_1 ⪯ K_0` and the stability of `A + BL_1` are not stated. Monotonicity `K_k ↓` is not stated.

### DPOC2 §4.2 Assumption 4.2.1, Props. 4.2.1–4.2.5 — deterministic nonnegative-cost problems: uniqueness, VI, PI   (T1: LQ2, LQ3)
- **Where:** DPOC2, Section 4.2 "Continuous-State Deterministic Positive Cost Models", printed pp. 249–261 (PDF 34–46). Assumption 4.2.1 p. 250; Prop. 4.2.1 p. 251; Prop. 4.2.2 p. 254; Prop. 4.2.3 p. 256 (proof pp. 256–257, Eqs. (4.38)–(4.39)); Prop. 4.2.4 p. 258; Example 4.2.5 pp. 259–260; Prop. 4.2.5 p. 261.
- **Setting / standing assumptions:** abstract deterministic problem `x_{k+1} = f(x_k, u_k)`, `g ≥ 0`, stopping set `X_0` of cost-free absorbing states, `X_f = {x | J*(x) < ∞}`, `𝒥 = {J ∈ E⁺(X) | J(x) = 0 ∀x ∈ X_0}` (4.34).
  **Assumption 4.2.1 (Asymptotic Termination):** `g ≥ 0`; `J*(x) > 0` for all `x ∉ X_0`; for every `x ∈ X_f` and `ε > 0` there is a policy that terminates from `x` (reaches `X_0` in finite time) with `J_π(x) ≤ J*(x) + ε`.
- **Statement (all proved):**
  - Prop. 4.2.1: under Assumption 4.2.1, `J*` is the unique solution of Bellman's equation within `𝒥`.
  - Prop. 4.2.2: (a) `T^kJ → J*` for `J ∈ 𝒥` with `J ≥ J*`; (b) under the compactness condition of Prop. 4.1.8, `T^kJ → J*` for every `J ∈ 𝒥`.
  - **Prop. 4.2.3 (Convergence of PI):** under Assumption 4.2.1, a sequence `{J_{μ^k}}` generated by PI (4.31)–(4.32) satisfies `J_{μ^k}(x) ↓ J*(x)` for all `x ∈ X`.
  - Policy improvement inequality inside the proof (holds for nonnegative cost, no further assumption): for `μ̄(x) = arg min_{u∈U(x)} {g(x,u) + J_μ(f(x,u))}`,
    `J_μ(x) ≥ min_{u∈U(x)} {g(x,u) + J_μ(f(x,u))} ≥ J_μ̄(x),  x ∈ X.`
  - Prop. 4.2.4: sufficient conditions for Assumption 4.2.1 (`X` normed): (1) ε-optimal asymptotically terminating policies exist from every `x ∈ X_f`; (2) for every `ε > 0` there is `δ_ε > 0` such that from each `x ∈ X_f` with `dist(x, X_0) ≤ δ_ε` some terminating policy has cost `≤ ε`.
  - Example 4.2.5 (Linear System Case): `x_{k+1} = Ax_k + Bu_k`, `X_0 = {0}`, (a) `X = ℜⁿ`, `U = ℜᵐ`, `U(x)` contains an open sphere around the origin, (b) controllable (rank `[B AB ⋯ A^{n−1}B] = n`), (c) `0 ≤ g(x,u) ≤ β(‖x‖^p + ‖u‖^p)` near the origin. Then condition (2) holds; if in addition `min_{u∈U(x)} g(x,u) ≥ γ‖x‖^p` for all `x`, then `J*(x) > 0` for `x ≠ 0`, condition (1) holds, Assumption 4.2.1 holds and Bellman's equation has a unique solution in `𝒥`.
  - Prop. 4.2.5: optimistic PI converges, `J_k ↓ J*`, if `J_0 ∈ 𝒥` and `J_0 ≥ TJ_0` (4.43).
- **Proof ingredients (Prop. 4.2.3):** telescoping `J̃_k(x) = J_μ(x_k) + Σ_{t<k} g(x_t, μ̄(x_t))` nonincreasing along the trajectory of `μ̄`; `J_μ ≥ 0` drops the tail; monotone limit `J_∞` solves Bellman's equation and lies in `𝒥`; uniqueness (Prop. 4.2.1).
- **Remarks / ambiguities:** The policy improvement inequality gives, for LQ, `K_{L⁺(K_L)} ⪯ F(K_L) ⪯ K_L` (middle term is `TJ_μ`). The text "implicitly assume[s] that the algorithm is well-defined" (minimum attained). For LQ with `Q ≻ 0` the hypothesis `min_u g(x,u) ≥ γ‖x‖^p` holds with `p = 2`; with `Q ⪰ 0` singular it can fail (Example 4.2.2).

### DPOC2 Example 4.2.2 — scalar LQ counterexample with q = 0   (T1: LQ3, LQ7)
- **Where:** DPOC2, Example 4.2.2 (Linear-Quadratic Example), printed p. 253 (PDF 38).
- **Setting:** scalar, `x_{k+1} = γx_k + u_k`, `g(x,u) = u²`, `X_0 = {0}`, `γ > 1`.
- **Statement:** `J*(x) ≡ 0`, so `X_0 ≠ {x | J*(x) = 0} = X` and condition (4.33) is violated. `J(x) = (γ² − 1)x²` also solves Bellman's equation `J(x) = min_u {u² + J(γx + u)}`; it is the cost function of `μ(x) = (1 − γ²)x/γ`, which gives the stable closed loop `x_{k+1} = (1/γ)x_k` and "can be verified to be optimal among policies that are linear and yield a stable closed-loop system", but is not optimal (`μ* ≡ 0`). The Riccati equation has two nonnegative solutions "because there is no cost on the state … a consequence of the violation of the standard observability condition". With `g(x,u) = qx² + u²`, `q > 0`, Assumption 4.2.1 holds, Bellman's equation has a unique solution in `𝒥`, and the Riccati equation has a unique positive solution (and also a negative one). **Verification left to the reader / to Vol. I.**

### DPOC2 §4.3 — LQ: value iteration, optimal policy, policy iteration   (T1: LQ1, LQ2, LQ3)
- **Where:** DPOC2, Section 4.3 "Linear-Quadratic Problems and Adaptive DP", printed pp. 264–269 (PDF 49–54), Eqs. (4.44)–(4.53); subsection "Policy Iteration for Undiscounted Problems" pp. 266–268, Eqs. (4.49)–(4.52).
- **Setting / standing assumptions:** matrix case; `x_{k+1} = Ax_k + Bu_k + w_k`; `Q` **positive semidefinite** symmetric n×n, `R` **positive definite** symmetric m×m. Undiscounted case: `α = 1`, deterministic (`w_k = 0`). For the PI subsection: "the controllability and observability assumptions for the pairs `(A, B)` and `(A, C)`", where `Q = CC'` [as printed on p. 265; p. 269 prints `Q = C'C`].
- **Statement:**
  1. (No controllability needed.) `(T^kJ_0)(x) = x'P_kx`, `P_1 = Q`, `P_{k+1} = A'(P_k − P_kB(B'P_kB + R)⁻¹B'P_k)A + Q`; `P_k ⪰ 0`; compactness condition of Prop. 4.1.8 holds, so `T^kJ_0 ↑ J*` and an optimal stationary policy exists.
  2. With `(A,B)` controllable: `P_k → P* ⪰ 0`, `J*(x) = x'P*x` (4.44), `P*` solves `P = A'(P − PB(B'PB + R)⁻¹B'P)A + Q` (4.45). With `(A,C)` observable in addition: `P_k ≻ 0` for large `k`, `P* ≻ 0`, and `P*` is the unique solution of (4.45) among positive semidefinite matrices (by reference to Prop. 3.1.1 of Vol. I).
  3. Optimal policy `μ*(x) = L*x` (4.46), `L* = −(B'P*B + R)⁻¹B'P*A` (4.47); the optimal closed loop is stable if in addition `(A,C)` is observable (reference to Prop. 3.1.1, Vol. I).
  4. Under controllability + observability, Assumption 4.2.1 holds with `X_0 = {0}` (argument given: observability ⇒ `J*(x) > 0` for `x ≠ 0`; follow the optimal policy until close to the origin, then switch to a minimum-cost policy that reaches the origin). Consequently: `J*` is the unique solution of Bellman's equation in `𝒥 = {J ∈ E⁺(X) | J(0) = 0}` (4.48); VI converges to `J*` from any `J ∈ 𝒥`; PI and optimistic PI converge to `J*` (Props. 4.2.3, 4.2.5). The text adds that the controllability and observability assumptions "are necessary" for uniqueness, cf. Example 4.2.2.
  5. **Policy evaluation (LQ1).** For `μ(x) = L_μx`: `J_μ` is the unique solution in `𝒥` of `J_μ(x) = x'(Q + L_μ'RL_μ)x + J_μ((A + BL_μ)x)`, and `J_μ = lim T_μ^kJ_0`; `(T_μ^kJ_0)(x) = x'P_{μ,k}x` with `P_{μ,0} = 0`,
     `P_{μ,k+1} = (A + BL_μ)'P_{μ,k}(A + BL_μ) + Q + L_μ'RL_μ`.
     If the closed loop is "contractive" (eigenvalues of `A + BL_μ` strictly within the unit circle) the iteration "involves a contraction with respect to some norm" and converges to `P_μ`, the unique solution of
     `P_μ = (A + BL_μ)'P_μ(A + BL_μ) + Q + L_μ'RL_μ`  (4.49), and `J_μ(x) = x'P_μx`.
  6. **Policy improvement (LQ2).** `μ̄` minimizes `Q_μ(x,u) = x'Qx + u'Ru + (Ax + Bu)'P_μ(Ax + Bu)` (4.50): `μ̄(x) = L_μ̄x` (4.51), `L_μ̄ = −(B'P_μB + R)⁻¹B'P_μA` (4.52). "Moreover it can be seen that the closed-loop system corresponding to `μ̄` is contractive" — justified only by a parenthetical intuition (the closed loop of `μ` is contractive and `μ̄` is an improved policy). **Not proved.**
  7. **Conclusion (LQ3).** "Under our assumptions", PI started from a linear policy `μ⁰` with stable closed loop generates linear policies `{μ^k}` and gains `L_{μ^k}` that converge to the optimal: `J_{μ^k}(x) ↓ J*(x)` for all `x` (cf. Prop. 4.2.3), and `L_{μ^k} → L*`. (Monotone convergence is **proved** via Prop. 4.2.3; `L_{μ^k} → L*` and stability of each iterate are asserted.)
  8. Discounted case (`0 < α < 1`, stochastic): `P_{k+1} = A'(αP_k − α²P_kB(αB'P_kB + R)⁻¹B'P_k)A + Q`; with `R̃ = R/α`, `Ã = √α A` this is the undiscounted form; `P_k → P* ≻ 0` provided `(Ã,B)` controllable and `(Ã,C)` observable (equivalent to the same for `(A,B)`, `(A,C)`); `J*(x) = x'P*x + (α/(1−α))E{w'P*w}`; `μ*(x) = −α(αB'KB + R)⁻¹B'KAx` [printed with `K` where `P*` is meant].
- **Proof ingredients:** see items; the rigorous backbone is Props. 4.1.8, 4.2.1–4.2.5 and the Vol. I Riccati proposition.
- **Remarks / ambiguities:**
  - `Q = CC'` (p. 265) vs `Q = C'C` (p. 269): typo; `(TJ_0)(x) = min_{u∈ℜⁿ}` should be `ℜᵐ`; `(Ax + bu)` should be `(Ax + Bu)`.
  - Nothing here says `P_μ ≻ 0`; under controllability/observability it follows (transcriber: `x'P_μx = 0` ⇒ `Cx_k = 0`, `L_μx_k = 0` ⇒ `x_k = A^kx`, observability ⇒ `x = 0`), and it is immediate if `Q ≻ 0` (`P_μ ⪰ Q`).
  - Item 5 treats only "contractive" `μ`; no statement is made there about `J_μ` when the closed loop is not contractive.

### DPOC2 Exercise 4.16 — PI for linear-quadratic problems   (T1: LQ1, LQ2, LQ3)
- **Where:** DPOC2, Exercise 4.16, printed p. 343 (PDF 128). Notes on p. 335 (PDF 120): the proposal of PI for infinite horizon LQ problems "is due to Kleinman [Kle68]".
- **Setting:** "the problem of Section 4.2" [stale cross-reference; the statement includes a discount factor `α` and additive constants, i.e. the stochastic/discounted LQ problem of §4.3]; `L_0` an m×n matrix with `(A + BL_0)` having eigenvalues strictly within the unit circle.
- **Statement (exercise, no solution):**
  - (a) `J_{μ_0}(x) = x'K_0x + constant`, `K_0` positive semidefinite symmetric satisfying `K_0 = α(A + BL_0)'K_0(A + BL_0) + Q + L_0'RL_0`.
  - (b) If `μ_1(x)` attains `min_u {u'Ru + α(Ax + Bu)'K_0(Ax + bu)}`, then `J_{μ_1}(x) = x'K_1x + constant ≤ J_{μ_0}(x)` for all `x`, with `K_1` some positive semidefinite symmetric matrix.
  - (c) The PI process yields `{K_k}` with `K_k → K`, the optimal cost matrix.
- **Remarks:** Again no explicit claim that `A + BL_1` is stable, nor `K_{k+1} ⪯ K_k`.

### SOC18 Example 1.1 — the classical hypotheses (stabilizable, detectable) and what fails without detectability   (T1: LQ3, LQ7)
- **Where:** SOC18, Section 1, Example 1.1 (linear-quadratic problem), printed pp. 233–234 (PDF 3–4), Eq. (1.7), Fig. 1, footnote 2; discussion p. 235.
- **Setting / standing assumptions:** matrix case, `x_{k+1} = Ax_k + Bu_k`, `g(x_k,u_k) = x_k'Qx_k + u_k'Ru_k`, `X = ℜⁿ`, `U = ℜᵐ`, `Q` **positive semidefinite** symmetric, `R` **positive definite** symmetric. "Classical results" assume:
  - (a) `(A, B)` is **stabilizable** [there exists a linear policy `μ(x) = Lx` such that `x_{k+1} = (A + BL)x_k` is asymptotically stable];
  - (b) `(A, C)`, where `Q = C'C`, is **detectable** (if `u_k → 0` and `Cx_k → 0` then `x_k → 0`).
- **Statement (by reference to Anderson–Moore [AnM07] and [Ber17, Section 3.1]; not proved in the paper):** under (a), (b): `J*(x) = x'Px` with `P` the unique positive semidefinite solution of
  `P = A'(P − PB(B'PB + R)⁻¹B'P)A + Q`  (1.7);
  VI converges to `J*` from any positive semidefinite quadratic function; **"the PI algorithm, starting from a linear stable policy, yields `J*` and a linear stable optimal policy in the limit as first shown by Kleinman [Kle68]"**.
  Without detectability — scalar `x_{k+1} = γx_k + u_k`, `γ > 1`, `g = u²`: `J* ≡ 0`, `μ* ≡ 0` (not stable); (1.7) becomes `P = γ²P/(P + 1)` with two nonnegative solutions `P* = 0`, `P̂ = γ² − 1`; `Ĵ(x) = P̂x²` is the optimal cost over linear stable control laws; VI `P_{k+1} = γ²P_k/(P_k + 1)` converges to `P̂` from any `P_0 > 0` and stays at 0 from `P_0 = 0`; PI started from a linear stable policy yields `Ĵ` (not `J*`) and the policy `μ̂(x) = ((1 − γ²)/γ)x`. Footnote 2: without stabilizability (`x_{k+1} = γx_k`): `P = γ²P` has the unique solution 0 but `P_{k+1} = γ²P_k` diverges from any `P_0 > 0`.
  Page 235: in the literature (Willems [Wil71], Kucera [Kuc72, Kuc73], Lancaster–Rodman [LaR95]) the "largest" solution of the Riccati equation is called the "stabilizing" solution and the stability of the corresponding policy is shown; the author "could not find an explicit statement" on its optimality within the class of all linear stable policies.
- **Remarks / ambiguities:** The attribution of the discrete-time PI result to Kleinman [Kle68] is loose (Kleinman's paper is continuous-time; RLC2 and ROL20 credit Hewer for discrete time). This is the only local source that states LQ3 under stabilizable + detectable.

### SOC18 Example 3.1 = ADP3 Example 4.5.1 — Q only PSD: largest solution of the Riccati equation, optimality over stable policies   (T1: LQ3, LQ4-adjacent)
- **Where:** SOC18 Example 3.1 (minimum energy stable control of linear systems), printed p. 245 (PDF 15), Eqs. (3.16)–(3.17). Same text in ADP3 Example 4.5.1, printed pp. 298–299 (PDF 314–315), Eqs. (4.70)–(4.71). Underlying results: ADP3 Props. 4.5.1–4.5.4, 4.5.6 (pp. 289–296); PI results ADP3 Props. 4.5.7–4.5.9 (pp. 303–306).
- **Setting / standing assumptions:** matrix case, `(A, B)` stabilizable (ADP3: "there exists at least one linear stable policy"), `Q ⪰ 0` with **no detectability**, `R ≻ 0`. Forcing function `p(x) = ‖x‖²`; "p-stable" policy: `J_π(x_0) < ∞` and `Σ_k p(x_k) < ∞`.
- **Statement:** The δ-perturbed problem (state cost `Q + δI`) has optimal cost `x'P_δx`, `P_δ ≻ 0` the unique positive semidefinite solution of
  `P_δ = A'(P_δ − P_δB(B'P_δB + R)⁻¹B'P_δ)A + Q + δI`  (3.16)/(4.70).
  The optimal cost over p-stable policies is `Ĵ_p(x) = x'P̂x`, `P̂ = lim_{δ↓0} P_δ ⪰ 0`, and `P̂` solves the unperturbed Riccati equation. `P̂` is the **largest solution among positive semidefinite matrices**. Any stable stationary policy `μ̂` that is optimal among stable policies satisfies `(R + B'P̂B)μ̂(x) = −B'P̂Ax` (3.17)/(4.71); "in the absence of additional conditions, it is possible that some policies `μ̂` that solve (3.17) are p-unstable". If `(A,B)` is not stabilizable, `P_δ` may not exist (`n = 1, A = 2, B = 0, Q = R = 1`).
  **Proved** as a corollary of the general propositions (perturbation argument).
- **Remarks:** For the project (`Q ≻ 0`) `P̂ = P* = K*` and "p-stable" = Schur stable for linear policies. ADP3 Prop. 4.5.7 (p. 303): if `J* = Ĵ⁺` (terminating policies suffice), standard PI satisfies `J_{μ^k} ↓ J*`; ADP3 p. 297 lists "linear-quadratic problems under the classical conditions of controllability and observability" as an instance of `J* = Ĵ⁺`.

### ADP3 §3.5.4 — LQ in the semicontractive framework   (T1: LQ1, LQ3)
- **Where:** ADP3, Section 3.5.4 "Linear-Quadratic Optimal Control", printed pp. 205–207 (PDF 221–223).
- **Setting / standing assumptions:** matrix case, `Q` **positive semidefinite** symmetric, `R` **positive definite** symmetric; **assumed: there exists at least one linear stable policy** (`A + BL` has eigenvalues strictly within the unit circle).
- **Statement:**
  - "Well-known" (by reference to [AnM79], [Ber17a, Section 3.1]): if `Q` is **positive definite**, the Riccati equation `P = A'(P − PB(B'PB + R)⁻¹B'P)A + Q` has a unique solution `P*` within the class of positive semidefinite symmetric matrices, `J*(x) = x'P*x`, and there is a unique optimal policy, which is linear stable: `μ*(x) = Lx`, `L = −(B'P*B + R)⁻¹B'P*A`. This extends to `Q ⪰ 0` under a "detectability" condition.
  - **Proved in text:** every linear stable policy is S-regular for `S = {J | J(x) = x'Px, P ⪰ 0}`, because for quadratic `J(x) = x'Px` the k-stage costs `(T_μ^kJ)(x)` and `(T_μ^kJ̄)(x)` (`J̄ ≡ 0`) differ by `x'(A + BL)^k' P (A + BL)^k x`, which vanishes as `k → ∞`.
  - Perturbation (`Q → Q + δI`): `J*_S` equals the optimal cost `Ĵ` over linear stable policies, `Ĵ(x) = x'P̂x`, `P̂ = lim_{δ→0} P*_δ` (via Prop. 3.4.1).
- **Remarks:** In this statement "Q positive definite + existence of a linear stable policy" is exactly the project's working hypothesis set (with `R ≻ 0`).

### ADP3 §3.1.4 — scalar LQ with zero state cost: VI and PI behavior   (T1: LQ1, LQ2, LQ3)
- **Where:** ADP3, Section 3.1.4 "Linear-Quadratic Problems", printed pp. 134–139 (PDF 150–155), Eqs. (3.5)–(3.6), Fig. 3.1.4.
- **Setting:** scalar, `x_{k+1} = γx_k + u_k`, cost per stage `u²`, `γ > 1`; `S = {J | J(x) = px², p ≥ 0}`; `ℒ` = linear policies `μ(x) = rx` with `|γ + r| < 1`.
- **Statement (all verified in the text):**
  - `J_μ(x_0) = Σ_k r²(γ + r)^{2k}x_0² = (r²/(1 − (γ + r)²))x_0²` for `μ ∈ ℒ`  (3.5).
  - `(TJ)(x) = (pγ²/(1 + p))x²` for `J(x) = px²`, minimizer `u* = −(pγ/(1 + p))x`  (3.6). Fixed points within `S`: `p = 0` and `p = γ² − 1`.
  - `Ĵ(x) = (γ² − 1)x²` is the optimal cost over `ℒ`, attained by `μ̂(x) = ((1 − γ²)/γ)x`.
  - VI: `p_{k+1} = p_kγ²/(1 + p_k)` → `γ² − 1` from any `p_0 > 0`.
  - `T_μ^kJ → J_μ` for all `μ ∈ ℒ`, `J ∈ S`; `J_μ = T_μJ_μ`.
  - **PI from a linear stable policy generates linear stable policies** with `J_{μ^k} ≥ TJ_{μ^k} ≥ J_{μ^{k+1}} ≥ Ĵ`, and `J_{μ^k}` converges monotonically to `Ĵ` (not to `J* ≡ 0`). The stability step: `J_{μ⁰} ≥ TJ_{μ⁰} ≥ J_{μ¹} ≥ Ĵ` and "it can be verified that `μ¹` is a nonzero linear policy, so the preceding relation implies that `μ¹` is linear stable".
  - With cost `δx² + u²`, `δ > 0`, Bellman's equation has a unique solution within the positive semidefinite quadratics.
- **Proof ingredients:** monotonicity chain `J_{μ⁰} = T_{μ⁰}J_{μ⁰} ≥ TJ_{μ⁰} = T_{μ¹}J_{μ⁰} ≥ T_{μ¹}^kJ_{μ⁰} ≥ T^kĴ = Ĵ`; `Ĵ` is the only fixed point of `T` in the range `[Ĵ, ∞)` within `S`.
- **Remarks:** Same example in LAZ §4.8 (pp. 99–100) with general `a, b, r`: `F(K) = a²rK/(r + b²K)`, solutions `K* = 0`, `K̂ = r(a² − 1)/b²`, `|a| > 1`.

### LAZ Example 2.1.1 — multidimensional LQ problem, Riccati operator F   (T1: LQ3, LQ6)
- **Where:** LAZ, Section 2.1, Example 2.1.1 (Linear Quadratic Problems) and its continuation, printed pp. 22, 24–25 (PDF 35, 37–38), Eqs. (2.5)–(2.6), (2.11)–(2.16), two footnotes on p. 25.
- **Setting / standing assumptions:** matrix case, `x_{k+1} = Ax_k + Bu_k` (2.5), `g(x,u) = x'Qx + u'Ru` (2.6), `Q` and `R` **positive definite** symmetric, no control constraints; plus "an additional controllability assumption on the system (2.5); see [Ber17a], Section 3.1".
- **Statement (all by reference: "well known … given with proofs in several control theory texts", [Ber17a] Ch. 3, [Ber12] Ch. 4):**
  - Bellman equation `J(x) = min_{u∈ℜᵐ} {x'Qx + u'Ru + J(Ax + Bu)}` (2.11) has a unique solution within the quadratic functions `J(x) = x'Kx` (2.12) with `K` positive semidefinite symmetric; it is `J*(x) = x'K*x` (2.13).
  - `K* ` solves `K = F(K)` (2.14), with `F(K) = A'(K − KB(B'KB + R)⁻¹B'K)A + Q` (2.15) "defined over symmetric matrices `K`".
  - `μ*(x) = Lx`, `L = −(B'K*B + R)⁻¹B'K*A`.
  - VI on quadratics: `J_{k+1}(x) = x'K_{k+1}x`, `K_{k+1} = F(K_k)` (2.16), converging to `K*` from any positive semidefinite symmetric `K_0` "under the assumptions mentioned earlier". PI "also has favorable convergence properties (under the same assumptions)".
  - `K = F(K)` is the Riccati equation = Bellman equation restricted to quadratic functions; it "can be shown to have solutions other than `K*` (which necessarily are not positive definite symmetric)".
  - Footnote: the formulas hold when positive definiteness of `Q` is replaced by weaker conditions, "but … some condition on `Q` is needed".
- **Remarks / ambiguities:** `F` is defined "over symmetric matrices" without restricting to `B'KB + R` invertible. No matrix PI statement beyond "favorable convergence properties".

### LAZ §4.1–4.3 = RLC2 §1.5 — scalar formulas: Riccati operator, policy cost, value iteration   (T1: LQ1, LQ3, LQ7)
- **Where:** LAZ Chapter 4, printed pp. 82–87 (PDF 95–100), Eqs. (4.1)–(4.7), Figs. 4.1.1, 4.1.2, 4.3.1, boxed table p. 85. RLC2 Section 1.5, printed pp. 57–62 (PDF 77–82), Eqs. (1.38)–(1.53), Figs. 1.5.1–1.5.3, 1.5.6, boxed table p. 68.
- **Setting / standing assumptions:** **scalar only.** `x_{k+1} = ax_k + bu_k`, cost `Σ_{k=0}^∞ (qx_k² + ru_k²)`, `a, b, q, r` scalars with `b ≠ 0`, `q > 0`, `r > 0`. LAZ p. 82: the insights "can be verified computationally (and also with some analysis)" to be "generally correct for the multidimensional case … where the state cost weighting matrix `Q` is positive definite"; RLC2 p. 57: the analysis "generalizes to multidimensional linear quadratic problems and beyond, but requires a more demanding mathematical treatment".
- **Statement:**
  - `J*(x) = K*x²` (4.1); `K = F(K)` (4.2), `F(K) = a²rK/(r + b²K) + q` (4.3). `K*` is the unique solution within the nonnegative real line; there is a second, negative solution `K̄`. `F` is concave and monotonically increasing on `(−r/b², ∞)` and "flattens out" as `K → ∞` (asymptote `a²r/b² + q`) — from Fig. 4.1.1.
  - `μ*(x) = L*x`, `L* = −abK*/(r + b²K*)` (4.4).
  - Linear policy `μ(x) = Lx`: closed loop `x_{k+1} = (a + bL)x_k = (a + bL)^{k+1}x_0`; `J_μ(x_0) = Σ_k (q(a + bL)^{2k}x_0² + rL²(a + bL)^{2k}x_0²) = lim_N Σ_{k=0}^{N−1} (q + rL²)(a + bL)^{2k}x_0²`. If `|a + bL| < 1`: `J_μ(x) = K_Lx²`, `K_L = (q + rL²)/(1 − (a + bL)²)` (4.5). If `|a + bL| ≥ 1`: `J_μ(x_0) = ∞` for all `x_0 ≠ 0`.
  - `K_L` is the unique solution of `K = F_L(K)` (4.6), `F_L(K) = (a + bL)²K + q + rL²` (4.7). When `|a + bL| > 1` the equation `K = F_L(K)` has the negative solution `(q + rL²)/(1 − (a + bL)²)`, unrelated to the cost.
  - RLC2 (1.52)–(1.53): `F(K) = min_{L∈ℜ} F_L(K)`; the minimizing `L` for fixed `K̃` is `L̃ = −abK̃/(r + b²K̃)` and the graph of `F_{L̃}` is tangent to the graph of `F` at `K̃` (Fig. 1.5.6). RLC2 (1.47)–(1.48): for `K ≥ 0` the minimization in Bellman's equation is of a positive definite quadratic in `u`, with `L_K = −abK/(r + b²K)`, and the minimized expression equals `(q + rL_K² + K(a + bL_K)²)x² = F(K)x²`.
  - VI `K_{k+1} = F(K_k)` converges to `K*` from anywhere in `(K̄, ∞)`, in particular from any `K_0 ≥ 0`; from `−r/b² < K_0 ≤ K̄` it converges to `K̄`; for `K_0 ≤ −r/b²`, `(TJ_0)(x) = −∞` and the algorithm is undefined.
  - **Status:** formulas (4.5)–(4.7) are derived in the text ("straightforward calculation"); uniqueness of the positive root and VI convergence are **argued graphically** (figures).
- **Remarks / ambiguities:** The table on LAZ p. 85 / RLC2 p. 68 is the scalar dictionary for the project's `F`, `F_L`, `L⁺(K)`, `K_L`.

### LAZ §4.4 (and RLC2 Exercise 1.7) — one-step lookahead is a Newton step for the Riccati equation (scalar, proved)   (T1: LQ6, LQ5)
- **Where:** LAZ, Section 4.4 "One-Step and Multistep Lookahead — Newton Step Interpretations", printed pp. 86–91 (PDF 99–104), Eqs. (4.8)–(4.18), Figs. 4.4.1–4.4.2. RLC2 Exercise 1.7 "Newton's Method for Solving the Riccati Equation", printed pp. 159–161 (PDF 179–181), Eqs. (1.104)–(1.111), same proof; RLC2 text pp. 64–68 (graphical version, Fig. 1.5.7).
- **Setting / standing assumptions:** **scalar**, `b ≠ 0, q > 0, r > 0`; terminal cost `J̃(x) = K̃x²`, "assuming that `K̃` belongs to the region of stability".
- **Statement:**
  - One-step lookahead policy: `μ̃(x) ∈ arg min_u [qx² + ru² + K̃(ax + bu)²]`, giving `μ̃(x) = L̃x`, `L̃ = −abK̃/(r + b²K̃)` (4.9), with cost coefficient `K_{L̃} = (q + rL̃²)/(1 − (a + bL̃)²)` (4.10). The policy is **not stable if `|a + bL̃| ≥ 1`, equivalently `|a − ab²K̃/(r + b²K̃)| ≥ 1`.**
  - With `H(K) = K − a²rK/(r + b²K) − q` (4.11) and classical Newton `K_{k+1} = K_k − (∂H(K_k)/∂K)⁻¹H(K_k)` (4.12): **for all `K` that lead to a stable one-step lookahead policy,**
    `K_L = K − (∂H(K)/∂K)⁻¹H(K)`  (4.13),
    where `K_L = (q + rL²)/(1 − (a + bL)²)` (4.14), `L = −abK/(r + b²K)` (4.15). **Proved analytically.**
  - Quadratic rate ("an important consequence … classical quadratic convergence rate result"): there exist an open interval containing `K*` and a constant `c > 0` such that for all `K̃` in the interval `|K_{L̃} − K*| ≤ c|K̃ − K*|²` (4.8). Derived from (4.13) "from classical calculus results on Newton's method".
  - ℓ-step lookahead: linearize at `K_{ℓ−1} = F^{ℓ−1}(K̃)`; then `|K_{L̃} − K*| ≤ c|F^{ℓ−1}(K̃) − K*|²` (p. 91; RLC2 Exercise 1.7(c)).
  - **Explicitly unproved** (p. 89): "if `K̂` is a scalar that lies strictly within the region of stability, i.e. `|a − ab²K̂/(r + b²K̂)| < 1`, then there exists a constant `c > 0` such that all `K̃ ≥ K̂` satisfy Eq. (4.8). This result will not be proved here, but follows from the line of convergence analysis of Newton's method, which is given in the Appendix."
- **Proof ingredients (of (4.13)):** express everything through `L`: `K = −rL/(b(a + bL))` (4.16); `H(K) = −rL/(b(a + bL)) + arL/b − q` (4.17); `∂H(K)/∂K = 1 − a²r²/(r + b²K)² = 1 − (a + bL)²` (4.18); substitute into (4.13) and check the resulting identity in `L`: `q + rL² = −rL(1 − (a + bL)²)/(b(a + bL)) + rL/(b(a + bL)) − arL/b + q`.
- **Remarks / ambiguities:**
  - The proof ends with "we have thus shown that `K_L` is related to `K` by the Newton step formula (4.13) for all `K`" although (4.13) was announced only for `K` with a stable lookahead policy; as an algebraic identity it holds wherever both sides are defined, but `K_L` is the cost coefficient only when `|a + bL| < 1`.
  - (4.16) needs `a + bL ≠ 0` and is not a reparametrization when `a = 0` (then `L ≡ 0`); the result itself is still true for `a = 0` (`F ≡ q`, Newton step gives `q = K_L`). The standing assumptions do not exclude `a = 0`.
  - (4.18) gives the slope of the Riccati operator: `F'(K) = a²r²/(r + b²K)² = (a + bL_K)²`. This is the scalar form of "the derivative of `F` at `K` is the closed-loop operator of the lookahead policy".
  - `(a + bL_K) = ar/(r + b²K)`.

### LAZ §4.6 = RLC2 §1.5.2 — rollout and policy iteration for the scalar LQ problem; quadratic convergence claim   (T1: LQ2, LQ3, LQ5)
- **Where:** LAZ Section 4.6, printed pp. 94–96 (PDF 107–109), Eqs. (4.23)–(4.25), Fig. 4.6.1. RLC2 Section 1.5.2, printed pp. 70–72 (PDF 90–92), Eqs. (1.54)–(1.56), Fig. 1.5.10.
- **Setting:** **scalar**, `b ≠ 0, q > 0, r > 0`; starting linear policy `μ⁰(x) = L_0x` with `|a + bL_0| < 1` (required "to keep the state bounded and the corresponding costs `J_{μ⁰}(x)` finite").
- **Statement:**
  - Policy evaluation: `J_{μ⁰}(x) = K_0x²` (4.24), `K_0 = (q + rL_0²)/(1 − (a + bL_0)²)` (4.25).
  - Policy improvement: `μ¹(x) ∈ arg min_u [qx² + ru² + K_0(ax + bu)²]`, so `μ¹(x) = L_1x`, `L_1 = −abK_0/(r + b²K_0)`.
  - Stability of `μ¹`: "it can also be verified"; intuitive argument: `J_{μ¹}(x) ≤ J_{μ⁰}(x)` for all `x`, so `J_{μ¹}` is finite, "which implies stability of `μ¹`". RLC2 p. 71: `J_μ̃(x) ≤ J_μ(x)` "can be seen from the figure".
  - PI: `μ^k(x) = L_kx`, `L_{k+1} = −abK_k/(r + b²K_k)`, `K_k = (q + rL_k²)/(1 − (a + bL_k)²)`, `J_{μ^k}(x) = K_kx²`; all `μ^k` are linear stable.
  - "Part of the classical linear quadratic theory": `J_{μ^k} → J*` and `{μ^k}` converges to the optimal policy, assuming the initial policy is linear and stable.
  - **Quadratic rate:** "there exists a constant `c` such that `|K_{k+1} − K*| ≤ c|K_k − K*|²` for all `k`, assuming that the initial policy is linear and stable." Justification given: "as shown earlier" (i.e. (4.8)/(4.13)) and attribution: "proved by Kleinman [Kle68] for the continuous time version of the linear quadratic problem, and it was extended later to more general problems"; "for a recent proof of the quadratic convergence for linear discrete-time quadratic problems, see Lopez, Alsalti, and Muller [LAM21]". RLC2 p. 72 adds: Kleinman's result is for the continuous-time **multidimensional** problem; Kleinman credits Bellman and Kalaba [BeK65] for the one-dimensional version.
- **Remarks / ambiguities:** The "for all `k`" quadratic bound with a single `c` is stronger than the local estimate (4.8) that was actually derived; it needs in addition `K_k ≥ K*` and the unproved "all `K̃ ≥ K̂`" statement of p. 89 (or a direct computation, see LQ5 status). No matrix statement.

### LAZ §3.4 / NM22 §3.3 / ADP3 §1.3.3 / ROL20 §§1.3, 1.6 / RLC2 §1.8 — policy iteration as Newton's method: abstract statement and attributions   (T1: LQ5, LQ6, LQ8)
- **Where:** LAZ Section 3.4, printed pp. 50–53 (PDF 63–66), Eqs. (3.13)–(3.16), Fig. 3.4.2. NM22 Section 3.3, pp. 16–17, Eqs. (19)–(22), Fig. 14, footnote 12. ADP3 Section 1.3.3, printed pp. 38–41 (PDF 54–57), Eqs. (1.34)–(1.37), Fig. 1.3.8. ROL20 p. 55 (PDF 70; text layer only) and Notes p. 95 (PDF 110). RLC2 Notes p. 144 (PDF 164).
- **Setting:** abstract DP operators `T`, `T_μ` (monotone; `T_μ` linear; `(TJ)(x)` concave in `J`).
- **Statement:**
  - PI in operator form: policy evaluation `J_{μ^k} = T_{μ^k}J_{μ^k}` (3.15)/(21)/(1.36); policy improvement `T_{μ^{k+1}}J_{μ^k} = TJ_{μ^k}` (3.16)/(22)/(1.37). The improvement step "is the Newton step starting from `J_{μ^k}`"; `J_{μ^{k+1}}` solves the linearized equation `J = T_{μ^{k+1}}J`. Fig. caption: in PI the Newton step always starts at `J_μ`, which satisfies `J_μ ≥ J*` and `TJ_μ ≤ J_μ`. **Illustrated graphically, not proved as a theorem.**
  - Each PI iteration "starts with a stable policy … and generates another stable policy"; `J_μ̃(x) ≤ J_μ(x)` "is generally expected (and can be proved under mild conditions)".
  - **Attributions:** the Newton interpretation of PI goes back to Kleinman [Klei68]/[48] for linear quadratic problems (part of his MIT thesis [Kle67], supervised by M. Athans; Kleinman credits Bellman–Kalaba [BeK65] for the one-dimensional version) and to Pollatschek–Avi-Itzhak [PoA69] for finite-state discounted and Markov game problems. "Subsequent works, which discuss algorithmic variations and approximations, include Hewer [Hew71] …". NM22 p. 17: "For a recent proof of quadratic convergence for linear discrete-time quadratic problems, see Lopez, Alsalti, and Muller [64]."
  - ROL20 p. 95: the connection of PI with Newton's method for LQ "and its quadratic convergence rate was first derived by Kleinman [Kle68] for continuous-time problems (the corresponding discrete-time result was given by Hewer [Hew71])". ROL20 p. 55 (text layer): PI "converges quadratically for linear quadratic problems (its iteration error is proportional to the square of the preceding iteration error)".
  - RLC2 p. 144: "Kleinman's work focused on continuous-time linear quadratic problems (see Hewer [Hew71] for the discrete-time case)."
- **Remarks:** This is all the local library says about LQ8 and about Hewer: attributions, no statement of either theorem.

### NM22 §3.1 / ADP3 §1.3.2 — approximation in value space as a Newton step (abstract)   (T1: LQ6)
- **Where:** NM22 Section 3.1, pp. 12–14, Eq. (17), Figs. 9–10, footnote 10. ADP3 Section 1.3.2, printed pp. 35–38 (PDF 51–54), Figs. 1.3.6–1.3.7. LAZ Section 3.2 (same material).
- **Setting:** abstract; `T` and `T_μ` monotone, `T_μ` linear, `(TJ)(x)` concave in `J` for each `x`.
- **Statement:** For given `J̃`, a one-step lookahead policy `μ̃` is characterized by `T_μ̃J̃ = TJ̃`. For each `x`, the hyperplane `H_μ̃(x) = {(J, ξ) | (T_μ̃J)(x) = ξ}` (17) supports from above the hypograph `{(J, ξ) | (TJ)(x) ≥ ξ}` at `(J̃, (T_μ̃J̃)(x))` and defines a subgradient of `(TJ)(x)` at `J̃`; `μ̃` need not be unique. Hence `J = T_μ̃J` is a (pointwise) linearization of `J = TJ` at `J̃`, and "the Newton iterate at `J̃` is `J_μ̃`, the solution of the linearized equation `J = T_μ̃J`". ℓ-step lookahead = Newton step from `T^{ℓ−1}J̃`. Suggested consequence (NM22 p. 8): `lim_{J̃→J*} (J_μ̃(x) − J*(x))/(J̃(x) − J*(x)) = 0`, "a plausible result, which likely holds under appropriate conditions".
- **Proof ingredients:** geometric (supporting hyperplane of a concave function); no convergence theorem at this level of generality.
- **Remarks:** The "expanded view of the Newton iteration" covers nondifferentiable `T`; the rigorous local theory is the appendix proposition below.

### LAZ Prop. A.1 = NM22 Prop. 1 — local quadratic convergence of Newton's method (differentiable case)   (T1: LQ5, LQ6)
- **Where:** LAZ Appendix A.1, Proposition A.1, printed p. 205 (PDF 218), proof p. 206; Eqs. (A.1)–(A.3). NM22 Appendix, Proposition 1, p. 31, proof pp. 31–32, Eqs. (37)–(40).
- **Setting:** `H : ℜⁿ → ℜⁿ`, `y*` with `H(y*) = 0`; `S_δ = {y | ‖y − y*‖ < δ}` (Euclidean norm). Assume that within some sphere `S_δ̄`: `H` is continuously differentiable, `∇H(y*)` is invertible, `‖(∇H(y)')⁻¹‖ ≤ B` for all `y ∈ S_δ̄`, and for some `L > 0`, `‖∇H(x) − ∇H(y)‖ ≤ L‖x − y‖` for all `x, y ∈ S_δ̄` (A.2)/(38). (`∇H` has the gradients of the components as columns; `∇H(y)'` is the Jacobian.)
- **Statement (proved):** there exists `δ ∈ (0, δ̄]` such that if `y_0 ∈ S_δ`, the sequence `y_{k+1} = y_k − (∇H(y_k)')⁻¹H(y_k)` stays in `S_δ` and converges monotonically to `y*`: `‖y_k − y*‖ → 0`, `‖y_{k+1} − y*‖ ≤ ‖y_k − y*‖`. Moreover
  `‖y_{k+1} − y*‖ ≤ (LB/2)‖y_k − y*‖²,  k = 0, 1, ….`  (A.3)/(40)
- **Proof ingredients:** `H(y_k) = ∫₀¹ ∇H(y* + t(y_k − y*))' dt (y_k − y*)`; bound `‖(∇H(y_k)')⁻¹ ∫₀¹ [∇H(y_k)' − ∇H(y* + t(y_k − y*))'] dt (y_k − y*)‖ ≤ B ∫₀¹ Lt‖y_k − y*‖ dt ‖y_k − y*‖`; choose `δ` with `LBδ < 1` so the error halves.
- **Remarks:** Fixed-point form: with `H(y) = G(y) − y`, the step solves `y_{k+1} = G(y_k) + ∇G(y_k)'(y_{k+1} − y_k)`. Appendix A.2 (LAZ pp. 207–210; NM22 pp. 32–33, Eqs. (41)–(42)) extends to `H_i(y) = min_{u=1,…,m} H_{i,u}(y)` (finite control set). Neither covers the LQ Bellman operator directly (continuous control space); for LQ one applies Prop. A.1 to `H(K) = K − F(K)` on the space of symmetric matrices. The appendix "does not use the concavity and monotonicity properties of `T`".

### LAZ §3.3 = NM22 §3.2 — region of stability: definition and general facts   (T1: LQ7)
- **Where:** LAZ Section 3.3, printed pp. 46–50 (PDF 59–63), Eqs. (3.10)–(3.12), Figs. 3.3.1–3.3.2. NM22 Section 3.2, pp. 14–16, Eq. (18), Figs. 11–12, footnote 11. RLC2 Exercise 1.9, printed p. 162 (PDF 182). ROL20 Exercises 5.1–5.2, printed pp. 441–443 (PDF 456–458), Figs. 5.9.1–5.9.2.
- **Setting / standing assumptions:** problems with a cost-free termination state `t` and cost per stage positive outside `t`. A policy `μ` is *unstable* if `J_μ(x) = ∞` for some `x`, *stable* if `J_μ(x) < ∞` for all `x`. For the facts below: `E{g(x,u,w)} ≥ 0` and `J*` real-valued.
- **Statement:**
  - **Definition.** The *region of stability* is the set of cost function approximations `J̃ ∈ R(X)` for which the corresponding one-step or multistep lookahead policies `μ̃` are stable. Fig. 3.3.1: for one-step lookahead it is the set of `J̃` such that `μ̃` with `T_μ̃J̃ = TJ̃` satisfies `J_μ̃(x) < ∞` for all `x`; for ℓ-step lookahead, `μ̃` with `T^ℓJ̃ = T_μ̃T^{ℓ−1}J̃`. For discounted problems with bounded cost per stage every policy is stable; in general the region "may be a strict subset of the set of real-valued functions".
  - If `J̃` is outside the region and `μ̃` is the corresponding unstable policy, `J = T_μ̃J` may still have real-valued solutions, none equal to `J_μ̃`. Footnote: for the undiscounted positive cost deterministic problem, if `μ` is stable then `J_μ` is the "smallest" solution of `J = T_μJ` among nonnegative real-valued functions, and under mild assumptions the unique solution among nonnegative real-valued `J` with `J(t) = 0` ([Ber17b]); if `μ` is unstable, `J = T_μJ` has no solution among nonnegative real-valued functions.
  - Multistep: "the region of stability of the ℓ-step lookahead controller `μ̃` depends on ℓ, and tends to become larger as ℓ increases" (reason: ℓ-step lookahead with `J̃` = one-step lookahead with `T^{ℓ−1}J̃`, which tends to be closer to `J*`, assuming VI converges). **Graphical / heuristic.**
  - **Conjecture** (from Fig. 3.3.2): if `T^kJ̃ → J*` for all `0 ≤ J̃ ≤ J*`, then `T^{ℓ−1}J̃` belongs to the region of stability for sufficiently large ℓ. "This conjecture is generally true, but requires that, in addition to `J*`, all functions `J̃` within a neighborhood of `J*` belong to the region of stability."
  - **Fact (proved in text, modulo the cited result [Ber12, Prop. 4.1.4(a)]):** the region of stability includes all real-valued nonnegative `J̃` such that `TJ̃ ≤ J̃` (3.10)/(18). Argument: `T_μ̃J̃ = TJ̃ ≤ J̃` ⇒ `T_μ̃^{k+1}J̃ ≤ T_μ̃^kJ̃`, the limit `J_∞` satisfies `J_μ̃ ≤ J_∞ ≤ J̃` (using `0 ≤ J̃`), hence `J_μ̃ ≤ J̃` is real-valued. "A known result in specific contexts, such as MPC" (Rawlings–Mayne–Diehl, Sec. 2.4).
  - Special case `J̃ = J_μ`, `μ` stable: `TJ_μ ≤ T_μJ_μ = J_μ`, so **rollout with a stable policy yields a stable lookahead policy**. "It also suggests that if `μ` is stable, then `T_μ^mJ̃` belongs to the region of stability for sufficiently large `m`."
  - LAZ only (pp. 49–50): β-amplified operator `(T_{μ,β}J)(x) = E{βg(x,μ(x),w) + αJ(f(x,μ(x),w))}`, `β > 1`; `J_{μ,β} = βJ_μ` is its fixed point and `J_{μ,β} = T_{μ,β}J_{μ,β} ≥ T_μJ_{μ,β} ≥ TJ_{μ,β}` (3.11), so `J_{μ,β}` is in the region. If `C = min_{x≠t} E{g(x,μ(x),w)} > 0`, any `Ĵ ∈ R(X)` with `Ĵ(t) = 0` and `max_x |Ĵ(x) − J_{μ,β}(x)| ≤ δ` (3.12), `δ = (β − 1)C/(1 + α)`, satisfies `TĴ ≤ Ĵ` (proved, p. 50). Similarly `J*_β = βJ*` satisfies `TJ*_β ≤ J*_β`.
  - ROL20 Exercise 5.1 (deterministic, `g ≥ 0`): (a) `TJ̃ ≤ J̃`, `J̃ ≥ 0` real-valued ⇒ `J_μ̃(x) < ∞` (hint as above); remark attached to Fig. 5.9.1: the region of stability includes the set `{J | TJ ≤ J}`; "in this figure, the latter set is the set of `J ≥ J*`, **but this is not generally true**"; sequential improvement holds for `J = J_μ` with `J_μ` real-valued. (b) [exercise] for the LQ problem of Example 1.3.3 (`x_{k+1} = x_k + bu_k`, cost `x² + ru²`) and `J̃(x) = Kx²`: the region of stability "includes all `J̃` with `K` positive", the region of instability "includes all `J̃` with `K` nonpositive". (d) [exercise] multistep lookahead reduces the instability region (hint: the slope of the components of `T^ℓJ` is monotonically nonincreasing in ℓ). Exercise 5.2: with truncated rollout by a stable policy, for combined length ℓ + m large enough the rollout policy is stable, "assume that `J*` is in the interior of the stability region".
  - RLC2 Exercise 1.9: "For ℓ ≥ 1, the ℓ-step region of stability is the set of cost function approximations `J̃` for which the corresponding ℓ-step lookahead policy is stable. Generally, the ℓ-step region of stability expands as ℓ increases." Shortest-path example (one state, stay at cost ε or terminate at cost 1): the one-step region is `{J̃(1) > 1 − ε}`, the ℓ-step region `{J̃(1) > 1 − ℓε}`.
- **Remarks / ambiguities:** The only general *theorem-level* statement is the sufficient condition `TJ̃ ≤ J̃`, `J̃ ≥ 0`. Everything about the dependence on ℓ and on truncated rollout is heuristic/graphical or conditional on `J*` being interior to the region. The definition is via finiteness of cost, not via Schur stability.

### LAZ §4.4, Ex. A.3.1; RLC2 §1.5.1, Ex. 1.5.1, Exercises 1.2, 1.8 — region of stability of the scalar LQ problem   (T1: LQ7)
- **Where:** LAZ p. 88 (PDF 101); LAZ Example A.3.1 "One-Dimensional Linear Quadratic Problem", printed pp. 211–212 (PDF 224–225), Eq. (A.8), Fig. A.3. RLC2 subsection "Region of Stability", printed pp. 68–69 (PDF 88–89), Fig. 1.5.9, Fig. 1.5.8 caption p. 67; RLC2 Example 1.5.1, printed pp. 77–78 (PDF 97–98), Eq. (1.60), Fig. 1.5.15; RLC2 Exercise 1.2(d) p. 153, Exercise 1.8 p. 161, Fig. 1.8.5.
- **Setting:** **scalar**, `b ≠ 0, q > 0, r > 0`; `J̃(x) = K̃x²`.
- **Statement:**
  - Instability criterion (LAZ p. 88): the one-step lookahead policy is not stable iff `|a − ab²K̃/(r + b²K̃)| ≥ 1`.
  - **Definition (RLC2 p. 68–69):** the region of stability is "the set of `K ≥ 0` such that `|a + bL_K| < 1`", `L_K = −abK/(r + b²K)`.
  - **Shape:** "for our one-dimensional problem, the region of stability is the interval `(K_S, ∞)` that is characterized by the single point `K_S` where `F` has derivative equal to 1" (RLC2 p. 69, Fig. 1.5.9). LAZ Example A.3.1: the region is "some open interval of the form `(S, ∞)`", with `S` "the boundary of the region of stability, i.e., the value of `K` at which the derivative of `F` with respect to `K` is equal to 1": `∂F(K)/∂K |_{K=S} = 1`.
  - **Region of stability = region of convergence of Newton's method** (RLC2 p. 69): "the set of starting points `K` for which Newton's method, applied to the Riccati equation `F = F(K)` [sic], converges to `K*` asymptotically, and with a quadratic convergence rate (asymptotically as `K → K*`)". **Asserted with a figure, not proved.**
  - Contraction on the region (LAZ Ex. A.3.1): `F` is a contraction on any interval `[S̄, ∞)` with `S̄ > S`, with modulus `α = ∂F(K)/∂K |_{K=S̄}`, `0 < α < 1`, since `F'` is positive and monotonically decreasing to 0 as `K → ∞`. Global bound `K_μ̃ − K* ≤ (2α/(1 − α))|K̃ − K*|` (A.8)/(1.60) vs. the actual Newton-step error (figure).
  - **Numerical instance:** `a = 2, b = 2, q = 1, r = 5`: `K* = 5`, region of stability `(S, ∞)` with `S = 1.25`. Observation: `K_μ̃ − K*` is much smaller for `K̃ > K*` than for `K̃ < K*` because the slope of `F` decreases as `K` increases.
  - Multistep (RLC2 p. 69, Fig. 1.5.8 caption): "For multidimensional problems, the region of stability may not be characterized as easily. Still, however, it is generally true that the region of stability is enlarged as the length of the lookahead increases." With increased lookahead the effective starting point `F^{ℓ−1}(K̃)` "is pushed more and more within the region of stability"; "**for any given `K ≥ 0`, the corresponding ℓ-step lookahead policy will be stable for all ℓ larger than some threshold**". **Graphical.**
  - Exercises (no solutions): RLC2 1.8 (`a = 2, b = 1, q = 1, r = 1`): plot the regions for 1-, 2-, 4-step lookahead; verify that longer lookahead expands the region and that the performance error increases sharply as `K̃` approaches the boundary; 1.8(c): "verify that for a system that is already stable (`|a| < 1`), the region of stability includes the entire nonnegative axis". RLC2 1.7(b): "What happens when `K` lies outside the region of stability?"
- **Remarks / ambiguities:**
  - No source prints the closed form of `S`. `[TRANSCRIBER]` From (4.18), `F'(K) = a²r²/(r + b²K)²`, so on the branch `K > −r/b²`: `F'(K) = 1 ⇔ K = r(|a| − 1)/b²`, and `|a + bL_K| = |a|r/(r + b²K) < 1 ⇔ K > r(|a| − 1)/b²`. Hence `S = K_S = r(|a| − 1)/b²`; check: `a = 2, b = 2, r = 5` gives `1.25` ✓; `a = 1` gives `S = 0`, consistent with ROL20 Exercise 5.1(b); `|a| < 1` gives `S < 0`, consistent with RLC2 Exercise 1.8(c). `S` does not depend on `q`. Also `K* > S` always when `q > 0` (since `F'(K*) < 1`).
  - With the RLC2 definition (set of `K ≥ 0`) the region is `[0, ∞) ∩ (S, ∞)`; the "interval `(K_S, ∞)`" wording ignores the case `K_S < 0`.
  - On the other branch (`K < −r/b²`, where `r + b²K < 0` and the lookahead "minimization" is unbounded below) `|a + bL_K| < 1` also for `K < −r(|a| + 1)/b²`; the sources exclude this branch by `K ≥ 0`.

### LAZ §4.7 — truncated rollout and the four intervals (scalar)   (T1: LQ7)
- **Where:** LAZ Section 4.7 "Truncated Rollout — Length of Lookahead Issues", printed pp. 97–98 (PDF 110–111), Figs. 4.6.2, 4.7.1. Abstract version: NM22 pp. 18–19, Eq. (24), Fig. 16; RLC2 pp. 72–73, Fig. 1.5.11.
- **Setting:** **scalar** LQ, stable linear base policy `μ(x) = Lx`, terminal cost `J̃(x) = K̃x²`; truncated rollout policy `μ̃` defined by `T_μ̃T^{ℓ−1}T_μ^mJ̃ = T^ℓT_μ^mJ̃`, `ℓ ≥ 1` lookahead length, `m ≥ 0` rollout length.
- **Statement:**
  - `K_s` "demarcates the region of stability, i.e., **one-step lookahead yields a stable policy if and only if `K̃ > K_s`**". With `K_μ` the cost coefficient of the base policy: `K_s ≤ K* ≤ K_μ`. These three numbers split the line into intervals I `(−∞, K_s)` (region of instability), II `(K_s, K*)`, III `(K*, K_μ)`, IV `(K_μ, ∞)`.
  - (a) `K̃` in I: a long total (ℓ+m)-step lookahead is needed to bring the start of the Newton step into the region of stability; best with `ℓ = 1` and `m` large.
  - (b) `K̃` in II: `ℓ = 1`, `m ≥ 0` suffice for stability.
  - (c) `K̃` in III: `ℓ = 1`, `m ≥ 0` suffice for stability; `m = 0` is best (rollout moves the start away from `K*` towards `K_μ`); still `K_μ̃ ≤ K_μ` for `m > 0`.
  - (d) `K̃` in IV: `ℓ = 1`, `m ≥ 0` suffice for stability; large `m` brings the start close to `K_μ`.
  - General claims (also LAZ p. 58, NM22 p. 19): "truncated rollout with a stable policy has a beneficial effect on the stability properties of the lookahead policy" because `J_μ` "lies well inside the region of stability" and value iterations with `μ` push the start of the Newton step towards `J_μ`; increasing `m` beyond some threshold may be counterproductive for performance; no analysis is available for the choice of `m`.
  - **Open question stated by the source (p. 98):** to investigate "analytically as well as computationally, the multidimensional analogs of the intervals I–IV (which will now become subsets of the set of symmetric matrices)"; the discussion "should generalize broadly" but "may also reveal exceptional behaviors".
- **Status:** "These statements are difficult to establish analytically in some generality"; **argued from figures** for the scalar problem.

### LAZ §5.4 = NM22 §4.2 = RLC2 pp. 122–125 — MPC terminal cost and stability   (T1: LQ7)
- **Where:** LAZ Section 5.4, printed pp. 112–114 (PDF 125–127), Eqs. (5.10)–(5.11), Figs. 5.4.1–5.4.2. NM22 pp. 28–29, Eq. (36). RLC2 pp. 122–125 (PDF 142–145), Eqs. (1.89)–(1.90), Figs. 1.6.18–1.6.19.
- **Setting:** deterministic `x_{k+1} = f(x_k, u_k)`, `g ≥ 0` ("e.g., a positive definite quadratic cost"), origin cost-free and absorbing; ℓ-step lookahead with nonnegative terminal cost `G` (RLC2: "positive everywhere except at 0").
- **Statement:**
  - The MPC controller is stable if `TG ≤ G`, i.e. `(TG)(x) = min_{u∈U(x)} {g(x,u) + G(f(x,u))} ≤ G(x)` for all `x` (5.11)/(1.90) ("Lyapunov condition in MPC"). "Sufficient for stability of the MPC controller, but … not necessary."
  - `TG ≤ G` implies `J* ≤ T^ℓG ≤ T^{ℓ−1}G` for all `ℓ ≥ 1` (proofs in [Ber12], [Ber18a]), hence `T^ℓG` lies within the region of stability for all `ℓ ≥ 0`.
  - "Given `G ≥ 0`, the resulting MPC controller is likely to be stable for ℓ sufficiently large, since `T^ℓG` ordinarily converges to `J*`, which lies within the region of stability." (Known in MPC under various conditions: [MRR00], [MDM01], [RMD17], [Ber20a, Sec. 3.1.2].)
  - With m-step truncated rollout by a stable `μ`: "increasing the length of the truncated rollout enlarges the region of stability of the MPC controller", because the start of the Newton step is pushed towards `J_μ`, which lies in the region since `TJ_μ ≤ T_μJ_μ = J_μ`.
  - Classical MPC (terminal constraint `x_{k+ℓ} = 0`) is rollout with a stable base policy, hence the MPC policy is stable.
- **Remarks:** LAZ p. 112 and p. 113 refer to "Section 3.2" for the stability discussion; the material is in Section 3.3 (cross-reference slip).

### LAZ §4.5 — sensitivity near the boundary of the region of stability (scalar)   (T1: LQ6, LQ7)
- **Where:** LAZ Section 4.5 "Sensitivity Issues", printed pp. 91–94 (PDF 104–107), Eqs. (4.19)–(4.22), Fig. 4.5.1.
- **Setting:** scalar; `K_1, K_2` in the region of stability, with lookahead policies `L_1, L_2`.
- **Statement (proved by first-order Taylor expansion):** `|K_{L_1} − K_{L_2}|/|K_1 − K_2| → 0` as `|K_1 − K_2| → 0` and `H(K_2) → 0` (4.19); `K_{L_1} = K_{L_2} + O(|K_1 − K_2|)H(K_2) + o(|K_1 − K_2|)` (4.20), where the `O(·)` factor equals `(∂H(K_1)/∂K)⁻¹ − (∂H(K_2)/∂K)⁻¹` (4.22). The ratio can be large when `K_1, K_2` are close to the boundary of the region of stability. "This result also holds for multidimensional linear quadratic problems" (asserted).

### LAZ Example 5.2.1 = NM22 Example 2 = ROL20 Example 1.4.6 = RLC2 Example 1.6.7 — rollout robustness (scalar numerical example)   (T1: LQ2, LQ5)
- **Where:** LAZ pp. 107–110 (PDF 120–123), Eqs. (5.1)–(5.5), Fig. 5.2.2. NM22 pp. 25–27, Eqs. (27)–(31), Fig. 23.
- **Setting:** scalar, `a = 1, q = 1`: `x_{k+1} = x_k + bu_k`, cost `lim_N Σ_{k=0}^{N−1} (x_k² + ru_k²)`.
- **Statement:** `K*` is the unique positive solution of `K = rK/(r + b²K) + 1` (5.1); `L* = −bK*/(r + b²K*)` (5.3). Nominal `b = 2, r = 0.5`: `K* = (2 + √6)/4 ≈ 1.11`, `L* = −(2 + √6)/(5 + 2√6)` (5.4). Base policy `μ_L(x) = Lx`: `K_L = (1 + rL²)/(1 − (1 + bL)²)` (5.5); rollout policy `L̃ = −bK_L/(r + b²K_L)`, `K̃_L = (1 + rL̃²)/(1 − (1 + bL̃)²)`. Claim: `K* ≤ K̃_L ≤ K_L` (shown numerically in the figure for ranges of `b` and `r`), and `(J̃ − J*)/(J − J*) → 0` as `J → J*` "because of the superlinear/quadratic convergence rate of Newton's method".
- **Remarks:** numerical illustration of LQ2/LQ5; no proof.

### `[WEB]` Hewer 1971 as restated by PJ21 and LAM21 — discrete-time policy iteration theorem   (T1: LQ2, LQ3, LQ5)
- **Where:** PJ21 = Pang & Jiang, arXiv:2008.11592v3, "Preliminaries": Procedure 1 (Exact Policy Iteration) and Theorem 1, followed (after Lemma 1) by the description of "(Hewer 1971, Theorem 2)". LAM21 = Lopez–Alsalti–Müller, arXiv:2105.07761, Section III-A and Theorem 5. Original: G. A. Hewer, IEEE Trans. Automat. Control 16(4) (1971) 382–384, DOI 10.1109/TAC.1971.1099755 — **not read**.
- **Setting / standing assumptions (as stated by PJ21, not necessarily Hewer's own):** `x_{k+1} = Ax_k + Bu_k`, `(A, B)` **controllable**; cost `Σ (x_k'Sx_k + u_k'Ru_k)`, `S` **positive semidefinite**, `R` **positive definite**, `(A, S^{1/2})` **observable**. Sign convention `u = −Kx`, `K* = (R + B'P*B)⁻¹B'P*A`. (LAM21 assumes `(A,B)` controllable and `Q, R ≻ 0`.)
- **Statement:**
  - Preliminaries of PJ21 (by reference to Lewis–Vrabie–Syrmos 2012, Sec. 2.4): `P*` is the unique positive definite solution of `A'PA − P − A'PB(R + B'PB)⁻¹B'PA + S = 0`, and `ρ(A − BK*) < 1`; for any stabilizing `K` the cost of `u = −Kx` is `x_0'P_Kx_0` with `P_K` "the unique positive definite solution" of `(A − BK)'P_K(A − BK) − P_K + S + K'RK = 0`.
  - Procedure 1: choose a stabilizing gain `K_1`; policy evaluation: solve this Lyapunov equation for `P_i = P_{K_i}`; policy improvement `K_{i+1} = [G_i]_uu⁻¹[G_i]_ux`, which with PJ21's block matrix `G(P)` (`[G]_ux = B'PA`, `[G]_uu = R + B'PB`) is `K_{i+1} = (R + B'P_iB)⁻¹B'P_iA`; repeat.
  - PJ21 Theorem 1 ("an equivalent reformulation of the original results in (Hewer 1971)"; also called "(Hewer 1971, Theorem 1)"): in Procedure 1, (i) `A − BK_i` is stable for all `i = 1, 2, …`; (ii) `P_1 ≥ P_2 ≥ P_3 ≥ ⋯ ≥ P*`; (iii) `lim_{i→∞} P_i = P*`, `lim_{i→∞} K_i = K*`.
  - PJ21: "(Hewer 1971, Theorem 2) … states that Procedure 1 has the rate of convergence `‖P_{i+1} − P*‖_F ≤ c_0‖P_i − P*‖_F²` for any `P_i ≥ P*`, and some `c_0 > 0`."
  - LAM21: "An attractive characteristic of policy iteration algorithms is their quadratic order of convergence [Hewer]"; its Theorem 5 (for the Q-function matrices `Θ_i` of its Algorithm 1): `‖Θ_{i+1} − Θ*‖ ≤ γ‖Θ_i − Θ*‖²` for some scalar `γ > 0`, with a proof that "follows similar steps as [Hewer, Theorem 2]" and uses a series representation `Θ_{i+1} − Θ* = Σ_j (Φ_i^j)'(Θ_i − Θ*)Θ̄*_u(Θ_i − Θ*)Φ_i^j` — the Q-function analogue of the LQ4 identity.
  - Abstract of Hewer's paper (bibliographic record): an algorithm for the steady-state optimal feedback law of the discrete-time invariant linear regulator "that converges quadratically in a neighborhood of the steady state".
- **Proof ingredients:** not transcribed (secondary sources).
- **Remarks / ambiguities:** Exact hypotheses of the original (controllable/observable vs stabilizable/detectable) **could not be verified**. `[MEMORY, medium confidence]` Hewer assumes `(A,B)` stabilizable and `(C,A)` detectable with `Q = C'C`, `R > 0`, and states: with `V_k` the solutions of `V_k = A_k'V_kA_k + L_k'RL_k + Q`, `L_k = (R + B'V_{k−1}B)⁻¹B'V_{k−1}A`, `A_k = A − BL_k`, and `L_0` such that `A_0` is stable: `V ≤ V_{k+1} ≤ V_k`, `lim V_k = V`, and `‖V_{k+1} − V‖ ≤ C‖V_k − V‖²`.

### `[MEMORY]` Kleinman 1968 — continuous-time iteration (statement only)   (T1: LQ8)
- **Where:** D. L. Kleinman, "On an iterative technique for Riccati equation computations", IEEE Trans. Automat. Control AC-13 (1968) 114–115. **Not in the local library; not looked up on the web (web use was restricted to Hewer). The statement below is from memory, medium confidence; hypotheses in particular should be checked against the paper.**
- **Setting:** `ẋ = Ax + Bu`, cost `∫₀^∞ (x'Qx + u'Ru) dt`, `R ≻ 0`, `Q = D'D ⪰ 0`; `(A, B)` controllable (stabilizable suffices in later treatments), `(A, D)` observable (detectable). Algebraic Riccati equation `0 = A'K + KA + Q − KBR⁻¹B'K`.
- **Statement:** Let `L_0` be such that `A_0 = A − BL_0` has all eigenvalues with negative real parts. For `k = 0, 1, …` let `V_k` be the (unique, positive definite) solution of the Lyapunov equation `0 = A_k'V_k + V_kA_k + Q + L_k'RL_k`, where `A_k = A − BL_k` and, recursively, `L_k = R⁻¹B'V_{k−1}` for `k ≥ 1`. Then (1) `K ≤ V_{k+1} ≤ V_k` for all `k`; (2) `lim_{k→∞} V_k = K`. The iteration is Newton's method for the Riccati equation, with quadratic convergence `‖V_{k+1} − K‖ ≤ c‖V_k − K‖²`.
- **What the local sources say:** only attributions — "proved by Kleinman [Kle68] for the continuous time version of the linear quadratic problem" (LAZ p. 96); "for the continuous-time multidimensional version" (RLC2 p. 72); "first derived by Kleinman [Kle68] for continuous-time problems" (ROL20 p. 95); thesis and Bellman–Kalaba credit (LAZ p. 52 footnote, NM22 footnote 12, ADP3 p. 41 footnote).

---

## LQ0 — source status
- **Covered by:** ADP3 Example B.1 (pp. 381–382): `σ(A) < 1` ⇔ `A` is a contraction for some norm, and the norm can be taken weighted Euclidean `‖My‖` — **proved** (Jordan form). NDP96 p. 461: `A^k → 0` ⇔ all eigenvalues strictly inside the unit circle — **stated without proof**. DP87 p. 59: "stable" defined as `D^k → 0`.
- **Not literally in the sources:** the Lyapunov inequality `∃ P ≻ 0, P − M'PM ≻ 0`. It is equivalent to the ADP3 statement via `P = M_s'M_s` (weighted Euclidean contraction with modulus `ρ < 1` ⇔ `M'PM ⪯ ρ²P`). The converse direction of LQ0 also appears constructively in the sources as the series `Σ_i D^i'(Q + L'RL)D^i` (DP87 (2.27)–(2.29)) and as the Lyapunov equation (2.21).
- **Project formulation:** no hypotheses; nothing to compare. `[TRANSCRIBER]` standard direct proof: (⇐) `V(x) = x'Px` decreases geometrically; (⇒) `P = Σ_k (M')^kM^k` satisfies `P − M'PM = I`.

## LQ1 — source status
- **Covered by:** DPOC2 §4.3 item 5 (pp. 266–267, Eq. (4.49)): for a linear policy with eigenvalues of `A + BL_μ` strictly inside the unit circle, the iteration `P_{μ,k+1} = (A + BL_μ)'P_{μ,k}(A + BL_μ) + Q + L_μ'RL_μ`, `P_{μ,0} = 0`, converges to the **unique** solution `P_μ` of the linear equation and `J_μ(x) = x'P_μx`. Standing hypotheses there: `Q ⪰ 0`, `R ≻ 0` (controllability/observability are in force in that subsection but are not used for this step). Argument given: "contraction with respect to some norm" (cf. ADP3 Ex. B.1). Also: DPOC2 Exercise 4.16(a) and DP87 Ch. 7 Problem 4(a) (`K_0` positive **semi**definite; exercises); ADP3 §3.5.4 (S-regularity of linear stable policies, proved); scalar formulas LAZ (4.5)–(4.7), RLC2 (1.50)–(1.51), ADP3 (3.5) with the explicit statement `J_μ = ∞` for `x ≠ 0` when `|a + bL| ≥ 1` (needs `q > 0`).
- **Series form** `K_L = Σ_k (A_L')^k(Q + L'RL)A_L^k`: not printed as such; it is the limit of DP87 (2.27)–(2.29) (stated there for `L = L*`) and of the DPOC2 iteration.
- **`K_L ≻ 0`:** no local source states it (they say positive semidefinite). `[WEB]` PJ21 states it ("unique positive definite solution" of the Lyapunov equation) under `(A,B)` controllable, `(A, S^{1/2})` observable, by reference. It holds trivially under the project's `Q ≻ 0` (`K_L ⪰ Q`), and under observability of `(A, C)`; it can fail under mere detectability (DP87 p. 64 example `A = 0, B = 0, C = 0`).
- **Project formulation vs sources:** project (`Q ≻ 0`, `R ≻ 0`) is **stronger in hypotheses** than DPOC2 (`Q ⪰ 0`) and yields the stronger conclusion `K_L ≻ 0`. Convergence, uniqueness and the cost formula need only Schur stability of `A_L`.

## LQ2 — source status
- **Cost improvement:** **proved** in general form — DPOC2 proof of Prop. 4.2.3 (pp. 256–257): `J_μ ≥ TJ_μ ≥ J_μ̄` for deterministic nonnegative-cost problems (no stability or definiteness assumption beyond `g ≥ 0` and attainment of the minimum). For LQ: `K_{L⁺(K_L)} ⪯ F(K_L) ⪯ K_L`. Also ADP3 §3.1.4 (scalar chain), LAZ p. 51 ("can be proved under mild conditions").
- **Stability of the improved policy:** **asserted, not proved** in the matrix case — DPOC2 p. 268 ("it can be seen … intuitively"); scalar: LAZ p. 95 ("it can also be verified"; intuition: finite cost implies stability), ADP3 p. 138 (scalar, `q = 0`: nonzero linear policy with finite cost is stable). General principle (proved): rollout with a stable policy yields a stable policy in the sense `J_μ̃ < ∞` (LAZ p. 49). `[WEB]` PJ21 Theorem 1(i) attributes "`A − BK_i` stable for all `i`" to Hewer.
- **Project formulation vs sources:** with `Q ≻ 0`, "finite cost ⇒ Schur stable" is valid, so the sources' argument closes: `x_0'K_{L⁺}x_0 ≤ x_0'K_Lx_0 < ∞` and `Σ x_k'Qx_k < ∞` ⇒ `x_k → 0`. `[TRANSCRIBER]` a Lyapunov argument works for any `Q ⪰ 0`, `R ≻ 0`: with `L⁺ = L⁺(K_L)`, completion of squares gives `K_L − A_{L⁺}'K_LA_{L⁺} = Q + L⁺'RL⁺ + (L − L⁺)'(R + B'K_LB)(L − L⁺)`; an eigenvector `A_{L⁺}v = λv`, `|λ| ≥ 1`, forces `L⁺v = 0` and `(L − L⁺)v = 0`, hence `A_Lv = λv`, contradicting stability of `A_L`. (Not from a source.)

## LQ3 — source status
- **Covered by (with differing hypotheses):**
  - DPOC2 §4.3 item 7 (p. 268): `Q ⪰ 0`, `R ≻ 0`, `(A,B)` **controllable**, `(A,C)` **observable** (`Q = C'C`): PI from a linear policy with stable closed loop gives `J_{μ^k}(x) ↓ J*(x)` and `L_{μ^k} → L*`. Monotone convergence proved through Prop. 4.2.3 (via asymptotic-termination Assumption 4.2.1); gain convergence and iterate stability asserted.
  - SOC18 Example 1.1 (p. 233): `Q ⪰ 0`, `R ≻ 0`, `(A,B)` **stabilizable**, `(A,C)` **detectable**: PI from a linear stable policy "yields `J*` and a linear stable optimal policy in the limit" — **by reference** (Kleinman).
  - ADP3 §3.5.4 (p. 205–206): `Q ≻ 0`, `R ≻ 0`, existence of a linear stable policy: unique PSD solution `P*`, `J* = x'P*x`, unique optimal policy, linear stable — **by reference**. LAZ Example 2.1.1: `Q, R ≻ 0` + controllability — **by reference**.
  - `K* = F(K*)`, uniqueness among PSD matrices, `A + BL*` stable: **proved** in DP87 §2.1 Proposition under controllable + observable; relaxation to stabilizable + detectable stated in prose (then `P` only PSD).
  - `K* ⪯ K_L` for all stabilizing `L`: follows from `J* ≤ J_μ` (optimality of `x'K*x`); for `Q ⪰ 0` without detectability the analogous statement for the largest PSD solution `P̂` is ADP3 Example 4.5.1 / SOC18 Example 3.1 (proved).
  - Exercises: DPOC2 4.16, DP87 Ch. 7 Problem 4 (`K_k → K`). `[WEB]` PJ21 Theorem 1 (Hewer).
- **Project formulation vs sources:** project hypotheses (`Q ≻ 0`, `R ≻ 0`, existence of a stabilizing `L_0`) = ADP3 §3.5.4's "well-known" case; they imply stabilizable + detectable (SOC18), and are **neither weaker nor stronger** than controllable + observable (DPOC2/DP87): `Q ≻ 0` gives observability, but stabilizability is weaker than controllability. So the fully **proved** local statements (DP87 Proposition; DPOC2 Prop. 4.2.3 route) do not literally cover the project's hypotheses when `(A,B)` is stabilizable but not controllable; the DP87 remark on p. 63–64 says the proof "carries through" (bound `x_0'P_k(0)x_0` using a stabilizing `G` instead of the n-step deadbeat sequence). The DPOC2 route to PI convergence uses terminating policies (controllability near the origin, Prop. 4.2.4(2)) and would need the perturbation route of ADP3 §4.5 instead.
- **Name:** no local source states "Hewer's theorem"; Hewer is only cited.

## LQ4 — source status
- **Not found** in any local source (searched LAZ, NM22, ADP3, RLC2, DPOC2, DP87, SOC18, ROL20). Closest: DP87 (2.21) `P = D'PD + Q + L'RL` (the case `L = L*`), and the scalar Newton identity LAZ (4.13). `[WEB]` LAM21's proof of its Theorem 5 uses the Q-function analogue.
- **`[TRANSCRIBER]` Verification — the identity as written in the task is correct.** Hypotheses actually used: `A_L = A + BL` Schur stable; `K*` any symmetric solution of `K = F(K)` with `S* := R + B'K*B` invertible; `L* = L⁺(K*) = −S*⁻¹B'K*A`.
  1. Completion of squares, for any symmetric `K` with `S := R + B'KB` invertible and any `L`:
     `Q + L'RL + (A + BL)'K(A + BL) = Q + A'KA + L'SL + A'KBL + L'B'KA`.
  2. Since `B'KA = −S L⁺(K)`: the right side is `Q + A'KA + L'SL − L⁺'SL − L'SL⁺ = Q + A'KA − L⁺'SL⁺ + (L − L⁺)'S(L − L⁺)`.
  3. `L⁺'SL⁺ = A'KB S⁻¹B'KA`, so
     `Q + L'RL + A_L'KA_L = F(K) + (L − L⁺(K))'(R + B'KB)(L − L⁺(K))`.   (★)
  4. Put `K = K*` (`F(K*) = K*`): `Q + L'RL + A_L'K*A_L = K* + (L − L*)'S*(L − L*)`.
  5. Lyapunov equation for `K_L`: `K_L = Q + L'RL + A_L'K_LA_L`. Subtract 4:
     `K_L − K* = A_L'(K_L − K*)A_L + M`, `M := (L − L*)'(R + B'K*B)(L − L*)`.
  6. Iterate `N` times: `K_L − K* = Σ_{k=0}^{N−1} (A_L')^k M A_L^k + (A_L')^N(K_L − K*)A_L^N`; the remainder → 0 because `A_L^N → 0`. Hence
     `K_L − K* = Σ_{k≥0} (A_L')^k (L − L*)'(R + B'K*B)(L − L*) A_L^k`.  ∎
  - No sign error, no missing term. Scalar form: `K_L − K* = (r + b²K*)(L − L*)²/(1 − (a + bL)²)` (checked numerically on LAZ Example 5.2.1 data). Numerical check on 200 random matrix instances: max relative error 3·10⁻¹¹.
  - Consequences: (i) `K_L ⪰ K̂` for every solution `K̂` of the Riccati equation with `R + B'K̂B ⪰ 0` and every stabilizing `L` — in particular `K* ⪯ K_L` (LQ3) and "largest PSD solution" (ADP3 Ex. 4.5.1); (ii) the identity does **not** need `A + BL*` stable, `Q ≻ 0`, or `K* ⪰ 0`; (iii) with `K = K_L` in (★) and `L⁺ = L⁺(K_L)`: `K_L − K_{L⁺} = Σ_k (A_{L⁺}')^k (L − L⁺)'(R + B'K_LB)(L − L⁺) A_{L⁺}^k` once `A_{L⁺}` is known to be stable (LQ2).

## LQ5 — source status
- **Scalar:** LAZ p. 96 / RLC2 p. 72: `|K_{k+1} − K*| ≤ c|K_k − K*|²` for all `k`, initial policy linear and stable — **stated**, justified by the Newton-step identity (4.13) (proved) plus "classical calculus results" and the unproved monotone-side claim of LAZ p. 89; attribution to Kleinman (continuous time) and to [LAM21].
- **Matrix:** no statement in the local library. General local theorem: LAZ Prop. A.1 / NM22 Prop. 1, `‖y_{k+1} − y*‖ ≤ (LB/2)‖y_k − y*‖²` near `y*` (proved) — applies to `H(K) = K − F(K)` once differentiability near `K*` and invertibility of `I − dF(K*)` are checked (both true when `A + BL*` is Schur and `R + B'K*B ≻ 0`). `[WEB]` Hewer Theorem 2 as restated in PJ21: `‖P_{i+1} − P*‖_F ≤ c_0‖P_i − P*‖_F²` for any `P_i ≥ P*`.
- **Project formulation vs sources:** the project's inequality is the matrix version of the scalar claim; hypotheses `Q ≻ 0`, `R ≻ 0` are at least as strong as those of the web restatement (PSD `S`, observable). `[TRANSCRIBER]` an explicit global constant follows from LQ4 (not from a source; numerically sanity-checked on 382 random instances): using `(R + B'KB)(L⁺(K) − L*) = −B'(K − K*)(A + BL*)` and, for `Q ≻ 0`, `Σ_j ‖A_{k+1}^j‖² ≤ tr(K_{k+1})/λ_min(Q) ≤ tr(K_0)/λ_min(Q)`:
  `‖K_{k+1} − K*‖₂ ≤ c‖K_k − K*‖₂²`, `c = ‖R + B'K*B‖₂ ‖B‖₂² ‖A + BL*‖₂² tr(K_0) / (λ_min(R)² λ_min(Q))`, valid for all `k ≥ 0`.

## LQ6 — source status
- **Scalar, proved:** LAZ §4.4 (4.11)–(4.18) and RLC2 Exercise 1.7: `K_L = K − (∂H(K)/∂K)⁻¹H(K)` for all `K` leading to a stable one-step lookahead policy; local quadratic estimate (4.8); ℓ-step version. Hypotheses `b ≠ 0, q > 0, r > 0` (proof route implicitly `a ≠ 0`).
- **Abstract, graphical:** NM22 §3.1/§3.3, ADP3 §1.3.2–1.3.3, LAZ §§3.2, 3.4: `J = T_μ̃J` is the linearization of `J = TJ` at `J̃`; "the Newton iterate at `J̃` is `J_μ̃`"; PI = repeated Newton steps starting from `J_μ` with `J_μ ≥ J*`, `TJ_μ ≤ J_μ`.
- **Matrix LQ:** only asserted ("our discussion applies to multidimensional linear quadratic problems", LAZ p. 82, 86; RLC2 p. 57, 63). No formula for the derivative of the matrix Riccati operator is printed.
- **"Near `K*` the lookahead policy is stabilizing":** LAZ p. 48 / NM22 p. 16 treat "all `J̃` in a neighborhood of `J*` belong to the region of stability" as an **additional requirement**, not as a theorem; for scalar LQ it follows from `K* > S`.
- **Project formulation vs sources:** `[TRANSCRIBER]` the matrix statement is true and checkable: the Fréchet derivative of `F` at `K` (with `R + B'KB` invertible) is `D ↦ A_L'DA_L`, `L = L⁺(K)` (envelope property of (★); verified by finite differences), so the Newton iterate `K⁺` solves `K⁺ = F(K) + A_L'(K⁺ − K)A_L = Q + L'RL + A_L'K⁺A_L`, i.e. `K⁺ = K_{L⁺(K)}` whenever `A_L` is Schur (verified numerically to 5·10⁻¹⁵). The project's phrasing (Newton step from `K_L`) is the PI special case; the sources prove the more general "from any `K` in the region of stability" only for scalars.

## LQ7 — source status
- **Definition:** abstract, via finiteness of `J_μ̃` (LAZ §3.3, NM22 §3.2); scalar LQ: set of `K ≥ 0` with `|a + bL_K| < 1` (RLC2 p. 68). **No source defines or analyses the matrix set `{K ⪰ 0 : A + BL⁺(K) Schur}`.**
- **Scalar results:** region `= (S, ∞)` with `F'(S) = 1` (LAZ Ex. A.3.1, RLC2 p. 69) — stated/graphical; instability criterion `|a − ab²K̃/(r + b²K̃)| ≥ 1` (LAZ p. 88); `K_s ≤ K* ≤ K_μ` and stable iff `K̃ > K_s` (LAZ p. 97); numbers `a = 2, b = 2, q = 1, r = 5 ⇒ K* = 5, S = 1.25`; for `a = 1`: all `K > 0` stable, all `K ≤ 0` unstable (ROL20 Ex. 5.1(b), exercise); for `|a| < 1`: entire nonnegative axis (RLC2 Ex. 1.8(c), exercise); region of stability = region of convergence of Newton's method (RLC2 p. 69, asserted); `F` is a contraction on `[S̄, ∞)`, `S̄ > S`, modulus `F'(S̄)` (LAZ Ex. A.3.1). `[TRANSCRIBER]` closed form `S = r(|a| − 1)/b²` (independent of `q`).
- **General sufficient condition (proved):** `J̃ ≥ 0` real-valued and `TJ̃ ≤ J̃` ⇒ `J̃` in the region (LAZ (3.10), NM22 (18), ROL20 Ex. 5.1(a)); in particular `J̃ = J_μ` for stable `μ`, and `βJ_μ`, `βJ*` for `β > 1`. MPC form: `TG ≤ G` ⇒ `T^ℓG` in the region for all ℓ (LAZ (5.11)); "sufficient but not necessary".
- **"`K ≥ K*` implies stability":** **never claimed** by the sources for the matrix case. In the scalar case it follows from `K_s ≤ K*` (LAZ p. 97) and the interval shape. ROL20 (remark under Fig. 5.9.1) explicitly warns that `{J | TJ ≤ J} = {J ≥ J*}` holds in the one-dimensional figure "but this is not generally true". LAZ p. 89 has the unproved claim that the quadratic estimate (4.8) holds for all `K̃ ≥ K̂` when `K̂` is strictly inside the region (scalar).
- **Multistep lookahead:** ℓ-step region depends on ℓ and "tends to become larger" (LAZ p. 47, NM22 p. 15) — heuristic; "for any given `K ≥ 0` the ℓ-step lookahead policy will be stable for all ℓ larger than some threshold" (RLC2 p. 69, scalar, graphical); conjecture `T^{ℓ−1}J̃` in the region for large ℓ, conditional on `J*` being interior (LAZ p. 48); "for multidimensional problems, the region of stability may not be characterized as easily" but "generally" enlarges with ℓ (RLC2 p. 69).
- **Truncated rollout:** `T_μ^mJ̃` in the region for sufficiently large `m` when `μ` is stable — "suggested" (LAZ p. 49, NM22 p. 16); scalar interval analysis I–IV (LAZ §4.7) — graphical; MPC: longer truncated rollout "enlarges the region of stability" (LAZ p. 113, RLC2 p. 124); multidimensional analogue posed as an **open research question** (LAZ p. 98).
- **Project formulation vs sources:** the project's set (Schur stability, `K ⪰ 0`) equals the sources' region restricted to quadratics **only if `Q ≻ 0`** (finite cost ⇔ Schur stable for linear policies). `[TRANSCRIBER]` matrix facts that do follow from transcribed results: (i) `K ⪰ 0`, `F(K) ⪯ K`, `Q ≻ 0` ⇒ `K` in the region (from (3.10); also directly: `K − A_L'KA_L = K − F(K) + Q + L'RL ≻ 0` and `K ⪰ F(K) ⪰ Q ≻ 0` is a strict Lyapunov certificate); (ii) every `K_L` with `L` stabilizing is in the region; (iii) the region is relatively open and contains `K*`, so by DP87 Proposition (a) `F^{ℓ−1}(K)` is in the region for all large ℓ for every `K ⪰ 0`, and `F_L^m(K) → K_L` is in the region for large `m`; (iv) **the matrix region is not upward closed and `K ⪰ K*` does not imply membership** — see finding 1.

## LQ8 — source status
- **Not found as a statement** in the local library. Only attributions (LAZ pp. 52, 96; NM22 p. 17 and footnote 12; ADP3 pp. 41, 348; RLC2 pp. 72, 144; ROL20 pp. 55, 95; DPOC2 p. 335; SOC18 p. 233). The statement recorded above is `[MEMORY]` and must be checked against Kleinman's paper before use.
- **Project formulation:** "statement only" — recommend citing Kleinman (1968) directly; hypotheses in the original are controllability/observability (memory), later relaxed to stabilizability/detectability.

---

## Candidate assumption findings

1. **Matrix region of stability is not upward closed; `K ⪰ K*` does not imply that `A + BL⁺(K)` is Schur stable.** *Confidence: high (explicit counterexample, hand-checkable; mine, not from a source).* The scalar picture "region `= (S, ∞)`" (LAZ Ex. A.3.1, RLC2 p. 69) and the scalar-only fact `K_s ≤ K*` do not generalize. Counterexample with `Q ≻ 0`, `R ≻ 0`, and even a nilpotent (stable) `A`:
   `A = [[0,1],[0,0]]`, `B = [0;1]`, `Q = I₂`, `R = 1`. Then `F(K) = I + diag(0, K₁₁ − K₂₁²/(1 + K₂₂))`, `K* = diag(1, 2)`, `L⁺(K) = −(0, K₂₁)/(1 + K₂₂)`. For `K = K* + t·vv'`, `v = (2,1)'`: `K ⪰ K*`, `L⁺(K) = (0, −2t/(3 + t))`, `A + BL⁺(K) = [[0,1],[0,−2t/(3+t)]]`, which is **not** Schur stable for `t ≥ 3` (e.g. `t = 4`: `K = [[17,8],[8,6]]`, eigenvalue `−8/7`). Mechanism: a large terminal weight in a direction `v` makes the lookahead controller approximately null `v'x_{k+1}`, and the remaining dynamics are the (possibly non-minimum-phase) zero dynamics. Two-step lookahead (`F(K)`) is already stabilizing in this example. Also contradicts a naive matrix reading of RLC2 Exercise 1.8(c) ("for a system that is already stable … the region of stability includes the entire nonnegative axis"): here `A` is stable and `K ⪰ 0`, yet the lookahead policy is unstable. Random test: for 2×2 systems with `K = K* +` random PSD, about 38% of samples gave an unstable lookahead policy. The sources themselves flag the matrix case as open (LAZ p. 98) and warn that `{TJ ≤ J} = {J ≥ J*}` is special to the one-dimensional figure (ROL20 p. 442). The correct matrix sufficient condition from the sources is `F(K) ⪯ K` (with `K ⪰ 0`).

2. **"Stable" means finite cost in LAZ/NM22/RLC2, and equals Schur stability only under `Q ≻ 0` (or a detectability-type condition).** *Confidence: high.* With `Q ⪰ 0` singular, `J_μ < ∞` does not imply `A + BL` Schur (LAZ §4.8, ADP3 §3.1.4, DPOC2 Ex. 4.2.2: `μ* ≡ 0`, `J* ≡ 0`, `|a| > 1`). The statements "`J_μ(x) = ∞` for all `x ≠ 0` if `|a + bL| ≥ 1`" (LAZ p. 84) and "finite cost implies stability" (LAZ p. 95) silently use `q > 0`. Any formal definition of the LQ7 region via Schur stability matches the sources only for `Q ≻ 0`.

3. **Hypotheses differ between sources for the same classical facts.** *Confidence: high.* LAZ Ex. 2.1.1: `Q, R ≻ 0` + "an additional controllability assumption"; ADP3 §3.5.4: `Q ≻ 0`, `R ≻ 0`, existence of a linear stable policy; SOC18 Ex. 1.1: `Q ⪰ 0`, `R ≻ 0`, stabilizable + detectable; DPOC2 §4.3 and DP87: `Q ⪰ 0`, `R ≻ 0`, controllable + observable. The only fully proved local version (DP87 Proposition) is under controllable + observable; the stabilizable/detectable relaxation is a prose remark ("the proof … carries through"), with the explicit caveat that the limit is then only positive **semi**definite. `K_L ≻ 0` (LQ1) and `K* ≻ 0` therefore need `Q ≻ 0` or observability.

4. **No local source states or proves the matrix discrete-time PI theorem (LQ3 with stability of every iterate, LQ5).** *Confidence: high.* Matrix PI: DPOC2 §4.3 proves `J_{μ^k} ↓ J*` (through Prop. 4.2.3 and the asymptotic-termination assumption, hence under controllability + observability) but only asserts stability of the improved policy ("it can be seen … intuitively") and `L_{μ^k} → L*`. Quadratic convergence appears only for scalars and by citation. Hewer's paper is absent; its hypotheses could not be verified (web restatement PJ21 uses controllable + observable; my memory says stabilizable + detectable). Hewer's rate (as restated) is for iterates with `P_i ≥ P*`, with an unspecified constant.

5. **Scalar quadratic-rate claims have gaps as written.** *Confidence: medium.* (a) LAZ (4.8) is local; LAZ p. 96 / RLC2 p. 72 assert a single constant `c` "for all `k`" citing "as shown earlier". (b) The bridging claim (all `K̃ ≥ K̂` satisfy (4.8) when `K̂` is strictly inside the region) is explicitly "not proved here". (c) Prop. A.1 needs `∇H(y*)` invertible and a Lipschitz Jacobian; for LQ that is `1 − (a + bL*)² ≠ 0`, true when `q > 0` but not discussed. The LQ4 identity gives a clean replacement (scalar: `K_L − K* = (r + b²K*)(L − L*)²/(1 − (a + bL)²)`).

6. **LQ4 is not in the Bertsekas sources.** *Confidence: high (for the search), high (for the derivation).* It must be cited to Hewer/Kleinman-type literature or proved directly (12-line derivation above). It holds for any symmetric Riccati solution with `R + B'K*B` invertible; it does not need `A + BL*` stable.

7. **Newton-step identity (4.13): domain and degenerate case.** *Confidence: medium/low impact.* Announced for `K` with a stable lookahead policy, concluded "for all `K`"; the algebraic route via (4.16) needs `a ≠ 0` and `a + bL ≠ 0` although the standing assumptions are only `b ≠ 0, q > 0, r > 0`. The identity is still true for `a = 0`. In the matrix case the corresponding requirement is invertibility of `X ↦ X − A_L'XA_L` (guaranteed by Schur stability of `A_L`).

8. **"Region of stability = region of convergence of Newton's method" (RLC2 p. 69) is asserted, scalar only, and conflicts with the `K ≥ 0` restriction when `|a| < 1`.** *Confidence: medium.* For `|a| < 1`, `K_S < 0` and Newton's method converges to `K*` from `K ∈ (K_S, 0)` too, while the region is defined as a subset of `K ≥ 0`. No matrix analogue is claimed; finding 1 shows the matrix region has a different shape from the scalar one.

9. **"`K*` is the unique nonnegative solution" and "VI converges from any `K_0 ≥ 0`" need `q > 0`.** *Confidence: high.* With `q = 0`, `|a| > 1` there are two nonnegative solutions `0` and `r(a² − 1)/b²` (LAZ §4.8); the matrix analogue: uniqueness among PSD matrices needs detectability (SOC18, DP87).

10. **`F` "defined over symmetric matrices" (LAZ (2.15)) needs `B'KB + R` invertible; the lookahead minimization needs `R + B'KB ≻ 0`.** *Confidence: high.* In the scalar case: for `K ≤ −r/b²`, `(TJ)(x) = −∞` (LAZ p. 86). For `K ⪰ 0` and `R ≻ 0` both hold automatically; relevant if the project lets Newton/VI iterates leave the PSD cone.

11. **Typos and loose attributions** (low impact, *confidence: high*): DPOC2 p. 265 `Q = CC'` vs p. 269 `Q = C'C`; `min_{u∈ℜⁿ}` for `ℜᵐ`; `(Ax + bu)`; DPOC2 p. 269 `μ*` printed with `K` instead of `P*`; DP87 Ch. 7 Problem 4(b) missing minus sign in `L_1`; DPOC2 Exercise 4.16 refers to "Section 4.2" (stale) and mixes in `α` and constants; LAZ pp. 58, 112, 113 cite "Section 3.2" for the region of stability (it is Section 3.3); RLC2 p. 69 "Riccati equation `F = F(K)`"; SOC18 p. 233 credits the discrete-time PI result to Kleinman [Kle68] (continuous-time), while RLC2 p. 144 and ROL20 p. 95 credit Hewer for discrete time.

## Coverage

| Target | Coverage |
|---|---|
| LQ0 | **from rendered page** (ADP3 Ex. B.1 pp. 381–382; NDP96 p. 461; DP87 p. 59). Lyapunov-inequality form itself: **not found** (equivalent reformulation only). |
| LQ1 | **from rendered page** (DPOC2 pp. 266–267; LAZ pp. 83–85; RLC2 pp. 59–61; ADP3 pp. 135, 206; DP87 pp. 63, 335; DPOC2 p. 343). `K_L ≻ 0`: **not found** locally (trivial under `Q ≻ 0`); **web** (PJ21, by reference). |
| LQ2 | **from rendered page** (DPOC2 pp. 256–257, 267–268; LAZ p. 95; ADP3 p. 138). Stability of the improved policy in the matrix case: asserted only; `[WEB]` PJ21 Thm 1(i). |
| LQ3 | **from rendered page** (DP87 pp. 59–64; DPOC2 pp. 264–268; SOC18 pp. 233–235, 245; ADP3 pp. 205–207, 298–299; LAZ pp. 24–25). Hewer's theorem itself: **web** (secondary restatement, PJ21) + **memory**; original not read. |
| LQ4 | **not found** in sources; transcriber's derivation + numerical check. (`[WEB]` LAM21 uses the Q-function analogue.) |
| LQ5 | scalar: **from rendered page** (LAZ pp. 88, 96; RLC2 p. 72); general Newton rate: **from rendered page** (LAZ pp. 205–206; NM22 pp. 31–32); matrix LQ rate: **web** (PJ21's restatement of Hewer Thm 2; LAM21 Thm 5); ROL20 p. 55: **text only**. |
| LQ6 | **from rendered page** (LAZ pp. 86–91; RLC2 pp. 64–68, 159–161; NM22 pp. 12–14, 16–17; ADP3 pp. 35–41). Matrix Newton identity: **not found** (transcriber's check). |
| LQ7 | **from rendered page** (LAZ pp. 46–50, 88–89, 97–98, 112–114, 211–212; NM22 pp. 14–16, 18–19, 28–29; RLC2 pp. 67–69, 122–125, 161–162; ROL20 pp. 441–443); RLC2 Example 1.5.1 pp. 77–78 and Exercise 1.2: **text only** (same content as LAZ Ex. A.3.1, which was read from the rendered page). Matrix region: **not found**; counterexample is the transcriber's. |
| LQ8 | **not found** as a statement (attributions only, from rendered pages); statement supplied from **memory**. |
