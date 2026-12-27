# T1 Phase 0 — Prior-Art Survey for the `AbstractDP` Lean Library

> Deliverable `LITERATURE.md` for Track T1 (see `01_ABSTRACT_DP_LEAN.md` §5, P0 step 2) · Search date: 2026-12-17 · Status: for PI review at gate G0

> **⚠ SUPERSEDED IN PART — read §9 first.** The re-check of **2026-12-27** (§9 below; full record in `notes/P0_literature_recheck_2026-12-27.md`) found three Lean 4 libraries that this survey missed. The verdict of §1 ("the novelty premise of T1 holds"), the gap matrix of §5 for C1–C7, C9, Layer 0 and LQ0–LQ3, and recommendations 1 and 5 of §6 **no longer hold**. The text of §1–§8 is kept unchanged as the record of the 2026-12-17 pass.

---

## 1. Verdict

**The novelty premise of T1 holds.** I found no formalization of Bertsekas-style *abstract* dynamic programming in any proof assistant. This covers contractive models in Denardo/Bertsekas generality, monotone increase/decrease models, semicontractive models with S-regular policies, affine-monotonic models and SSP with proper/improper policies. I also found none of the newer order-theoretic abstract DP framework of Sargent & Stachurski, and no Lean formalization of LQR, the discrete Riccati equation or Hewer/Kleinman policy iteration.

What *does* exist is fragmentary but useful:

- **Lean, finite and discounted only.** Bellman operators and sup-norm contraction for finite and Markov-kernel MDPs (TorchLean).
- **Lean, total-cost criterion.** A least-fixed-point characterization of optimal expected cost on ENNReal for general MDPs (Bøving & Matheja, ITP 2026). This is effectively the positive-cost / monotone-increase case.
- **Lean, RL theory.** Stochastic-approximation RL theory: Q-learning and TD (Zhang).
- **Lean, early-stage MDP library.** A tabular MDP library with histories and risk measures, but no Bellman results yet (MDPLib).
- **Isabelle/HOL.** A mature line of work: Hölzl's Markov models; Schäffeler & Abdulaziz's MDPs with rewards, verified VI/PI/MPI and approximate PI for factored MDPs.
- **Coq.** CertRL (VI/PI convergence) and a formal Dvoretzky stochastic-approximation theorem.

**Consequences for the plan** (details in §6):

- (a) Adopt an **order-theoretic core layer** following Sargent–Stachurski, with Bertsekas's models as specializations.
- (b) Reuse Mathlib's contraction and Kleene fixed-point APIs heavily.
- (c) Coordinate early with Lean Machine Learning (LML), MDPLib, TorchLean and the Bøving–Matheja development to avoid duplicate MDP foundations.
- (d) Treat LQ/Riccati as greenfield.

---

## 2. Lean 4 / Mathlib ecosystem

| # | Project | What it contains (relevant to T1) | Gaps vs. T1 | Link | Reuse decision |
|---|---|---|---|---|---|
| L1 | **Zhang, *Towards Formalizing RL Theory: A Robbins–Siegmund Approach*** (RLC 2026; RL Journal vol. 7) | A.s. convergence of Q-learning and linear TD with Markovian samples on finite MDPs; stochastic-approximation iterates, conditional expectations in the Ionescu–Tulcea space, Lyapunov-based recursive bounds | No DP algorithms (VI/PI), no abstract operators, no approximate-DP bounds. Zhang himself classifies earlier formal work as "DP rather than RL" | github.com/ShangtongZhang/rl-theory-in-lean · arXiv:2511.03618 | Align finite-MDP definitions; cite; possible joint instance IM1 |
| L2 | **MDPLib** (`formalproofs/mdplib`, Reservoir v0.1.0) | Finite distributions (`Findist`), expectation, conditional expectation, quantiles, verified VaR; tabular `MDP` structure; histories (`Hist`, `HistOfLength`); goal: verified algorithms for robust and risk-averse MDPs. Builds on Lean v4.34.0-rc2; last update 2026-09-14 | No Bellman operators, VI, PI or objectives yet; CVaR is a stub; several lemmas marked "proof incomplete". Maintainers not named on the page | github.com/formalproofs/MDPLib | **Contact maintainers**: complementary (robust/risk-averse instances would be natural clients of an abstract layer) |
| L3 | **TorchLean** (George, Cruden, Adkisson, Zhong, Zhang, Anandkumar; arXiv:2602.22631) | Appendix C.3: rollout algebra, returns, GAE; deterministic and stochastic finite MDPs with T^π and T* (max via `Finset.sup'`); measure-theoretic Markov-kernel MDPs; monotonicity and sup-norm γ-contraction of T^π and T* for bounded value functions | No VI/PI convergence theorems visible; no abstract layer; RL semantics is a side component of a neural-network framework | github.com/lean-dojo/TorchLean | Cite; check whether its contraction lemmas can be imported or should be re-derived as IM1 corollaries |
| L4 | **Bøving & Matheja, *Securing the Foundations of an Intermediate Language for Probabilistic Program Verification*** (ITP 2026, LIPIcs 382, Art. 29) | MDPs over arbitrary state spaces; path measure via Mathlib's Ionescu–Tulcea; expected cost and optimal expected cost (angelic/demonic) in ENNReal; Bellman operator Φ with lfp Φ = optimal expected cost (demonic case needs finite branching for continuity); construction of an optimal memoryless demonic scheduler; Kleene and Tarski fixed points | Not framed as DP theory: no contraction models, no PI, no SSP proper-policy theory | Software DOI 10.5281/zenodo.20346876 · project page aurora-dtu.github.io (ITP26) | **Most relevant existing Lean work for Layer N (A-I).** Study their ENNReal/lfp engineering; contact authors |
| L5 | **LeanBandits** (Degenne & Rauber) | Framework for iterative stochastic algorithms interacting with environments; existence and uniqueness of the induced laws; ETC and UCB regret bounds; concentration inequalities | Bandits only | remydegenne.github.io/lean-bandits | Reuse its algorithm–environment probability-space construction if T1 ever needs sampled algorithms (not core) |
| L6 | **Lean Machine Learning (LML)** library + roadmap | Roadmap: RL in "Year 2" covers MDPs, value iteration and policy gradient; Year 3 covers deep Q-learning, actor-critic, multi-agent RL. Current state: core stochastic-algorithm framework plus bandits. An AI-generated sub-part (LMLExplore) is referenced in arXiv:2612.05673 | MDP/VI work is planned, not done; DP theory, Bellman equations and control are not mentioned on the roadmap | leanmachinelearning.github.io/roadmap | **Highest duplication risk and best home for upstreaming.** Contact before P1 |
| L7 | **Doll & Shames, DynamicalSystems** | Foundations of machine-checked control theory: ODEs, basics, stability (Lyapunov incl. sets/hybrid, LaSalle), input–output analysis (small-gain for relations, Lᵖ stability, passivity definitions). Apache-2.0; Lean 4.37.0-rc1 | No LTI/controllability/LQR/HJB/PMP; mathlib lacks global ODE existence | github.com/mcdoll/DynamicalSystems · arXiv:2607.19727 | Natural partner for the LQ layer (stability notions); align Lyapunov definitions |
| L8 | **Humpherys, *Riccati Stability Without Auxiliary Matrices*** (arXiv:2609.06275) | Answers Verriest's open problem 1.11 (Blondel–Megretski book); results of §2–4 formalized in Lean 4 + Mathlib with Claude's help | Not LQR/DARE/Hewer; Lean details not described in the paper | Lean code: DOI 10.5281/zenodo.23287150 (**not read — fetch rate-limited; check manually**) | Inspect for reusable Hurwitz/Riccati/matrix-inequality lemmas |
| L9 | **Optlib** (PKU, optsuite) | Convex analysis, gradient descent (convex and strongly convex), Nesterov, proximal gradient, BCD, ADMM, KKT/duality | Not DP | github.com/optsuite/optlib | Peripheral; possibly for LQ convexity/LMI side lemmas |
| L10 | **Non-Markovian decision processes in Lean** (arXiv:2610.01527) | Uses Mathlib's trajectory construction; notes that the Ionescu–Tulcea interface takes history-dependent kernels natively, so a regular decision process under a fixed policy is a direct instance | Not DP optimality theory | arXiv:2610.01527 | Evidence that non-stationary policies fit Mathlib's `Kernel.traj` |
| L11 | Mathlib history | Degenne (Zulip, June 2023) was adding Mathlib prerequisites for MDPs (Markov chains under a fixed policy); Marion's Ionescu–Tulcea formalization landed in Mathlib in March 2025 | — | Zulip archive "Markov chains ?" and "Formalization paper on probability theory" | Background; confirms the probabilistic layer is mature |
| L12 | Perron–Frobenius for stochastic matrices (HopfieldNet repo; Mathlib PR discussion Sept 2025) | Stochastic-matrix Perron–Frobenius development outside Mathlib | — | github.com/mkaratarakis/HopfieldNet | Relevant to T2 (stationary distributions), marginal for T1 |
| L13 | Evidence of a gap: a 2026 Lean formalization (arXiv:2611.11874) | Takes the Peskir–Shiryaev optimal stopping theorem as a *hypothesis* rather than proving it | — | arXiv:2611.11874 | Optimal-stopping DP is not in Mathlib — a possible T1 instance later |

## 3. Other proof assistants

| # | System | Work | Content | Relevance |
|---|---|---|---|---|
| O1 | Isabelle/HOL | Hölzl, *Markov chains and Markov decision processes in Isabelle/HOL* (JAR 2017); AFP `Markov_Models` (Hölzl & Nipkow) | Discrete-time Markov processes with measurable state spaces, MDPs on discrete spaces, CTMCs; pCTL model checking | Template for MDP semantics |
| O2 | Isabelle/HOL | Hölzl, *Fixed Points for Markov Decision Processes* (2016) | ω-cpos and least/greatest fixed points for MDP expected rewards (non-negative rewards) | **Closest conceptual precursor of Layer N**; transfer lfp/gfp techniques |
| O3 | Isabelle/HOL | Schäffeler & Abdulaziz, AFP `MDP-Rewards` | Discounted total reward over arbitrary state spaces; Bellman operator; optimality equations; existence of optimal stationary deterministic policies; follows Puterman ch. 5–6 | Statement templates for IM1 and the contractive layer |
| O4 | Isabelle/HOL | Schäffeler & Abdulaziz, AFP `MDP-Algorithms`; AAAI 2023 | Verified, executable VI, PI, modified PI, Gauss–Seidel VI, splitting methods; benchmarks | Cross-check targets for C7/C9 |
| O5 | Isabelle/HOL | Schäffeler & Abdulaziz, *Formally Verified Approximate Policy Iteration* (AAAI 2025) | Guestrin et al.'s API for factored MDPs; verified LP-certificate checker | **Different object** from Bertsekas–Tsitsiklis API error bounds (C8): there is no formal C8-type bound anywhere |
| O6 | Isabelle/HOL | Schäffeler, PhD thesis (TUM, accepted 2025-10-30) | All of the above plus a certificate checker for Storm (reachability and rewards) | Most complete prior work on verified MDP solving |
| O7 | Isabelle/HOL | Chevallier & Fleuriot (arXiv:2112.05996); Chevallier PhD thesis (Edinburgh) | Finite MDPs, Bellman equation, VI/PI; thesis adds Q-learning and the Dvoretzky theorem | Additional templates |
| O8 | Coq | Vajjha, Shinnar, Trager, Pestun, Fulton, **CertRL** (CPP 2021; IBM FormalML) | Finite MDPs via the finitary Giry monad; Bellman operator; VI convergence via "contraction coinduction"; policy improvement; stationarity of optimal policies | Proof-engineering ideas for C2/C3/C7 |
| O9 | Coq | Vajjha et al., *Formalization of a Stochastic Approximation Theorem* (ITP 2022) | Dvoretzky's 1956 theorem; measure-theoretic probability library | Out of T1 scope (RL) |
| O10 | Coq | Vajjha, PhD thesis (Pittsburgh 2022) | Reinhardt as optimal control, plus "formal foundations of optimal control" chapter (model-based/model-free RL) | Background |
| O11 | HOL Light | Hasan group, *Formal Analysis of Linear Control Systems* (arXiv:1707.06967) | Transfer-function / linear control analysis | Not LQR/Riccati |

Searches for formal LQR, Riccati, Hewer or Kleinman iteration in Coq/Isabelle/HOL returned nothing relevant.

## 4. Mathematical framework literature (affects design)

| # | Work | Content | Implication |
|---|---|---|---|
| M1 | Bertsekas, *Abstract Dynamic Programming* (3rd ed. 2022) and the 2017 SIAM J. Optim. "Regular policies" paper | Contractive, noncontractive and semicontractive models; S-regularity | Primary source (unchanged) |
| M2 | **Sargent & Stachurski, *Dynamic Programs on Partially Ordered Sets*** (arXiv:2308.02148, v4 Jan 2025) | An ADP is (V, 𝕋): V a poset and 𝕋 = {T_σ} order-preserving self-maps; well-posed, regular, v-greedy, order stable; optimality properties (B1)–(B3); Thm 5.1–5.5 give conditions (downward stability + a fixed point of T; chain completeness; order continuity + countable chain completeness; finite + order stable; order continuity + order stability + countable Dedekind completeness + bounded above) for (B1)–(B3) and convergence of VFI/OPI/HPI | **Purely order-theoretic and maximization-oriented. Maps directly onto Mathlib's order library.** Proposed new Layer 0 (§6) |
| M3 | Sargent & Stachurski, *Dynamic Programming: Finite States* (book draft arXiv:2401.10473), Ch. 9 "Abstract Dynamic Programming" | Textbook version of M2 | Readable statement source |
| M4 | Peng & Stachurski, *Dynamic Programming in Ordered Vector Space* (arXiv:2503.06055) | ADP on ordered vector spaces; new fixed-point results in Riesz spaces; risk-sensitive and state-dependent discounting | Layer 0 extension |
| M5 | **Peng, Stachurski & Yang, *Dynamic Programming without Contractivity*** (arXiv:2606.12777, v2 2026-11-24) | A global stability condition without rate or uniformity yields existence of optimal policies, Bellman uniqueness, and convergence of VFI, HPI and OPI; applications to undiscounted optimal stopping | Recent (2026). Bridges A-CON and order stability; candidate theorem set for Layer 0 |
| M6 | Stachurski & Zhang, *Isomorphic Dynamic Programs* (arXiv:2605.22076) | Order-isomorphic conjugacy transfers optimality | Optional; elegant Lean target (transport along `OrderIso`) |
| M7 | Bertsekas, *Proper Policies in Infinite-State SSP Problems* (arXiv:1711.10129) | J* and Ĵ (optimal over proper policies); VI may converge to either. **The author notes that extending the analysis to a measurability framework is beyond the paper's scope** | A concrete "robustness" target for the Borel feasibility study (P8) |

## 5. Gap matrix — T1 theorem IDs vs. existing formalizations

Legend: **●** formalized (in some prover) for the special case named · **◐** related special case only · **○** nothing found.

| T1 ID | Content | Lean | Isabelle | Coq | Comment |
|---|---|---|---|---|---|
| C1–C3 | Contraction of T, Bellman fixed point, VI rate | ◐ (TorchLean: finite/kernel MDP contraction; Mathlib generic Banach) | ● (finite / discounted MDPs) | ● (CertRL) | Abstract weighted-sup-norm version: ○ |
| C4 | Optimality ⇔ T_μ J* = T J* | ○ | ● (MDP) | ◐ | |
| C5 | A-posteriori error bounds | ◐ (generic `dist_fixedPoint_le`) | ◐ | ○ | Abstract instance immediate |
| C6 | One-step lookahead bound 2α/(1−α) | ○ | ○ | ○ | New |
| C7 | PI monotone convergence | ○ | ● (MDP) | ● | |
| C8 | Approximate PI bound (ε+2αδ)/(1−α)² | ○ | ○ (O5 is a different API) | ○ | New |
| C9 | Optimistic PI | ○ | ● (MPI for MDPs) | ○ | Abstract: ○ |
| C10 | Approximate VI bounds | ○ | ○ | ○ | New |
| C11 | Tightness instance | ○ | ○ | ○ | New |
| I1–I3 | Monotone increase (positive DP) | ◐ (Bøving–Matheja: lfp on ENNReal for MDP costs) | ◐ (Hölzl fixed points) | ○ | Abstract: ○ |
| D1–D3 | Monotone decrease (negative DP) | ◐ (demonic gfp/lfp variants) | ◐ | ○ | Abstract: ○ |
| SC0–SC4 | Semicontractive, S-regular | ○ | ○ | ○ | New |
| IM2 | Finite SSP (proper policies) | ○ | ○ | ○ | New |
| IM3 | Affine monotonic / risk-sensitive | ○ | ○ | ○ | New (MDPLib has VaR only) |
| LQ0–LQ8 | Schur stability, Lyapunov, Hewer, Newton, region | ○ (Riccati-*stability* in L8 is a different problem) | ○ | ○ | New |
| Layer 0 | Sargent–Stachurski order-theoretic ADP | ○ | ○ | ○ | New |

## 6. Recommendations (proposed changes to `01_ABSTRACT_DP_LEAN.md`, for PI decision)

1. **Add Layer 0 — order-theoretic ADP (Sargent–Stachurski).**
   - Define an ADP as a poset V with a family of monotone self-maps (`V →o V`).
   - Prove M2's Thm 5.1–5.5 first; then derive Bertsekas's contractive results as instances (contraction ⇒ order stability).
   - Use `OrderDual` to switch between their maximization convention and Bertsekas's minimization; decide once in `DESIGN.md`.
   - *Rationale:* order-theoretic statements are where Mathlib is strongest (fixed points, ω-continuity, complete lattices), and the framework is strictly more general.
2. **Layer N via Kleene/Tarski on ENNReal/EReal.** Follow the Bøving–Matheja and Hölzl pattern: continuity from below ⇔ ω-Scott continuity, so J* = lfp = ⨆ iterates (`fixedPoints.lfp_eq_sSup_iterate`).
3. **Layer C via Mathlib's contraction API.** `dist_fixedPoint_le`, `apriori_dist_iterate_fixedPoint_le` and `fixedPoint_lipschitz_in_map` already give C3, C5 and perturbation bounds. The work is in the weighted-sup-norm space and in the T/T_μ interplay (C4, C6–C11).
4. **Coordinate before P1:**
   - LML (Degenne et al.; MDPs/VI on their roadmap);
   - MDPLib maintainers;
   - Bøving & Matheja;
   - Zhang;
   - Doll & Shames (for LQ stability notions).
   Propose that `AbstractDP` provides the abstract layer that these projects instantiate. Avoid creating a second competing finite-MDP foundation.
5. **LQ is greenfield.** Build Schur stability from powers (the Gelfand formula in Mathlib is ℂ-only), using the Loewner order and Schur-complement lemmas. Inspect Humpherys's Lean artefact (L8) for reusable matrix-inequality lemmas.
6. **Use Isabelle/Coq statements as cross-checks.** Mirror Schäffeler–Abdulaziz (Puterman ch. 5–6) statement shapes for IM1 so results are comparable across provers.
7. **Borel layer (P8) is large.** Mathlib has analytic sets but I found no universally measurable sets or measurable-selection theorems (see inventory). M7 shows the measurability extension of SSP theory is itself open, which makes it a genuine robustness target rather than mere infrastructure.

## 7. Open checks (not verified in this pass)

- Zenodo record 10.5281/zenodo.23287150 (Humpherys Lean code): fetch was rate-limited; inspect manually.
- MDPLib: confirm whether "proof incomplete" items are `sorry`, and identify maintainers.
- TorchLean: confirm the exact Lean names and the sorry-status of the contraction lemmas in the repository.
- Bøving–Matheja: obtain the repository, check the Mathlib version, and extract the lfp/Kleene engineering.
- `lp.completeSpace` at p = ∞: the signature allows it (`Fact (1 ≤ p)`), so this is an inference, not explicitly documented; confirm with `#check` / an `example`.
- Search Lean Zulip directly (in-app search) for "Bellman", "MDP", "dynamic programming", "Riccati", "LQR". Web search surfaced only the 2023 Markov-chains thread.

## 8. Search log (2026-12-17)

Web queries (abridged):
- Lean 4 MDP formalization; Isabelle MDP-Algorithms; verified approximate policy iteration;
- "abstract dynamic programming" formalization; formalproofs mdplib;
- LeanBandits; Lean Riccati/LQR formalization; Lean Zulip MDP/Bellman;
- Coq stochastic approximation; Lean measurable selection / universally measurable;
- formal LQR/Riccati in Coq/Isabelle/HOL; Optlib;
- Lean policy iteration / Bellman optimality 2026; Isabelle Hölzl expected rewards fixed point;
- SSP formalization; Sargent–Stachurski posets; Lean optimal stopping.

Pages read: Reservoir pages (MDPLib, LeanBandits), ITP 2026 paper (Bøving & Matheja), arXiv:2609.06275, LML roadmap, Mathlib docs (Contracting, OmegaCompletePartialOrder, lpSpace, IonescuTulcea/Traj, Matrix/Order, MatrixExponential), Loogle queries (see inventory), TorchLean App. C.3, DynamicalSystems docs and README, arXiv:2308.02148 PDF, arXiv:2606.12777 abstract.

---

## 9. Re-check of 2026-12-27 (Phase P0, Librarian) — **stop condition triggered**

> Full record with URLs, verification status per item and search log: `notes/P0_literature_recheck_2026-12-27.md`. Nothing was compiled by the Librarian; "no `sorry`" means a text search of downloaded files plus the projects' own claims. The Builder independently re-fetched the two decisive source files (first two rows below) on 2026-12-27 and confirmed their titles, citations and theorem statements.

### 9.1 Verdict: **PARTIAL OVERLAP (substantial)**

`AGENTS.md` §5, P0 step 2: "If an `AbstractDP`-like Lean library exists, stop and report." One exists for the contractive layer. Work on P1 was therefore **stopped** and the matter is with the PI (see `STATUS.md`).

### 9.2 What exists (all public before 2026-12-17; none surfaced by web search engines)

| Library | What it has that overlaps T1 | What it does not have | State |
|---|---|---|---|
| **LMLExplore** — `LMLExplore/Analysis/FixedPoint/DynamicProgramming.lean` (github.com/LeanMachineLearning/LMLExplore) | A file titled "Abstract dynamic programming", citing ADP3 Ch. 2. Operators `T d` on an ordered vector space with order unit `e` satisfying Blackwell's conditions (`IsBlackwell`: monotone and `T(x + c•e) ≤ T x + γc•e` — this is ADP3's condition (2.2)); Bellman operator as their uniform supremum, attainment not assumed; contraction; fixed point of `B` is the LUB of the policy fixed points; error bounds; policy iteration `‖v k − x‖ ≤ γ^k ‖v 0 − x‖` and finite termination; modified (optimistic) PI. An MDP layer on top (general measurable state space), including "PI is Newton's method" and an approximate-VI bound | Maximization convention. No `H(x,u,J)` with constraint sets `U(x)`; weighted sup-norm only on finite index types (weighted norms on general spaces and admissible action sets are declared out of scope in its roadmap). No approximate-PI bound, no tightness instance, no SSP/total-cost models (out of scope), nothing semicontractive, no LQ | First commit 2026-11-02, latest 2026-12-22. Lean `v4.37.0-rc1`. Written by AI agents from human-written roadmaps; by its own description no expert reviews statements before merge |
| **LeanEconomics/DynamicProgramming** (github.com/LeanEconomics/DynamicProgramming) | Sargent–Stachurski abstract dynamic programs on posets (Vol. 1 Ch. 9; Vol. 2 Ch. 2–5, 7): optimality properties B1–B3, convergence of value function iteration, optimistic and Howard policy iteration, minimization by duality — i.e. the proposed "Layer 0". **LQ:** Riccati iteration; **Hewer's policy iteration** `LS.LinearQuadraticDP.pi_converges`: for `Q ≻ 0` and a stable initial gain, all iterates are stable, costs decrease in the Loewner order, stay above the unique PSD Riccati fixed point and converge to it, gains converge. PI as Newton's method with rates for finite-state discounted models | Nothing semicontractive, no SSP with proper/improper policies, no affine monotonic models, no approximate PI. For LQ: no Newton identity, no quadratic rate, no region of stability; no Kleinman | Created 2026-10-03, last push 2026-12-09. Lean/Mathlib `v4.34.0`. One independent Lake project per textbook chapter, lemmas copied between projects. AI-assisted |
| **Tau Ceti** (TauCetiProject; ≈13 M lines) | Per its roadmap status files and Zulip announcements: discounted MDPs complete (VI, PI, LP duality); finite- and infinite-horizon LQR; existence and uniqueness of the PSD solution of the DARE under stabilizability + detectability; Riccati value iteration; `Matrix.IsSchurStable` and Stein's theorem (`A` Schur ⇔ for every `Q ≻ 0` some `P ≻ 0` solves `AᵀPA − P = −Q`) | Total-cost / undiscounted models out of scope; no policy iteration for LQ, no Newton form, no continuous-time ARE | **Lean sources not read** (too large; no public declaration index). AI-written from human roadmaps |
| Smaller overlaps | TorchLean (contraction structure, VI convergence, policy improvement, since 2026-12-09); rlib (`2ε/(1−γ)` greedy bound in Q-form — a relative of C6); markovgames (port of the Isabelle MDP theory, README only) | — | — |

### 9.3 Gap matrix after the re-check (replaces §5 for the Lean column)

| T1 ID | 2026-12-17 | 2026-12-27 |
|---|---|---|
| C1–C3 | ◐ | **Formalized** in Blackwell/order-unit form (LMLExplore). Open: the `H(x,u,J)` / `U(x)` form with weighted sup-norm on arbitrary state spaces |
| C4, C7, C9 | ○ | **Formalized** abstractly (LMLExplore; LeanEconomics on posets) |
| C5 | ◐ | **Formalized** (one-sided bounds in LMLExplore) |
| C6 | ○ | ◐ (rlib, Q-table form, finite MDP) |
| C8 | ○ | ○ — nothing found |
| C10 | ○ | ◐ (different forms: with concentrability; perturbed sweeps) |
| C11 | ○ | ○ — nothing found |
| I1–I3, D1–D3 | ◐ | ◐ (order-continuous case on posets; lfp on `ENNReal`) — Bertsekas-form models not found |
| SC0–SC4, IM2, IM3 | ○ | ○ — nothing found; SSP and total-cost models are explicitly out of scope in two of the three libraries |
| LQ0–LQ3 | ○ | **Formalized** (Schur stability, Stein/Lyapunov equation, DARE, Hewer monotone convergence) |
| LQ4–LQ8 | ○ | ○ — cost-difference identity as such, quadratic rate, Newton identity for the DARE, region of stability, Kleinman: nothing found |
| Layer 0 | ○ | **Formalized** (LeanEconomics) |
| Assumption audit of ADP3 | — | Not searched for specifically. No report of discrepancies with Bertsekas's text was seen in the files that were read (LeanEconomics keeps a `docs/corrections.md` for the textbooks it follows) |

### 9.4 Resolved open checks of §7

- **Humpherys artefact (Zenodo 23287150):** one file, continuous-time only (Hurwitz side); no Schur predicate, discrete Lyapunov equation or DARE.
- **MDPLib:** the "proof incomplete" items are literal `sorry`; still no Bellman operators; toolchain and dates in §2 were stale.
- **TorchLean:** names are in `TorchLean/NN/RL/MDP/Bellman.lean`; no `sorry` in the files checked.
- **Bøving & Matheja:** repository `github.com/aurora-dtu/theory`; the artefact is PMF-based — the phrase "path measure via Ionescu–Tulcea" in §2 (L4) is not supported by it.
- **Lean Zulip:** no thread proposes abstract DP, Riccati or LQR for Mathlib.
- **LML roadmap:** MDP/VI/PI work exists in LMLExplore; the roadmap names abstract DP [Ber22, Ch. 2] as a prerequisite layer.
- **`lp.completeSpace` at ∞:** confirmed by compilation in `lean/AbstractDP/Inventory.lean`.
- **Context snapshot:** arXiv:1211.6898 and arXiv:1304.5610 exist and say what the program file says.

### 9.5 Mathlib facts that change the inventory (checked against the pinned `v4.37.1` by the Builder)

- `gelfandRadius : A → ℝ` for any seminormed ring, with `norm_pow_le_mul_pow_of_gelfandRadius_lt` (`gelfandRadius a < r → ∃ C > 0, ∀ n, ‖a ^ n‖ ≤ C * r ^ n`) and `Matrix.gelfandRadius_mul_comm` **exist in the pinned Mathlib**. The inventory's conclusion "Gelfand formula is ℂ-only, hence define Schur stability by `Mᵏ → 0`" is too pessimistic; decision D6 is amended accordingly in `DESIGN.md`.
- `lpBCFₗᵢ : lp (fun _ => E) ∞ ≃ₗᵢ BoundedContinuousFunction α E` (discrete `α`) exists in the pinned Mathlib.
- In the pinned Mathlib the `lp` declarations are still in `Mathlib.Analysis.Normed.Lp.lpSpace`; on current master they have moved to `Mathlib.Analysis.Normed.Lp.LittleLp.*` (relevant for the next bump).
- Measurable selection: still absent from Mathlib; PR #47863 (Kuratowski–Ryll-Nardzewski), opened 2026-12-27, is open. Universally measurable sets and lower semianalytic functions: still absent.

### 9.6 Limits of the re-check

The Tau Ceti library itself was not searched. GitHub code search needs authentication, so repositories whose README does not mention the topic may have been missed. arXiv searches cover titles and abstracts only. The fact that the first survey missed three libraries that were public at the time is itself a warning: **the "nothing found" rows above are beliefs, not established facts.**

## 10. Addendum of 2026-12-27: prior art for the linear-quadratic part — **missed by §1–§9**

Found the same day by a literature scout working on a different task, after the repository had been made public. Neither the survey of 2026-12-17 nor the re-check of §9 had looked at the literature on the Riccati difference equation. Verification marks: **Builder** = read by the Builder on the rendered page or in the file named; **scout** = read by the scout agent only; **not obtained** = known through a secondary source.

### 10.1 The mathematics is classical

| Source | What it contains | Verification |
|---|---|---|
| R. R. Bitmead, M. Gevers, I. R. Petersen, R. J. Kaye, *Monotonicity and stabilizability properties of solutions of the Riccati difference equation: propositions, lemmas, theorems, fallacious conjectures and counterexamples*, Systems & Control Letters 5 (1985) 309–315 | In the dual (filtering) form: Theorem 1 — if the initial matrix `P₀ ⪰ 0` satisfies a condition equivalent to `F(P₀) ⪯ P₀`, every iterate of the Riccati difference equation is stabilizing. Lemma 1: `P₀ ⪰ P⁺ ⇒ P_i ⪰ P⁺`. "Fallacious Conjecture 1" (stabilizing `P₀ ≻ 0` ⇒ `P₁` stabilizing) with a 2×2 counterexample; two more refuted conjectures; one "possibly fallacious conjecture" left open | **Builder**: pp. 310, 311, 314 on the page, pp. 312, 315 in the text layer; **scout**: whole paper, example recomputed |
| G. De Nicolao, *On a fallacious conjecture about the stabilizability properties of solutions of the Riccati difference equation*, Systems & Control Letters 14 (1990) 409–410 | A 3×3 example settling the conjecture left open in 1985: `P₀ ≻ P⁺`, both stabilizing, and the second iterate not stabilizing | **not obtained**; content as reported in the 1996 survey below (**scout**, from a poor scan) |
| M. A. Poubelle, R. R. Bitmead, M. Gevers, *Fake algebraic Riccati techniques and stability*, IEEE Trans. Automat. Control 33 (1988) 379–381; R. R. Bitmead, M. Gevers, in *The Riccati Equation* (Springer 1991), Theorems 10.17–10.21; G. De Nicolao, R. R. Bitmead, M. Gevers, in *Control and Dynamic Systems* 76 (1996) 79–102 | The "fake algebraic Riccati equation" estimate: for `K ⪰ 0`, already `F(K) ≺ K + Q` gives a stabilizing lookahead gain (under a detectability condition with `⪯`) — strictly weaker than `F(K) ⪯ K`. Control form of the 1985 results; survey of the counterexamples | **scout** |
| Y. Li, A. Karapetyan, J. Lygeros, K. H. Johansson, J. Mårtensson, arXiv:2211.06187; M. Baltussen et al., arXiv:2611.03401 (Nov 2026) | Recent work on the set `{K : F(K) ⪯ K}` and on lookahead with truncated policy evaluation for matrix LQ problems | **scout** (abstracts and parts) |

**Consequences for this repository.**

1. `LQ.Data.schurStable_closedLoop_gain_of_riccati_le` (`K ⪰ 0`, `F(K) ⪯ K` ⇒ the lookahead gain is stabilizing; `CLAIMS.md` L-16) is, in substance, **Theorem 1 of the 1985 paper**. Our hypotheses (`Q ≻ 0`, `R ≻ 0`, one step) were not compared with theirs line by line. A weaker classical sufficient condition exists and is not in the library.
2. `LQ.not_forall_ge_Kstar_stabilizing` and `LQ.exists_stabilityRegion_not_isUpperSet` (`CLAIMS.md` L-17) are **instances of a known phenomenon**, not a new one: by Lemma 1 of the 1985 paper and De Nicolao's example there is a non-stabilizing matrix above `K*`. The 2×2 rational example and its Lean proof are ours; the fact is not.
3. `docs/ROADMAP.md` called the description of the stability region "open" under the heading "nothing found elsewhere". An exact description is indeed not in the literature we saw, but the sufficient conditions and the counterexamples above are, and the entry now says so.
4. The track file's item LQ7 ("research item": test the conjecture `K ⪰ K* ⇒ K ∈ R`) rested on the same gap.

### 10.2 A larger Lean development of the Riccati equation exists

| Item | Finding | Verification |
|---|---|---|
| `google-deepmind/formal-papers` (public, created 2026-12-04), folder `PaperLib/Optimization/Control/Riccati/` | 14 Lean files (`Basic`, `Convergence`, `InfiniteHorizon`, `FiniteHorizon`, `TimeVarying`, `Doubling`, `Kleinman`, continuous-time files, …), first committed 2026-12-04. According to their module docstrings: the Riccati step and gain, completion of squares, Loewner monotonicity, existence and uniqueness of the stabilizing solution of the discrete algebraic Riccati equation, convergence of the Riccati iteration and of the gains from any `P₀ ⪰ 0`, Kleinman's iteration. That is more than `lean/AbstractDP/LQ/` has (we do not prove existence of `K*`) | **Builder**: repository, file list and commit dates through the GitHub API; **scout**: docstrings of 8 files. Not built; statements not compared with ours |
| The same collection, folders named after arXiv identifiers (also `google-deepmind/formal-papers-2023`, `-2026`) | AI-generated formalizations of individual papers, among them a paper on Q-learning with function approximation and one on lower bounds for policy iteration | **Builder** / **scout**, for the folders checked |
| `AnandGokhale/ControlLib`; `lonaparte/powerlib-personal` | Lean files on finite- and infinite-horizon LQR, Lyapunov stability, Schur stability and the Jury criterion | **scout**: file names only |

Not found in the files the scout searched: a theorem on stability of the gain computed from a matrix that is **not** a Riccati fixed point, or the counterexamples of §10.1. That is weak evidence; the collection is large and was not read in full.

### 10.3 Limits

The 1990 paper and the 1990 book *Adaptive Optimal Control: The Thinking Man's GPC* were not obtained. The older papers were read from scans. No statement of ours was compared line by line with a classical one. Isabelle's AFP and the Lean Zulip were not searched for this topic.

