# AbstractDP — Lean 4 machinery for dynamic programming research

A Lean 4 + Mathlib library for **abstract dynamic programming** in the form of D. P. Bertsekas (*Abstract Dynamic Programming*, 3rd ed., 2022): a general mapping `H(x, u, J)` with control constraint sets `U(x)`, arbitrary state spaces, weighted sup-norms, and — for the non-contractive theory — extended-real cost functions. On top of the library the repository keeps a page-referenced **audit of the book's assumptions** and a documented **method for AI-assisted formalization**, so that others can start similar work from here.

> **Status (2026-12-27).** Everything on `main` is machine-checked: no `sorry`, and every constant of the library depends only on the axioms `propext`, `Classical.choice`, `Quot.sound` (`AXIOMS.txt`). The library was written by AI agents under human direction (`AI_LOG.md`). Machine-checked does not mean correctly *stated*. The statements were compared with the sources *after* they had been proved, by reviewer agents — fresh-context instances of the same AI model that wrote the library, briefed by it (`REVIEWS/`). They have not been frozen by the principal investigator or examined by an outside expert. See `STATUS.md`.

## What is here

| Part | Where | What you get |
|---|---|---|
| **Lean library** | `lean/AbstractDP/` | The abstract model; the weighted sup-norm space `B(X)`; the contractive theory (Bellman equation, value iteration, error bounds, one-step lookahead, policy iteration, approximate value and policy iteration); a finite-MDP instance; linear-quadratic machinery (Riccati map, completion of squares, Lyapunov test, stability region); foundations for the semicontractive theory (S-regular policies, the well-behaved region theorem) and the noncontractive theory (Assumptions I and D and their first consequences) |
| **Assumption audit** | `ASSUMPTIONS_LOG.md`, `DEFINITIONS.md`, `definitions/` | Where a statement of the book needs an extra or different hypothesis, with counterexamples; a transcription of the targeted definitions and theorems with page and equation numbers |
| **Method and tooling** | `docs/METHOD.md`, `templates/track/`, `scripts/` | How the work is organized (roles, truth labels, gates, logs), blank templates for a new track, and a hygiene check that audits the axioms of every constant |

## Quick start

```bash
# needs elan (https://lean-lang.org); the toolchain and Mathlib version are pinned
cd lean
lake exe cache get      # prebuilt Mathlib
lake build
cd .. && scripts/hygiene.sh
```

## The library at a glance

`ADP3` = Bertsekas, *Abstract Dynamic Programming*, 3rd ed.; page numbers are printed pages. `docs/BOOK_MAP.md` maps the targeted results to their Lean names.

| File | Content | Source |
|---|---|---|
| `Basic/Model.lean` | `Model X U V`: states, controls, `U(x)`, `H`; policies; `T_μ`, `T`; nonstationary policies; cost functions `J_π`, `J*`; monotonicity | ADP3 §1.2 |
| `Basic/Order.lean` | Consequences of monotonicity for complete-lattice value types (`EReal`, `ℝ≥0∞`); `T_μ`, `T` as order homomorphisms; `J_μ`; comparison lemmas | ADP3 pp. 7, 55, 58 |
| `Contractive/Space.lean` | `WBdd v` = the space `B(X)` of weighted-bounded functions, a complete normed space | ADP3 App. B.2 |
| `Contractive/Assumption.lean` | The contraction assumption; `T` is a contraction; `J_μ`, `J*` as fixed points | ADP3 Assumption 2.1.2, Prop. 2.1.1(a) |
| `Contractive/Bellman.lean` | Value iteration and its rate; `J* = inf_μ J_μ = inf_π J_π`; optimality conditions; error bounds | ADP3 Props. 2.1.1–2.1.4 |
| `Contractive/Lookahead.lean` | One-step lookahead bounds; greedy policies for finitely many policies | ADP3 Props. 2.2.1, 2.3.1 |
| `Contractive/PI.lean` | Policy iteration: monotone improvement, geometric rate, finite termination | ADP3 Prop. 2.4.1 |
| `Contractive/Approx.lean` | Approximate value iteration and approximate policy iteration error bounds, `(ε + 2αδ)/(1−α)²` | ADP3 Props. 2.3.2, 2.4.3, 2.4.4 |
| `Instances/FiniteMDP.lean` | Finite-state discounted MDPs as an instance; Bellman equation; optimal policies; matrix view `T_μ J = g_μ + α P_μ J`; the two-state example in which the lookahead bound is attained | ADP3 Examples 1.2.2, 2.2.1 |
| `LQ/Basic.lean` | Discrete-time LQ data; closed loop, lookahead gain, Riccati map `F`; completion of squares; `F(K) = min_L T_L K`; monotonicity | classical |
| `LQ/Stability.lean` | Schur stability; Lyapunov test; `K ⪰ 0` and `F(K) ⪯ K` imply that the lookahead policy is stabilizing; the Riccati equation has at most one PSD solution (existence is not proved) | classical |
| `LQ/Region.lean` | The stability region of one-step lookahead; an explicit 2×2 example showing it is **not** upward closed; a scalar example showing that `F(K) ⪯ K` without `K ⪰ 0` is not enough | this repository |
| `Semicontractive/Regular.lean` | `S`-regular policies, `J*_S`, the well-behaved region; uniqueness of the fixed point and convergence of value iteration there; optimality condition; policy iteration under the weak PI property | ADP3 Def. 3.2.2, Props. 3.2.1, 3.2.3, 3.2.4, 3.2.9 |
| `Noncontractive/Assumptions.lean` | Assumptions I and D (monotone increase / decrease); costs as monotone limits; `J_μ = T_μ J_μ`; extremality of `J_μ`; `T J* ≤ J*` | ADP3 §4.3, Props. 4.3.1, 4.3.4, 4.3.7 |
| `Counterexamples/Prop212.lean` | A model in which eq. (2.1) of the book fails | this repository |
| `Inventory.lean` | The Mathlib declarations the design relies on, checked at build time | — |

### Using it: a finite MDP in a few lines

`Instances/FiniteMDP.lean` is the worked example of how to instantiate the abstract theory: give the data, and the whole contractive theory applies.

```lean
import AbstractDP.Instances.FiniteMDP
open AbstractDP Filter Topology

-- any finite-state discounted MDP `D` satisfies Bellman's equation …
example {X U : Type*} [Fintype X] (D : FiniteMDP X U) (x : X) :
    D.Jstar x = ⨅ u : D.ctrl x, ∑ y, D.P x u y * (D.g x u y + D.α * D.Jstar y) :=
  D.bellman x

-- … and has an optimal stationary policy when the control sets are finite
example {X U : Type*} [Fintype X] (D : FiniteMDP X U) (hfin : ∀ x, (D.ctrl x).Finite) :
    ∃ μ : D.Policy, D.Jμ μ = D.Jstar :=
  D.exists_optimal_policy hfin
```

To bring your own model, define a `Model X U ℝ`, prove `M.Contractive v α` (five fields) and, where needed, monotonicity; every theorem of `Contractive/` then applies. `Counterexamples/Prop212.lean` does this for a model with an unbounded weight function in 200 lines.

What the instance is and is not: `FiniteMDP` is the abstract model of ADP3 Example 1.2.2 — the operators `T_μ`, `T` and their fixed points. There is no probability space; that `J_μ` is an expected discounted cost is not formalized. Likewise the LQ files are matrix algebra and are not linked to a `Model`.

## Findings of the assumption audit

Formalization, and the page-by-page transcription that precedes it, force every hypothesis into the open. So far (`ASSUMPTIONS_LOG.md`), five statements of the book turned out to be false as written. All are small slips with an obvious repair, and we found no later use of them in a main theorem (this is from reading the text, not a proof).

| Where | What | Evidence |
|---|---|---|
| Prop. 2.1.2, eq. (2.1) | `ε`-optimal stationary policies are uniform only in the *weighted* sense; the unweighted form fails for unbounded weights | counterexample in Lean |
| Prop. 2.1.3 | the "if" direction needs `T_μ` to map `B(X)` into itself and `T J` to be real-valued, and it gives monotonicity on `B(X)` only | counterexample by hand |
| Prop. 4.4.4(d) | drops `J̄ ≤ J` (the original, Prop. 4.3.14, is correct) | counterexample by hand |
| Prop. 4.4.3(a) | drops `J′ ≤ J̄` | counterexample by hand |
| Prop. 3.5.4(b) | for infinite control sets, value iteration need not converge *linearly* under the weak SSP conditions; the book's own Example 3.4.2 has error recursion `e_{k+1} = e_k − e_k²/4` | by hand and numerically |

Two further results of the audit: given that `T J` is real-valued, one of the two membership requirements in the contraction assumption is redundant; and the cost of a nonstationary policy can be `+∞` even under the contraction assumption (which matters for how `J* = inf_π J_π` must be stated in a proof assistant).

On the control side the library has two facts about linear-quadratic problems, **both classical** (see `LITERATURE.md` §10; an earlier version of this page presented them without attribution). `K ⪰ 0` together with `F(K) ⪯ K` is a sufficient condition for one-step lookahead from the terminal cost `xᵀKx` to be stabilizing: in substance Theorem 1 of Bitmead, Gevers, Petersen and Kaye (1985). And `K ⪰ K*` does **not** imply it, although it does in the scalar case: our 2×2 rational example (`LQ/Region.lean`) is an instance of a phenomenon known from the same literature (De Nicolao 1990).

## Related Lean libraries

Parts of this subject have been formalized elsewhere, in other formulations: [LMLExplore](https://github.com/LeanMachineLearning/LMLExplore) (abstract DP via Blackwell's conditions on ordered vector spaces, MDPs), [LeanEconomics/DynamicProgramming](https://github.com/LeanEconomics/DynamicProgramming) (order-theoretic dynamic programs after Sargent–Stachurski, Riccati iteration, Hewer's policy iteration), Tau Ceti (discounted MDPs, the discrete algebraic Riccati equation, Schur stability), TorchLean and rlib (MDP layers), and — found only after this repository was published — the collection [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), whose Riccati files go further than our linear-quadratic part (`LITERATURE.md` §10.2). As of 2026-12-27 we did not find the following in the parts of those libraries that we read: a mapping `H(x,u,J)` with constraint sets `U(x)`; weighted sup-norms on arbitrary state spaces; the approximate-policy-iteration bound; semicontractive or noncontractive models. That is a statement about our search, not about those libraries: Tau Ceti's sources were not read, nothing was compiled, and the libraries are under active development. `LITERATURE.md` §9 has the details. We have not compared statements with them; bridge lemmas are on the roadmap.

## Where to go next

- **Read the overview paper:** `paper/abstractdp.pdf` (source `paper/abstractdp.tex`) — what is provided and how to use it, in five pages.
- **Use or extend the library:** `docs/ROADMAP.md` lists what is proved, what is open, and what would be a good first contribution.
- **Run your own track:** `docs/METHOD.md` and `templates/track/`.
- **Check our reading of the sources:** `DEFINITIONS.md` and `ASSUMPTIONS_LOG.md`; corrections are welcome (`CONTRIBUTING.md`).

## Repository map

| Path | Purpose |
|---|---|
| `STATUS.md` | Current state, open decisions |
| `AGENTS.md` | Instructions for the agents working on this track (with the re-scope of 2026-12-27) |
| `DEFINITIONS.md`, `definitions/` | Transcription of source definitions and theorems |
| `DESIGN.md`, `DECISIONS.md` | Design decisions and their approval status |
| `ASSUMPTIONS_LOG.md`, `CLAIMS.md` | Findings; every claim with its truth label |
| `LITERATURE.md`, `MATHLIB_INVENTORY.md` | Prior art; Mathlib support |
| `AI_LOG.md`, `REVIEWS/` | Provenance; review reports (fresh-context agents) |
| `lean/`, `py/`, `scripts/` | Lake project; exact and numerical checks; hygiene tooling |
| `docs/`, `templates/`, `paper/` | Book map, method, roadmap; templates for new tracks; overview paper |

## Truth labels

`[LEAN]` machine-checked · `[PAPER]` proved in a cited source · `[PROOF-DRAFT]` written, not independently reviewed · `[REVIEWED]` passed reviewer and PI · `[NUMERICAL]` numerical evidence with a script · `[CONJECTURE]` belief with reasons.

## License and acknowledgement

Apache License 2.0 (`LICENSE`). The mathematics formalized here is due to Dimitri P. Bertsekas and the authors he cites; the books and papers themselves are not part of this repository. Errors in transcription or formalization are ours.
