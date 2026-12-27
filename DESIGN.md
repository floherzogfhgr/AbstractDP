# DESIGN.md — Track T1 (`AbstractDP`)

> Phase P0, step 5 · 2026-12-27 · Status: **for PI approval at gate G0** (not approved)
>
> Resolves design decisions D1–D7 of `AGENTS.md` §4.2 and records the further decisions that came up while prototyping. Every decision below was validated by code that compiles against the pinned toolchain; where it was not, this is said explicitly.
>
> **Read §10 first.** The literature re-check of 2026-12-27 triggered the stop condition of P0 step 2; parts of this design (Layer 0, LQ0–LQ3, the scope of Layer C) are overtaken by it. Revised after the P0 review (`REVIEWS/P0_review.md`): D2, D5, D6, D11, D12, D14, D16, §3, §4, §9.

## 0. Pinned environment

| Item | Value |
|---|---|
| Lean | `leanprover/lean4:v4.37.1` (`lean/lean-toolchain`) |
| Mathlib | tag `v4.37.1`, commit `58f6e1abecd1` (`lean/lake-manifest.json`) |
| Build | `lake build` in `lean/`; 18 459 jobs; green on 2026-12-27 |
| Hygiene | `scripts/hygiene.sh`: build, audit of the axioms of **every** constant of the package, forbidden-token scan, build-log scan, `#print axioms` → `AXIOMS.txt`. `.github/workflows/ci.yml` calls the same script, but **has never run**: the repository has no remote |

The latest *stable* tag was chosen over the `v4.38.0-rc` line. Mathlib at this tag advertises the new module system (a warning suggests adding `module` to each file); T1 does not adopt it yet (D13).

## 1. Decisions D1–D7

### D1 — Value type: **one model structure, parametric in the value type**
`structure Model (X U V)` with `H : X → U → (X → V) → V`.
- Layer C uses `V = ℝ` (option (b) of `AGENTS.md`): contraction arguments need a group.
- Layers N and SC will use `V = EReal`; `T` is then an infimum in a complete lattice and needs no side conditions.
- `T_μ`, `T`, `T_{μ₀}⋯T_{μ_{N−1}}`, `J_π`, `J*` (as `inf_π J_π`) and monotonicity are defined once, for any `V` with the required order structure.

*Risk R-1 (open; checked for the abstract layers by review R3).* In `Basic/Order.lean`, `Semicontractive/Regular.lean` and `Noncontractive/Assumptions.lean` every `+` on `EReal` has a real summand, where Mathlib and the book agree. The risk is in future instances: an `H` with an extended-valued stage cost or an expectation, written with Mathlib's `+`, is a different mapping from the book's wherever `∞ − ∞` occurs; it is still monotone, so the abstract theorems apply, but statements comparing its `J*` with the book's need care. To be settled before IM2/IM3. ADP3 uses `∞ − ∞ = ∞` (App. A, p. 377); Mathlib's `EReal` has `⊤ + ⊥ = ⊥`. The abstract Layers N/SC never add two extended reals: the only sum is `J + r e` with real `r` in Assumption I(c), and there `J ≥ J̄ > −∞`. The convention matters only for instances that define `H` by sums or expectations (SSP, affine monotonic); these will be built on real-valued or `ENNReal`-valued data. To be re-examined at gates G3/G4.

### D2 — Infimum: **`⨅ u : M.ctrl x, M.H x u J` over the subtype, with an explicit boundedness field for `V = ℝ`**
- The binder form `⨅ u ∈ ctrl x, …` is wrong in `ℝ` (the inner infimum over an empty proposition is `sInf ∅ = 0`), so `T` ranges over the subtype `↥(M.ctrl x)`.
- In `ℝ`, `⨅` returns a junk value when the set is unbounded below. ADP3 excludes this by a standing assumption (footnote ‡, p. 5: `T J` is real-valued). T1 makes it a field of the contraction assumption: `bddBelow_H : IsWBdd v J → ∀ x, BddBelow (range fun u : ctrl x => H x u J)`.
- Consequence for counterexamples: T1's assumption is *weaker* than the book's (only `J ∈ B(X)`), so a counterexample to a book statement must verify the book's stronger form separately (done in `Counterexamples/Prop212.lean`).
- Single API (all `[LEAN]`, `Contractive/Assumption.lean`): `T_le_H`, `T_le_Tμ`, `le_T`, `exists_H_lt`.

### D3 — Policies: **subtype**
`Model.Policy := {μ : X → U // ∀ x, μ x ∈ M.ctrl x}`; nonstationary policies are `ℕ → M.Policy`. `Nonempty M.Policy` and "for `u ∈ U(x)` there is a policy with `μ(x) = u`" are proved from `ctrl_nonempty` (axiom of choice; this is the step ADP3 phrases as "`𝓜` is the Cartesian product of the `U(x)`").

### D4 — `B(X)`: **a bundled structure `WBdd v` with a hand-built complete normed space structure**
- `Weight X` bundles `v` with its positivity. `IsWBdd v J : Prop := ∃ c, ∀ x, |J x| ≤ c * v x` is "`J ∈ B(X)`" for raw functions. `WBdd v` is the type of bundled elements, with `FunLike` coercion.
- Instances: `AddCommGroup`, `Module ℝ`, pointwise `PartialOrder`, `NormedAddCommGroup` (norm `⨆ x, |J x| / v x`, definitionally ADP3's (B.3)), `NormedSpace ℝ`, `CompleteSpace`. Working lemma for all DP arguments: `norm_le_iff : ‖J‖ ≤ c ↔ ∀ x, |J x| ≤ c * v x` (for `0 ≤ c`).
- **Why a structure and not a subtype/`Submodule` of `X → ℝ`.** The first prototype used a `Submodule`. Its coerced type is a subtype of `X → ℝ` and silently inherits the *product* topology, so `Tendsto … (𝓝 J)` elaborated to pointwise convergence instead of norm convergence — exactly the distinction ADP3 insists on (App. A, p. 380). A structure has no inherited instances.
- **Why not the isometry to `lp (fun _ => ℝ) ∞`.** It works (`CompleteSpace (lp (fun _ : X => ℝ) ∞)` is confirmed in `Inventory.lean`), but every DP statement would be phrased through `J / v`, and the direct completeness proof is 40 lines.
- No hypothesis `Nonempty X` is needed for the space; it appears only in `‖v‖ = 1`.
- Banach fixed point: `ContractingWith` / `ContractingWith.fixedPoint` — names and signatures verified.

### D5 — Fixed points in Layer N: **explicit iteration limits for VI statements; Knaster–Tarski for the extremality statements**
- I1 and D1 in their source form (Props. 4.3.3, 4.3.6: "if `J′ ≥ J̄` and `J′ ≥ T J′` then `J′ ≥ J*`", and dually) are *least pre-fixed point* / *greatest post-fixed point* statements. Planned shape, on the complete lattice `X → EReal`: `J* = OrderHom.lfp (J ↦ J̄ ⊔ T J)` — the least `J` with `J̄ ≤ J` and `T J ≤ J` — and dually `J* = OrderHom.gfp (J ↦ J̄ ⊓ T J)`; stated additionally in elementary form. (An earlier version proposed `lfp` on the interval `Set.Ici J̄`; the pinned Mathlib has a `CompleteLattice` instance for `Set.Iic` but none for `Set.Ici` — found by the Reviewer, recorded in `Inventory.lean`.)
- VI statements (I3, D3) are stated with explicit limits (`⨆ k, T^[k] J̄`, `⨅ k, T^[k] J̄`). They must **not** be derived from Kleene's theorem in general: under Assumption I the operator `T` need not be continuous from below (ADP3 Example 4.3.3), which is the whole content of the compactness hypothesis in I3.
- Assumption I must be taken with all three parts; part (c) is missing from the working version in `AGENTS.md` and I1 fails without it (`DEFINITIONS.md` X-11).
- Not validated by code beyond the instance check (Layer N would start at P5).

### D6 — Matrices: **`Matrix (Fin n) (Fin n) ℝ`, Loewner order via `open scoped MatrixOrder`, norm-free Schur stability**
- `A ≤ B ↔ (B − A).PosSemidef` is `Matrix.le_iff`; the order is closed (`OrderClosedTopology`), which gives limits of monotone sequences (LQ3). Confirmed in `Inventory.lean`.
- `SchurStable M := Tendsto (fun k => M ^ k) atTop (𝓝 0)` with the default (entrywise) topology.
- For the two results that mention a norm (LQ5, LQ6): the ℓ²-operator norm as a scoped local instance (`Matrix.instL2OpNormedRing` exists). To be confirmed at G2.
- The definition stays norm-free, as `AGENTS.md` asks. For the stretch goal of LQ0 ("⇔ spectral radius < 1") the pinned Mathlib offers a real-valued substitute: `gelfandRadius : A → ℝ` for any seminormed ring, with `norm_pow_le_mul_pow_of_gelfandRadius_lt` (geometric decay of `‖a^n‖`) and `Matrix.gelfandRadius_mul_comm` (checked in `Inventory.lean`). The earlier reason given here ("Mathlib's Gelfand formula is for ℂ-algebras") was out of date: that is true of `spectralRadius`, not of `gelfandRadius`.
- Prior art to reuse or cite rather than rebuild: Schur stability and Stein's theorem (Tau Ceti), Hewer's iteration (LeanEconomics) — see §10.

### D7 — Generality: **as proposed in `AGENTS.md`**
Layers C and N are fully general in `X` and `U`, with no measurability. Stochastic instances are finite. Borel models are a P8 feasibility study.

## 2. Further decisions taken during P0

| ID | Decision | Reason |
|---|---|---|
| D8 | **`limsup` statements are stated junk-free.** For "`limsup_k a_k ≤ c`" T1 proves (i) an explicit bound for every `k`, (ii) `∀ η > 0, ∀ᶠ k, a_k ≤ c + η`, and (iii) the `Filter.limsup` form as a corollary | `Filter.limsup` of an unbounded real sequence is a junk value, so (iii) alone could be vacuous |
| D9 | **Monotonicity is assumed only on `B(X)` in Layer C** (`Model.MonotoneOn`), with `Model.Monotone` (all of `R(X)`, as in ADP3) implying it | Every proof in Ch. 2 uses it only there; the converse direction of Prop. 2.1.3 is otherwise unprovable (A-004, A-005) |
| D10 | **`α ∈ [0,1)`** instead of `(0,1)` | Strictly more general; nothing in Ch. 2 uses `α > 0` (A-003) |
| D11 | **The contraction assumption is a `Prop`-valued structure** `Model.Contractive M v α` with fields `α_nonneg`, `α_lt_one`, `Tμ_mem`, `bddBelow_H`, `contraction`; the operators on `B(X)` are `hC.Tμ μ`, `hC.T`; `hC.Jμ μ` and `hC.Jstar` are `ContractingWith.fixedPoint`s. "`T J ∈ B(X)`" is a derived theorem, not a field | "Assumption 2.1.2 holds" must be a proposition (it occurs inside an "if and only if" in Prop. 2.1.3). The membership of `T J` follows from the other fields (Reviewer; `Model.isWBdd_T_of_isWBdd_Tμ`). Known wrinkle: `hC.Jstar` depends on the proof term and on `α`, so a congruence lemma will be needed when two moduli are in play |
| D12 | **`J*` exists twice**: as `inf_π J_π` and as the fixed point `Model.Contractive.Jstar`; their equality is part of C3. **For real-valued models `J_π` is `EReal`-valued** (`Model.JπE`, `Model.JoptE`); the generic `Model.Jπ`, `Model.Jopt` require a complete lattice and cannot be used at `ℝ` | Follows ADP3: Ch. 1 defines the first, Ch. 2 the second (X-4). Under Assumption 2.1.2 `J_π` can be `+∞`; with a real `limsup` the planned statement "`J* = inf_π J_π`" was false in Lean (A-013; Reviewer Finding 2). This is D8 applied to pointwise `limsup`s |
| D13 | **No `module` keyword yet** | Mathlib `v4.37.1` only warns; adopting the module system is a dedicated PR (rule 2.3) |
| D14 | **Statement-freeze branches are named `statements/P<k>`**; `main` is always sorry-free. The hygiene script has a flag `--allow-sorry`, which the CI workflow passes only on such branches (the script itself cannot tell which branch it is on). Even with the flag, axioms other than `sorryAx`, `stop`, `native_decide` and the like remain violations | `AGENTS.md` asks for statements "in a dedicated PR"; there is no remote yet |
| D15 | **Counterexamples to source statements live in `lean/AbstractDP/Counterexamples/`** and are held to the same hygiene as theorems | They are findings (output 2 of the mission) |
| D16 | **`Contractive/Assumption.lean` is added to the layout** of `AGENTS.md` §4.1; it holds the assumption, the operators, C1 and the definitions of `J_μ`, `J*` | `J_μ` and `J*` are defined through `ContractingWith.fixedPoint`, which takes a proof of C1 as argument — see §4 for why C1 was proved rather than left as `sorry` |
| D17 | **`DEFINITIONS.md` is a master file**; the long transcriptions for Layers N, SC, LQ are in `definitions/*.md` | 2 000 lines in one file is unreviewable |

## 3. What exists in Lean on `main` (sorry-free; every constant's axioms ⊆ `propext`, `Classical.choice`, `Quot.sound`)

| File | Content | Status |
|---|---|---|
| `Inventory.lean` | 139 Mathlib names checked with a local `inventory_check` command; 12 `example`s | `[LEAN]` |
| `Basic/Model.lean` | `Model`, `Policy`, `Tμ`, `T`, `Tπ`; `Jπ`, `Jopt` (complete-lattice value types); `JπE`, `JoptE` (real-valued models, `EReal`-valued costs); `Monotone`, `MonotoneOn` | definitions |
| `Contractive/Space.lean` | `Weight`, `IsWBdd`, `WBdd`, norm API, `CompleteSpace (WBdd v)` | `[LEAN]` |
| `Contractive/Assumption.lean` | `Model.isWBdd_T_of_isWBdd_Tμ`; `Model.Contractive`; `hC.Tμ`, `hC.T`; C1; `Jμ`, `Jstar`; fixed-point and uniqueness lemmas | `[LEAN]`; statements not frozen |
| `Counterexamples/Prop212.lean` | Counterexample to ADP3 eq. (2.1) as written, with the book's hypotheses in full strength | `[LEAN]` |

## 4. Deviation from the statement-freeze rule — **needs explicit PI acknowledgement**

`AGENTS.md` rule 2.2 says statements come first, with `sorry` proofs, and are frozen before proving. This was **not** followed for:

1. **C1 and the fixed-point/uniqueness parts of C2 and C3**, which are proved on `main`.
2. **The counterexample to eq. (2.1)** (evidence for an escalation, not a target statement) and the redundancy lemma `isWBdd_T_of_isWBdd_Tμ`.

The honest reason is **design validation before G0**, not necessity. An earlier version of this section claimed that C2–C10 could not even be stated unless C1 was a proved theorem; that is false — a definition may take a `sorry`-proved lemma as argument, as the Reviewer demonstrated. What proving C1 early did buy: it settled the shape of `Model.Contractive` (which fields, the `bddBelow_H` encoding, `α ∈ [0,1)`) against a real proof, and it exposed the topology clash of D4. What it cost: exactly what rule 2.2 guards against — the assumption structure was shaped while proving. The choices made on the way are logged (A-002, A-003, D-004). The statements of C1–C3 are not frozen and can be changed at G1 like any other.

## 5. Naming and style

- Namespace `AbstractDP`; source IDs in docstrings (`ADP3 Prop. 2.1.1(d)`, page, equation).
- Lean names follow Mathlib conventions (`norm_T_sub_le`, `contractingWith_T`, `eq_Jstar_of_T_eq`); the T1 IDs (C1, …) appear in docstrings and in `docs/BOOK_MAP.md`.
- Hypotheses are passed explicitly (`hC : M.Contractive v α`, `hM : …`), never as instances, so that each theorem shows exactly which assumptions it uses (the "robustness audit" needs this).
- Pointwise inequalities are stated in the bundled order of `WBdd v` (`J ≤ J' + c • WBdd.weight v`); a simp-normal pointwise form is provided by `WBdd.le_def`.

## 6. Instance IM1 (finite discounted MDP) — planned shape

`structure FiniteMDP (X U) [Fintype X]` with `ctrl`, `P : X → U → X → ℝ` (row-stochastic on admissible controls), `g : X → U → X → ℝ` with `|g| ≤ B` on admissible controls, `α ∈ [0,1)`; `toModel` with `H x u J = ∑ y, P x u y * (g x u y + α * J y)` (ADP3 Example 1.2.2); theorems `monotone`, `contractive : toModel.Contractive (Weight.one X) α`. All Layer C results are then obtained by instantiation, not re-proved. Real-valued transition matrices (rather than `PMF` or kernels) are chosen so that Track T2 can reuse the Bellman operators together with stationary distributions as plain vectors. Alignment with existing Lean MDP definitions is now a real question rather than a formality: LMLExplore, Tau Ceti, TorchLean and rlib each have a discounted-MDP layer (`LITERATURE.md` §9). If T1 continues, IM1 should be a thin instance plus bridge lemmas to one of them, not a fourth foundation. **Not drafted** (work stopped at the stop condition).

## 7. Risks

| ID | Risk | Mitigation |
|---|---|---|
| R-1 | `EReal` addition convention differs from ADP3's | See D1 |
| R-2 | Layer SC statements depend on which of two non-equivalent published versions is taken (book vs. SIAM paper: `definitions/SC.md`, findings 5–8) | G4 freezes against the book; discrepancies logged |
| R-3 | LQ: the fully proved local source (controllable + observable) does not literally cover the project's hypotheses (`Q ≻ 0`, `R ≻ 0`, a stabilizing gain exists); Hewer's and Kleinman's papers are not in the local library | LQ1–LQ3 under exactly these hypotheses are reported formalized elsewhere (LeanEconomics `pi_converges`; §10). If LQ continues: cite or bridge for LQ0–LQ3, prove LQ4 directly, obtain the two papers before G2 |
| R-6 | Prior-art searches are unreliable: the first survey missed three public libraries, and the second could not search the largest one | Treat every "nothing found" as a belief (`CLAIMS.md` J-1); have the decisive files read and compiled before any novelty claim |
| R-4 | Mathlib bumps rename declarations | `Inventory.lean` fails the build; bumps only in dedicated PRs |
| R-5 | The directory name `DP_lean ` ends with a space; some tools mishandle such paths | No failure so far with `lake`; consider renaming before a remote is created |

## 8. "Layer 0" (order-theoretic ADP after Sargent–Stachurski) — **overtaken; PI decision requested**

`LITERATURE.md` §6 (survey of 2026-12-17) proposed a new Layer 0 from which Bertsekas's models would be derived. The re-check found that this layer **already exists in Lean** (LeanEconomics/DynamicProgramming: Sargent–Stachurski Vol. 1 Ch. 9 and Vol. 2 Ch. 2–5, 7, including the optimality theorems and convergence of value function, optimistic and Howard policy iteration). Recommendation: **do not build it.** Independently of that, it would not have carried Layer C: the Layer C targets are norm bounds, and Sargent–Stachurski maximize, so every use would go through `OrderDual`. Layer N is where the order-theoretic view pays off, and D5 adopts it there with Mathlib's own fixed-point API.

## 9. Proposed changes to the target list — **PI decision requested**

| # | Proposal | Why |
|---|---|---|
| S-1 | C3: formalize the `ε`-optimal-policy claim in the weighted form `J* ≤ J_{μ_ε} ≤ J* + ε v` | ADP3 eq. (2.1) is false as written for unbounded `v` (A-001, machine-checked) |
| S-2 | C5: include Prop. 2.1.3 in the repaired form "given that `T_μ`, `T` map `B(X)` into itself, [monotone on `B(X)` and (1.8)] ⇔ (2.2)" | The printed "if" direction fails (A-005) |
| S-3 | Add **C6-tight**: Example 2.2.1 (two states; the bound (2.6) holds with equality) to P3 | A finite certificate at almost no cost |
| S-4 | C8, C10: state the non-asymptotic bounds first (D8) | Junk-free |
| S-5 | C11: statement shape "for every `η > 0` there is a finite MDP and an approximate-PI run whose `limsup` error exceeds the bound minus `η`" | NDP Example 6.4 approaches the bound; it does not attain it |
| S-6 | I1, D1: use the source form (least super-solution above `J̄`; greatest sub-solution below `J̄`) | Stronger than "smallest/largest fixed point", and it is what Props. 4.3.3, 4.3.6 say |
| S-7 | **LQ7: delete the candidate conjecture "`K ⪰ K*` ⇒ `K ∈ R`".** Replace by (i) the statement "`K ⪰ 0`, `F(K) ⪯ K` ⇒ `K ∈ R`" (`[PROOF-DRAFT]`, three-line Lyapunov argument, `CLAIMS.md` P-8), (ii) the counterexample below as a Lean theorem, (iii) the open question of a sharp description of `R` | The conjecture is false for `n = 2`: `A = [[0,1],[0,0]]`, `B = (0,1)ᵀ`, `Q = I`, `R = 1`, `K* = diag(1,2)`, `K = K* + t (2,1)(2,1)ᵀ` gives closed-loop eigenvalues `{0, −2t/(3+t)}`, unstable for `t ≥ 3`. Exact-arithmetic check: `py/lq7_counterexample.py` (`[PROOF-DRAFT]`) |
| S-8 | LQ0–LQ3: do not redo; cite or bridge to the existing Lean developments (§10). LQ4: prove directly (it is not in the Bertsekas sources, and was not found in the existing libraries) | The local *textual* sources assert LQ2 without proof, but a Lean proof of Hewer's iteration under T1's hypotheses is reported to exist (LeanEconomics `pi_converges`). Not reviewed by the Reviewer |
| S-9 | IM2: state for finite `U(x)`, as `AGENTS.md` already says ("Finite SSP") | The finite case avoids the compactness Assumption 3.5.2 and the unproved-in-the-book Prop. 3.5.3. (An earlier version of this row gave A-009 as the reason; that was wrong — A-009 concerns the *weak* SSP conditions, and IM2 is stated under the strong ones) |
| S-10 | Layer N: Assumption I with all three parts (a)–(c) | `AGENTS.md` omits (c); I1 is false without it (`DEFINITIONS.md` X-11) |

## 10. Consequences of the literature re-check of 2026-12-27 — **stop condition; PI decision requested**

`AGENTS.md` §5, P0 step 2: "If an `AbstractDP`-like Lean library exists, stop and report." Details and URLs: `LITERATURE.md` §9. In terms of this design:

| Part of the design | Status after the re-check |
|---|---|
| Layer C core (C1–C5, C7, C9) | Exists in Lean in a different but equivalent-in-spirit form: LMLExplore's `IsBlackwell` (monotone and `T(x + c•e) ≤ T x + γc•e`) is ADP3's condition (2.2) on an ordered vector space with order unit. T1's version differs in: explicit `H(x,u,J)` with constraint sets `U(x)`; weighted sup-norm on an arbitrary state space; minimization. Those are exactly the items LMLExplore's roadmap declares out of scope, and exactly what Layers N and SC need |
| C6, C10 | Partial relatives exist (rlib; LMLExplore approximate VI in a different form) |
| C8, C11 | Nothing found |
| IM1 | Several discounted-MDP layers exist |
| Layer 0 | Exists (LeanEconomics) |
| LQ0–LQ3 | Exist (Tau Ceti: Schur stability, Stein's theorem, DARE; LeanEconomics: Hewer's iteration under `Q ≻ 0` and a stabilizing initial gain) |
| LQ4–LQ8 | Nothing found |
| Layers N, SC; IM2, IM3 | Nothing found; two of the three libraries declare SSP and total-cost models out of scope |
| The assumption audit of ADP3 | Not found elsewhere; independent of who formalized what |

**What the existing code in this repository is worth under each option** (`STATUS.md` §1):
- *Re-scope (A).* `Basic/Model.lean` and `Contractive/*` (about 600 lines) are the substrate the semicontractive layer needs and are not duplicated effort in the sense that matters: no existing library offers `U(x)` and general state spaces. They should gain bridge lemmas (`Model.Contractive` ⇒ the Blackwell-type conditions of the existing libraries), so that results proved elsewhere can be imported rather than re-proved.
- *Stop (B).* The findings (`ASSUMPTIONS_LOG.md`) and the two counterexamples stand on their own; the Lean core is small enough to archive.
- *Continue as specified (C).* C1–C7, C9 and LQ0–LQ3 would be re-proofs of existing results.

**A caution that cuts both ways.** All three libraries are written by AI agents, two of them by their own description without expert review of statements. This track's own P0 produced two wrong designs that only the compiler and the Reviewer caught (D-004, A-013). "Exists in Lean" is therefore not the same as "is the right statement"; an audit of how those libraries state the Bertsekas results would be a natural, small extension of the assumption audit.
