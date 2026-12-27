# Track <ID> — <title>

> Agent instructions · Version <date> · PI gates: G0–G<n>

## 0. Mission
<Two or three sentences. What is to be built or decided, and what counts as success.>

Outputs:
1. <output 1>
2. <output 2>

## 1. Context and prior work
| Item | What it gives us | Where |
|---|---|---|
| <paper / library> | <…> | <link> |

Primary sources (transcribe exact hypotheses from these, not from this file): <list>

## 2. Operating rules (binding)
1. **Truth labels** on every claim: `[LEAN]`, `[PAPER]`, `[PROOF-DRAFT]`, `[REVIEWED]`, `[NUMERICAL]`, `[CONJECTURE]`.
2. **Statement freeze.** Lean statements are written first, with `sorry` proofs, and frozen at a PI gate. Any later change needs a new sign-off and a `DECISIONS.md` entry. Never adjust a statement to make a proof go through without logging it.
3. **Lean hygiene.** Pinned toolchain; `scripts/hygiene.sh` green (no `sorry`, `admit`, `axiom`, `native_decide`, disabled heartbeats; axioms of every constant ⊆ `propext`, `Classical.choice`, `Quot.sound`); every library name verified by compilation; every theorem's docstring cites its source.
4. **The source wins** where this file and the source disagree; log the discrepancy.
5. **Assumption log.** Every extra or changed hypothesis goes into `ASSUMPTIONS_LOG.md` with a severity: `cosmetic` / `implicit-but-standard` / `genuinely-missing` / `statement-false-as-written`.
6. **Escalate** when a source statement appears false, the scope must change, a candidate solution of an open problem appears, or you want an axiom.
7. **Provenance** in `AI_LOG.md`.
8. **Nothing is made public** without the PI.

## 3. Targets
IDs are stable; use them in Lean docstrings and in `docs/BOOK_MAP.md`.

| ID | Statement (informal; the exact form is fixed in `DEFINITIONS.md`) | Source | Priority |
|---|---|---|---|
| <T1> | <…> | <…> | <P1> |

## 4. Phases, gates, stop conditions
- **P0 — setup, literature, design (gate G0).** Skeleton and hygiene; Librarian (**stop and report if <the target already exists / is solved>**); inventory of the proof library; transcription into `DEFINITIONS.md`; `DESIGN.md`. G0: the PI approves `DEFINITIONS.md` and `DESIGN.md`.
- **P1 — statement freeze (gate G1).** Statements with `sorry`; Reviewer check against `DEFINITIONS.md`. G1: the PI freezes.
- **P2 — proofs.** Acceptance: sorry-free, axiom audit clean, logs updated, Reviewer report.
- <further phases>

Each phase ends with a Reviewer report in `REVIEWS/` and a `STATUS.md` update.

## 5. Out of scope
<…>
