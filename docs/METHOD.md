# METHOD — running an AI-assisted formalization track

This document describes the working method behind this repository, so that others can run a similar track: a research question in dynamic programming or control, worked on mostly by AI agents, with a human principal investigator (PI) who owns problem selection, statement sign-off and final judgement. It generalizes the rules of the research program this repository belongs to and adds what the first phase taught us. The repository itself is the worked example: every file named below exists at the top level.

## 1. When the method fits

It fits problems whose results are **crisp statements with finite, checkable certificates**: an inequality with explicit constants, a counterexample given by a small matrix or a small Markov decision process, an algorithm with a convergence bound. A Lean proof then closes the loop. It fits badly where the statement itself is vague, or where the certificate is an experiment.

## 2. Roles

| Role | Does | Never does |
|---|---|---|
| **PI** (human) | Chooses targets, approves definitions and designs, freezes statements, signs every gate, approves anything public | — |
| **Builder** (agent) | Writes code, Lean and proof drafts; keeps the logs | Approves its own gates; changes a statement to make a proof go through |
| **Reviewer** (agent, fresh context) | Tries to break every claim; checks statements against the sources | Reviews its own output; sees the Builder's reasoning |
| **Librarian** (agent) | Prior-art and priority checks at the start of every phase | Reports from memory what it did not fetch |
| **Transcriber** (agent, optional) | Page-referenced transcription of source statements | Judges novelty; writes Lean |

Separate agents for separate roles is not bureaucracy. In the first phase of this track the Reviewer found a justification that was untrue and five ways around the hygiene check, which the Builder had not seen, and a committed definition that made a planned theorem false (the Builder had met the same problem while drafting statements, but the faulty definition was still the one in the repository). A caveat on the word "separate": our reviewers are fresh-context instances of the same model as the Builder and are briefed by it. That removes shared context, not shared blind spots.

## 3. Truth labels

Every mathematical claim in notes, commits and reports carries exactly one label, and labels are never upgraded without the evidence.

| Label | Meaning |
|---|---|
| `[LEAN]` | Proved in Lean, sorry-free, axioms audited, build green; commit recorded |
| `[PAPER]` | Proved in a cited source; theorem number given |
| `[PROOF-DRAFT]` | Human-readable proof written, not independently reviewed |
| `[REVIEWED]` | Proof draft passed the Reviewer **and** the PI |
| `[NUMERICAL]` | Numerical evidence only, with a committed script |
| `[CONJECTURE]` | Belief, with reasons |

A number without a committed script gets no label.

## 4. Files of a track repository

| File | Purpose |
|---|---|
| `AGENTS.md` | The track instructions: mission, targets with stable IDs, rules, phases and gates |
| `STATUS.md` | Phase, done / next / blockers, escalations. Updated at the end of every session; read first in the next |
| `DECISIONS.md` | Every design and statement decision: date, decision, rationale, **approver** |
| `DEFINITIONS.md` | Exact transcription of source definitions and hypotheses with page and equation references |
| `LITERATURE.md` | Dated searches, sources, verdicts |
| `CLAIMS.md` | Every claim with its truth label and a pointer to the evidence |
| `ASSUMPTIONS_LOG.md` | Every place where a source statement needed an extra or different hypothesis |
| `AI_LOG.md` | Which agent produced which idea, construction, proof or code — and which errors agents made |
| `REVIEWS/` | Reviewer reports |
| `lean/`, `py/`, `scripts/` | Lake project; exact-arithmetic and numerical checks; hygiene tooling |

Templates are in `templates/track/`.

## 5. Phases and gates

1. **Setup, literature, design.** Skeleton, pinned toolchain, hygiene check; prior-art search; inventory of what the proof library already offers; transcription of the sources; design document. Gate: the PI approves definitions and design.
2. **Statement freeze.** Statements are written in Lean first, with `sorry` proofs. The Reviewer checks them against the transcription: quantifier order, which hypotheses are used. Gate: the PI freezes them. After the freeze any change — an added hypothesis, a changed definition, a weakened conclusion — needs a new sign-off and a `DECISIONS.md` entry.
3. **Proofs.** Proof agents may not alter statements. A statement found false is *reported*, not repaired.
4. **Review and write-up.** Every phase ends with a Reviewer report and a `STATUS.md` update.

**Stop conditions** are written into the track file in advance ("if the target has been solved, stop and report") and are obeyed even when inconvenient. This track stopped once, on finding prior art, and was re-scoped by the PI.

**Escalate to the PI** when a frozen statement looks false, a published result looks wrong, a candidate solution to an open problem appears, a phase overruns, or the scope must change.

## 6. Lean hygiene

- Pinned `lean-toolchain` and `lake-manifest.json`; dependency bumps only in dedicated changes.
- No `sorry`, `admit`, new `axiom`, `native_decide`, or disabled heartbeat limit on the main branch.
- **Audit semantically, not textually.** `scripts/Axioms.lean` walks every constant of the package and reports any axiom other than `propext`, `Classical.choice`, `Quot.sound`. A text scan for the word `sorry` is easy to defeat (`stop`, `decide +native`, an `axiom` hidden behind `set_option … in`, string-literal tricks); the first version of our scan was defeated five ways.
- **Never use a library name from memory.** `lean/AbstractDP/Inventory.lean` lists every Mathlib declaration the design relies on and fails the build if one disappears.
- Every theorem's docstring cites its source (section, equation, proposition, page).
- Hypotheses are passed explicitly, not as instances, so each theorem shows which assumptions it uses.

## 7. Traps we fell into, so that you need not

1. **Junk values.** In Lean, `⨅` over a set of reals that is unbounded below, `limsup` of a real sequence that is unbounded above, and division by zero all return a number. A statement can then be vacuous or false without looking it. Take infima and `limsup`s in `EReal`, or carry a boundedness hypothesis, and state "`limsup ≤ c`" also in the explicit form "for every `η > 0`, eventually `≤ c + η`".
2. **Inherited instances.** A subtype of a function space inherits the product topology. A normed structure on top of it gives two topologies, and `Tendsto` may silently mean pointwise convergence. Use a structure.
3. **Weaker encodings and counterexamples.** If your Lean assumption is weaker than the book's (good for theorems), a counterexample must still satisfy the book's assumption in full, or it refutes nothing.
4. **Prior art is not found by web search.** Our first survey concluded that nothing existed; three public Lean libraries did. They were found through the code host's API, project roadmaps and the community chat — not through search engines. Treat "nothing found" as a belief, and have decisive files read and compiled.
5. **"Exists in Lean" is not "is the right statement".** Machine-checked libraries written without expert review of statements can prove the wrong thing. Compare statements with sources, not names with names.
6. **Transcribe from the rendered page.** Text extraction of a PDF loses primes, bars and quantifier scopes.
7. **Keep the status file true before the review, not after.** Our Reviewer's only blocking finding was that the most important fact of the phase was in a note but not in `STATUS.md`.
8. **Proving before freezing shapes the statement.** We proved a few results early "for design validation" (`DECISIONS.md` D-005, D-006). It worked, and it is exactly what the freeze rule exists to prevent. Later, with the PI's approval (D-020), the contractive layer, the finite-MDP instance, the LQ files and the foundations for Chapters 3–4 were all proved before any statement was frozen, and the comparison with the sources was done afterwards (`REVIEWS/R2_…`, `REVIEWS/R3_…`). For some of these files the proving agent also wrote the statements. **This repository is therefore an example of the logs and the tooling, not of gate 2 in §5.** If you deviate, say so in `DECISIONS.md` and ask — and do not describe the process afterwards as if you had not.
9. **Numbers need scripts.** A percentage reported by an agent whose script was not kept could not be reproduced.

## 8. Starting your own track

1. Copy `templates/track/` into a new repository and fill in `AGENTS.md`: mission, targets with IDs, sources, phases, stop conditions.
2. Copy `scripts/` and adapt the package name in `scripts/Axioms.lean`.
3. Pin a toolchain; make `scripts/hygiene.sh` pass on an empty library before writing mathematics.
4. Run the Librarian before anything else, with access to the code host's API.
5. Transcribe, design, and stop for the first gate.
