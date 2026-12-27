# Track template

Copy this directory into the root of a new repository, rename `AGENTS.template.md` to `AGENTS.md`, and fill in the placeholders marked `<…>`. The method these files serve is described in `docs/METHOD.md` of the AbstractDP repository; that repository's own top-level files are a filled-in example.

| File | Fill in at the start | Updated |
|---|---|---|
| `AGENTS.template.md` | mission, targets, sources, phases, stop conditions | only by the PI |
| `STATUS.md` | phase | end of every session |
| `DECISIONS.md` | — | whenever a decision is taken |
| `DEFINITIONS.md` | sources table | phase 0 |
| `LITERATURE.md` | — | start of every phase |
| `CLAIMS.md` | — | end of every session |
| `ASSUMPTIONS_LOG.md` | — | whenever a source statement needs repair |
| `AI_LOG.md` | agents and roles | end of every session |

Also copy `scripts/hygiene.sh`, `scripts/hygiene.py`, `scripts/Axioms.lean` (change the package name in the last line of the audit) and `.github/workflows/ci.yml`.
