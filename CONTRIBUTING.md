# Contributing

Contributions are welcome: new instances, proofs of open targets (`docs/ROADMAP.md`), bridge lemmas to other libraries, and corrections — including corrections to our reading of the sources.

## Ground rules

1. **`scripts/hygiene.sh` must pass.** No `sorry`, `admit`, `stop`, `axiom`, `native_decide`, `decide +native`, or disabled heartbeat limit on `main`; the axioms of every constant must be among `propext`, `Classical.choice`, `Quot.sound`.
2. **Every definition and theorem has a docstring that cites its source** (document, section, proposition or equation, printed page). If a statement deviates from the source — an added hypothesis, a different convention — say so in the docstring and add an entry to `ASSUMPTIONS_LOG.md`.
3. **State before you prove.** For anything beyond a helper lemma, open the pull request with the statement (and a `sorry`) on a branch named `statements/<topic>`, so that the statement can be compared with the source before effort goes into the proof. Do not adjust a statement to make a proof go through without saying so.
4. **Hypotheses are explicit arguments**, not instances, so that each theorem shows what it assumes.
5. **Beware of junk values**: real infima of unbounded sets, real `limsup`s of unbounded sequences, division by zero. See `docs/METHOD.md` §7.
6. **Never use a Mathlib name you have not compiled.** If your contribution relies on a Mathlib declaration that is not yet in `lean/AbstractDP/Inventory.lean`, add it there.
7. **Mathlib bumps** are separate pull requests.

## Reporting a suspected error in a source

If you believe a statement in a cited book or paper is false as written, open an issue with: the exact reference (number, printed page); the literal statement; a counterexample that satisfies **all** hypotheses of the source, standing assumptions and conventions included; and whether a charitable reading rescues it. Counterexamples are most convincing as Lean files under `lean/AbstractDP/Counterexamples/`.

## AI assistance

Most of this repository was written by AI agents under human direction (`AI_LOG.md`). AI-assisted contributions are welcome under the same rules; say in the pull request which parts were machine-generated and how they were checked. Machine-checked does not mean correctly stated: a human or an independent reviewer should compare statements with sources.

## License

By contributing you agree that your contribution is licensed under the Apache License 2.0 (`LICENSE`).
