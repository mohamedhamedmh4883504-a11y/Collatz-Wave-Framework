# Collatz AI Lab · Research Handoff Through Round 25

This handoff brings together the available project material from Rounds 1–25. Coverage varies by round. Some research survives as original reports, while other work is available through Lean revisions, research summaries, or references in the conversation.

## Start here

| File | Contents |
|---|---|
| `CollatzRound25_Handoff.lean` | The exact uploaded Round 21 Lean source followed by a documentary appendix through Round 25 and an index of the original declarations. |
| `CollatzRound25_Research_AR.md` | Arabic research reference with definitions, constants, proof sketches, dependencies, and open tasks for researchers A–E and Astra. |
| `CollatzRound25_Expanded_Sources.zip` | The handoff files, original upload, available reports, historical Lean revisions, and selected research messages. |

In the expanded archive, `sources/` contains the original upload and available reports. `historical/` includes nine original reports from Rounds 1–3, Round 4 assignments, and later local Lean revisions. `chat-research/` contains selected research messages from Rounds 23–25, including the referee's results on the three obstructions and independent lattice directions. The first conversation excerpt is truncated at the available source limit.

## Research questions

- **Restricted difference model.** For positive integer paths satisfying `2048 x[t+1] = 2187 x[t] + 17 δ[t]` with `δ[t] ∈ {-1, 0, 1}`, let `G(N)` be the least positive starting value that permits an `N`-step path. The goal is to prove `G(N) ≥ A · 2^(bN)` for some positive constants `A` and `b`. Round 25 records conditional lower bounds on successive minima of a derived Hankel kernel lattice. A conflicting upper bound and coverage beyond the early full-rank case remain open.
- **Nontrivial Collatz cycles.** The cycle work studies the ratio between the largest and smallest odd elements of a cycle. The immediate tasks include ruling out the critical carry transition and closing the remaining energy and density cases. The general Collatz conjecture remains open.

## Lean verification

The first 548,071 bytes of the handoff match the uploaded Round 21 source, as verified by SHA-256. The appendix is a Lean comment and introduces no declarations, axioms, or placeholder proofs. Compilation with Lean and Mathlib was not verified in this handoff. Use the original declarations and their explicit hypotheses when building formal dependencies. Treat reported proofs, finite computations, and open conjectures according to the status recorded in the research reference.
