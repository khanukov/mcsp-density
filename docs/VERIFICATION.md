# Checking the statements

The [manuscript](../paper/verified-gap.pdf) has seven numbered statements. The names below are in `Direct`. The [transcript](audit.log) includes the two machine types, the promise, the principal definitions and the theorem types. [Audit.lean](../Audit.lean) regenerates these reports.

| Paper | What to check | Lean |
|---|---|---|
| Section 1, Theorem 1 | Time-local containment, states and alphabet quantified inside the eventual bound, mask fixed before counting seeds | [Gap.Result, Gap.both](../MCSP/Direct/Tolerant.lean), [Gap.Result.probability](../MCSP/Direct/Publication.lean) |
| Corollary 2 | Existence of a genuinely accepted input, followed by a universal quantifier over accepting paths | [Gap.Solves, Gap.Hard, Gap.hardest](../MCSP/Direct/Tolerant.lean) |
| Lemma 3 | Circuit counts, Hamming volume, inclusion and proper NO side | [yes_iff](../MCSP/Direct/CircuitInterface.lean), [Gap.mem_close, Gap.volume, Gap.sparse](../MCSP/Direct/Noise.lean), [Gap.nontrivial](../MCSP/Direct/Tolerant.lean) |
| Lemma 4 and Section 3 | Integer equality of exponents with the bound on the iterate, binary synthesis and sampler | [Orbit.coverBounded](../MCSP/Direct/Orbit.lean), [Orbit.matrix](../MCSP/Direct/OrbitMatrix.lean), [Orbit.evaluateBuild, Orbit.budget](../MCSP/Direct/OrbitCircuit.lean), [Orbit.source, Orbit.samples](../MCSP/Direct/OrbitRate.lean) |
| Theorem 5 | General density transfer, including the $L+N$ deadline | [Gap.density](../MCSP/Direct/Tolerant.lean), [Gap.withSource, Gap.finite](../MCSP/Direct/Thin.lean), [lowerBy, originalBy](../MCSP/Direct/Finite.lean) |
| Theorem 6 | Loaded tape, full soundness, exponential tail and worst YES case | [Loaded.Exec](../MCSP/Direct/Loaded.lean), [Loaded.loadedTail](../MCSP/Direct/LoadedRate.lean), [Loaded.fromGrowth, Loaded.mcsp, Loaded.roundedMCSP](../MCSP/Direct/LoadedFull.lean), [Loaded.probability](../MCSP/Direct/LoadedProbability.lean) |
| Corollary 7 | One seed for two fixed exact machines | [Gap.simultaneous](../MCSP/Direct/Publication.lean), [bracket, roundedBracket](../MCSP/Direct/Limits.lean) |

In [Publication.lean](../MCSP/Direct/Publication.lean), `Gap.publication` takes only $0<\mu$, $\mu<1$ and $2/\mu<c$ with integer $c$. It supplies both choices of threshold. The stream and loaded conclusions use the same `Orbit.samples`. `Gap.hardest` chooses the integer parameter internally. In `Gap.Hard` the unshifted $x$ can depend on the fixed mask. No statement interchanges these quantifiers. The project does not assume a multiplication-rank bound or an external source construction.

## What the machine definitions permit

- [Machine.lean](../MCSP/Direct/Machine.lean) gives the local transition relation. It reads the input even when the cursor stays. The cursor saturates at the end marker. Reaching a final state suffices. The tape starts blank and the leftmost position is zero.
- [Loaded.lean](../MCSP/Direct/Loaded.lean) builds a run by one transition per constructor. The crossing histories are outputs of the derivation, unavailable to the transition relation. This proof does not need a count of tape symbols.
- [Circuit.lean](../MCSP/Direct/Circuit.lean) stores available Boolean functions as wires. Duplicate wires add no computational power because fan-out is free. Each new function comes from a gate on existing wires. Padding reconciles exactly $S$ construction stages with at most $S$ gates. [Address.lean](../MCSP/Direct/Address.lean) identifies an address with its binary digits.
- $S$ is fixed by the length. No separate encoded threshold or advice tape is supplied. Allowing the stream transition relation to vary by length is an explicit strengthening. The loaded bound is for fixed machines. A fast fraction is over polynomial coefficients, without assuming different coefficients always produce different tables.

## Validation and limits

A clean build of the project used Lean 4.19.0 and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The dependency audit covered 88 declarations. The only permitted primitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The script checks the source files and requires their project import closure to agree with the on-disk module list.

[KernelReplay.lean](../scripts/KernelReplay.lean) passes 734 safe declarations from 34 project modules to Lean's replay API against the Mathlib environment. The helper excludes 512 entries marked unsafe or partial, such as compiler implementation helpers. It rejects project axioms and checks that the main endpoints appear in the reconstructed environment. The replay uses Lean's own kernel and imports Mathlib as its base. It does not rebuild Mathlib from foundations or validate the English interpretation. Inspect the printed hypotheses separately from axiom reports.

[Regression results](tests.txt) include field evaluations, exponent identities, Hamming balls, fixed versus seed-dependent translations, and 243 parameter combinations. At $n=1024$, $\mu=1/4$, $c=9$ the sufficient width condition fails. A regression records that fact. No asymptotic theorem here promises useful constants at laboratory lengths.

## Questions for an independent reader

1. Compare the binary ordering, unit moves, left edge, stationary input reads and acceptance convention with the intended literature model.
2. Check [Match.parts, readWeave and splice](../MCSP/Direct/Machine.lean) at a simultaneous strip crossing and epoch change. Confirm that [serial_sound](../MCSP/Direct/Encoding.lean) records the new symbol, and [block_count](../MCSP/Direct/Touch.lean) accounts for partially touched blocks.
3. In [Counting.lean](../MCSP/Direct/Counting.lean), check that seed multiplicities are measured unconditionally. For loaded input, verify why [the spliced acceptances](../MCSP/Direct/LoadedCount.lean) need unrestricted soundness.
4. Recount gates at the literal size threshold, including the selector. Confirm that the coefficients specify wiring after the seed is chosen.
5. Compare the two input conventions, quantifiers and error conditions with the sources in [the priority review](PRIORITY.md).

## Remaining upper-bound problem in draft 0.4.0

The earlier [proof scope](https://github.com/khanukov/mcsp-density/blob/e1fd453ee3f131be3451292249caa55a63457815/docs/VERIFICATION.md) includes formal certificate, scan and counter lemmas. They do not produce a single finite transition relation and a composed run. A complete theorem would quantify a fixed recognizer before all input lengths, establish exactness on arbitrary words, and construct an accepting run within $O(NSn)$ for each source word for rational $\mu$. This still requires track initialization, length and integer checks, general recognition, the complete sequence of scans, and a physical step bound including delimiter and repositioning costs. Even that theorem would apply to the source, with no matching time guarantee for arbitrary YES inputs.
