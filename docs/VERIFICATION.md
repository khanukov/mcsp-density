# Verification scope for version 0.4.0

Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. The default target imports all project modules. [Audit.lean](../Audit.lean) prints dependency reports and the main theorem types. The [saved transcript](lean-audit.txt) is from a local build with cached dependencies, including the counter extension after the clean lower-bound build.

After building, [replay.sh](../scripts/replay.sh) loads a base environment with the Mathlib imports and sends the project's safe, non-partial declarations to Lean's kernel using [Environment.replay](../scripts/KernelReplay.lean). It rejects project axiom declarations and checks that the principal endpoints were introduced in the replay. Generated implementation helpers marked unsafe or partial are excluded by this Lean API. This is a second kernel pass over the statements actually present in the code. It provides no proof of any omitted theorem.

## Loaded input lower bound

Theorem 10 in §8 has a complete Lean proof. The objects below are in the namespace `Direct.Loaded`. The two machine definitions have different initial configurations and different transition types.

| File | What to inspect |
|---|---|
| [Loaded.lean](../MCSP/Direct/Loaded.lean) | `TM` has no input head. Its initial symbol map covers both bits and blank. Each `Exec.next` writes one symbol and moves by at most one cell. `charge`, `weave` and `paste` use actual paths of potentially unequal lengths. |
| [LoadedCount.lean](../MCSP/Direct/LoadedCount.lean) | `pick` selects cheap cuts. `assemble` preserves the crossing lists for later splices. `count` uses marginal projections, with multiplicities of the seeds. Record classes may overlap. |
| [LoadedRate.lean](../MCSP/Direct/LoadedRate.lean) | `loadedTail` applies to any finite seed type satisfying the marginal spread bound. It uses one cut after each of b cores, with padding and a per-cut cap H. |
| [LoadedFull.lean](../MCSP/Direct/LoadedFull.lean) | `coreScale` bounds the core size L between nS/B and nS. `tail` and `roundedTail` give fast mass at most 2 to the power −⌈L/2⌉. `mcsp` and `roundedMCSP` use completeness to obtain an accepted YES word. |
| [Comparison.lean](../MCSP/Direct/Comparison.lean) | `probability` gives the normalized bound with real exponent −nS/(2B) for either rounding via `bracket` or `roundedBracket`. |

The only finiteness needed for this count is that of the control. The theorem even permits an infinite work alphabet because a crossing exposes only the new state. The paper uses a fixed finite alphabet. An independent input cursor would also expose a position and invalidate this particular splice.

## Source-specific upper bound

**Theorem 11 is partially formalized.** The following proofs have no unproved mathematical premises beyond their stated domains. The distinction between the block-scan cost and the time of a fixed recognizer matters.

| File | Checked result |
|---|---|
| [OrbitRate.lean](../MCSP/Direct/OrbitRate.lean) | The chosen sampler now comes with an actual power basis and equality to `blockTable`. Merely knowing support and independence would not justify the coverage claim. |
| [Feedback.lean](../MCSP/Direct/Feedback.lean) | `quotient` constructs the algebra for arbitrary feedback. `sound` applies the generalized commutative-ring circuit bound. `complete` gives a single feedback vector and coefficient encoding at each ready length for every seed. |
| [Sweeps.lean](../MCSP/Direct/Sweeps.lean) | `scan` is a cell transducer. `translate`, `sweepMultiply`, `eval` and the two uniqueness lemmas check shifts, multiplication and Horner evaluation. Lists represent parallel tracks and slots. The semantics charges 2w for a width-w scan and return. |
| [Verifier.lean](../MCSP/Direct/Verifier.lean) | `characterization` identifies the block checks with polynomial output. `verified` gives soundness, coverage and a scan budget of 80NSn. `both` covers both roundings and both layout charges eventually for every integer c > 2/μ. The output comparisons are pointwise and the additional charges are specified in `budget`. |
| [Rational.lean](../MCSP/Direct/Rational.lean) | `guard_iff` verifies the integer power tests. `exactCertificates` proves the union of gate and polynomial certificates is exactly MCSP. `family_size` gives the cap 2^(n+nk) for the polynomial branch. |
| [ScanMachine.lean](../MCSP/Direct/ScanMachine.lean) | `roundTrip` executes a delimited transducer by 2w+2 actual transitions, including the two delimiters. `forced` rules out another accepting time from the same starting configuration. `Segment.stream` produces a stationary-input path fragment. `moveTrack` implements one physical unit shift. These fragments start on a prepared tape. |
| [Counter.lean](../MCSP/Direct/Counter.lean) | `counterMachine` implements a delimited binary increment or decrement with a width-independent transition table. `sequenceStep` checks wraparound and the final flag. `visit` is a permutation, `zeroExtend` checks padding, and `counterBudget` bounds all counter passes by 6N steps. |

### Remaining machine theorem

For each rational μ in (0,1), c > 2/μ, rounding and tape convention, the remaining goal quantifies **one finite machine before the input length**. It must recognize the exact language at every length and eventually have a branch of at most C·NSn steps for each `Orbit.samples` word. An implementation must handle initialization from each actual initial configuration, binary parameter calculations, slot delimiters, the successive transducers, dispatch between counter and arithmetic, comparison and end checks, and the general circuit branch. It must prove that every accepting run is sound and count the complete fast run. The integer guard and the certificate disjunction alone do not supply the machine. No assertion of this endpoint is included in the Lean audit.

## End-to-end stream lower bound

The [Direct](../MCSP/Direct/) namespace contains an independent derivation of the time conclusions. It bypasses the certificate assumptions in the earlier finite theorem. The checks refer to the stated model and the quantifiers below.

| Step | Source | What is proved |
|---|---|---|
| Operational model | [Machine](../MCSP/Direct/Machine.lean) | A run starts at the origin with blank tape. Each step reads one work cell and the current input bit or EOF, writes one cell and moves the work head by at most one. The input can stay or advance. The proof reconstructs a legal hybrid path using cell and state invariants. |
| Density and time | [Counting](../MCSP/Direct/Counting.lean), [Partition](../MCSP/Direct/Partition.lean), [Encoding](../MCSP/Direct/Encoding.lean), [Finite](../MCSP/Direct/Finite.lean) | Drain and pad arbitrary fast accepting paths. Choose a shift per path, partition its steps, encode and decode switches and snapshots, and combine independent donors. Bound the union of bad fibers over lengths and parts. |
| Bit stream to blocks | [Touch](../MCSP/Direct/Touch.lean), [Rate](../MCSP/Direct/Rate.lean) | The blocks meeting a part of size J have total length at most J plus the block length times one more than the number of switches. Only records cheaper than J require projection uniformity. The resulting tail is for bit machines with a general finite alphabet. |
| MCSP | [Circuit](../MCSP/Direct/Circuit.lean), [Main](../MCSP/Direct/Main.lean), [Checks](../MCSP/Direct/Checks.lean) | `yes_iff` identifies the counted set with wire constructions in at most S steps. Each step adds at most one AND, OR or NOT gate. Variables, fan-out and constants are free. |
| Concrete source | [Source](../MCSP/Direct/Source.lean), [Address](../MCSP/Direct/Address.lean) | Construct the power basis of the binary field of degree n. Use integer address order, least significant variable first. For every projection meeting at most k blocks, Lagrange interpolation and an injective translation bound each fiber by the uniform share. |
| Boolean synthesis | [Arithmetic](../MCSP/Direct/Arithmetic.lean), [Matrix](../MCSP/Direct/Matrix.lean), [Mux](../MCSP/Direct/Mux.lean) | Construct field operations, grouped parity tables, power lists, matrix outputs, Horner aggregation and the selector for every seed. All costs refer to the same circuit set. |
| Exponent cover | [Orbit](../MCSP/Direct/Orbit.lean) | Cubing lifts the orbit of 4 to each power of 3. For every exponent below vd³, provide column, row and iterate indices with exact equality over the natural numbers. |
| Full circuit | [OrbitMatrix](../MCSP/Direct/OrbitMatrix.lean), [OrbitCircuit](../MCSP/Direct/OrbitCircuit.lean) | Absorb all Frobenius iterates into a binary matrix with 4d²n inputs and 4vn outputs. Build its parities and a field inner product. Include the bit multiplexer in the 4096n³v budget for every seed. |
| Full time bound | [OrbitRate](../MCSP/Direct/OrbitRate.lean), [Full](../MCSP/Direct/Full.lean) | Prove the finite inequality and eventual parameter window. Theorems fullTail and fullRoundedTail cover sound machines. Theorems fullMCSP and fullRoundedMCSP extract actual accepted words for exact machines. |
| Probabilities and source | [Probability](../MCSP/Direct/Probability.lean) | FullTail.probability converts the counts into normalized probabilities for real exponents. fullSource bounds the number of independent blocks above and below, with circuit support. |
| Baseline | [Bound](../MCSP/Direct/Bound.lean), [Limits](../MCSP/Direct/Limits.lean), [Theorem](../MCSP/Direct/Theorem.lean) | `finiteMCSP`, `distributional`, `mcsp` and rounded variants prove the original target including the asymptotic window and literal gate threshold. |
| Rank-dependent improvement | [Rank](../MCSP/Direct/Rank.lean), [Bridge](../MCSP/Direct/Bridge.lean), [Strong](../MCSP/Direct/Strong.lean) | Construct circuits from arbitrary multiplication decompositions. For speed p and decomposition length D with Dp ≤ 68n², the time loss can be any positive integer f satisfying n ≤ fp. |
| Elementary recursion | [Interpolate](../MCSP/Direct/Interpolate.lean), [Recursion](../MCSP/Direct/Recursion.lean), [Checks](../MCSP/Direct/Checks.lean) | Build decompositions recursively from schoolbook multiplication. Derive `recursiveTail`, `recursiveMCSP`, `iteratedMCSP` and `iteratedTail` with no external rank premise. |

The time statement is eventual in n for each fixed machine and μ. Exactness is required at the length being tested. A distributional upper bound on fast acceptance uses soundness alone. The worst-case corollary uses completeness as well, producing an actual accepted YES table with no short accepting path. There is no extra witness tape or external threshold input. An integer exponent A above a requested real exponent suffices for the paper's tail estimate.

## Verification of Ω(NS)

For the main result, import only `MCSP.Direct.Probability` and inspect the following types after building.

~~~lean
import MCSP.Direct.Probability
#print Direct.FullTail
#check Direct.fullSource
#check Direct.fullTail
#check Direct.fullRoundedTail
#check Direct.FullTail.probability
#check Direct.fullMCSP
#check Direct.fullRoundedMCSP
#print axioms Direct.fullMCSP
#print axioms Direct.fullRoundedMCSP
~~~

The distribution, growth estimates, exact circuit support, bit-stream transfer and extraction of an accepted word are proved internally. The audit checks the import closure from this module and prints the statement types because explicit mathematical arguments would be invisible to a primitive axiom count.

## Optional multiplication-rank comparison

The older checked implication `strongMCSP` takes exactly one extra mathematical premise, [LinearRank](../MCSP/Direct/Strong.lean). For all sufficiently large n there must exist at most 68n pairs of binary linear forms and field coefficients whose rank-one terms sum to multiplication on the binary field of degree n. This premise is a proposition passed as an argument. It is visible in the printed theorem type even when Lean reports only standard axioms. The paper gives a derivation from a published theorem in §4.2. The general rank estimate itself is outside the scope of the new proof. No declaration in the main proof depends on it.

An elementary bound is proved internally. Put H(n) = 2(1 + floor(log₂ n)), b₀(n) = n and bⱼ₊₁(n) = min(n, 8 bⱼ(H(n))). Then rank is at most n bⱼ(n) at every depth j. The chosen time penalty is 2 bₙ(n). For each fixed j it is bounded eventually by 2·8ʲ times the j-fold iterate of H. The penalty diverges by `penalty_unbounded`. This theorem describes the explicit penalty alone. It gives no lower bound on the optimal rank.

## Reuse and separate proof routes

[The earlier adaptive splicing project](https://github.com/khanukov/mcsp-adaptive-splicing/tree/201acedf3e08d93886e1c2b9c8bdd6131a213bef) supplied the starting point for the machine, counting, partition, encoding, finite tail, wire store, arithmetic, field basis and growth proofs. The code here adapts these files in the Direct namespace. The changes include arbitrary work alphabets, restricted projection sets, the partially covered block argument, binary addressing, actual multi-output circuit synthesis, rank-sensitive transfer, elementary recursion and inverse powers of N of arbitrary fixed order.

The [p-np2 snapshot](https://github.com/khanukov/p-np2/tree/88f8c84eb0026a2f991640a7cc45c337ee2251c0) contains related MCSP work on other models. No dependency on its conditional P versus NP statements enters this build.

The cached-reader proof of the exact finite inequality in §2, the movement variant, the polynomial example and the full optimal-independence assertion have not been checked end to end. Section 6 gives the complete alternative proof of Theorem 1. The older modules below remain available to compare the two methods.

## Earlier certificate-based route

| Paper component | Checked statement or definition | Boundary of the check |
|---|---|---|
| §1 and §3 | [Machine.lean](../MCSP/Machine.lean) defines local rules with stationary steps, EOF, one head, one write and a clock. `lift_path` and `accepts_of_executes` turn a plan of physical runs into single-cell acceptance. | The plan is supplied. Cache compilation, early acceptance, tape folding and the movement variant remain paper arguments. |
| §2.1 | [Geometry.lean](../MCSP/Geometry.lean) proves `good_shift`, `epoch_bound`, `charge` and `budget_small`. [Code.lean](../MCSP/Code.lean) proves header separation and disjoint padding. | Extracting the lists of runs for every machine trace, deriving all counters and serializing the eight fields and snapshots into bits remain open in Lean. |
| Lemma 3 | [Replay.lean](../MCSP/Replay.lean) proves `replay_runs` and `splice`. A live strip carries a private value for one record or a shared snapshot. [Transfer.lean](../MCSP/Transfer.lean) proves `assemble` for disjoint projections. | Private paths are required from the donors. A separate plan may be supplied for every fast seed. |
| Theorem 2 | [Density.lean](../MCSP/Density.lean) proves the rectangle injection, the code bound, projection counting, global good-seed selection and `density`. | The proof uses finite uniform seeds. The weighted generalization is on paper. |
| Lemma 5 | [Source.lean](../MCSP/Source.lean) proves surjectivity via Lagrange interpolation and exact fiber cardinalities. [Selector.lean](../MCSP/Selector.lean) proves that the twist factors give an onto map and exact block frequencies. | A finite extension, independent elements, nonzero functional and distinct nodes are parameters. Constructing and matching the concrete address basis is pending. |
| Lemma 6 | `twisted_tensor` proves the contraction identity over an extension field from a supplied decomposition. [Circuits.lean](../MCSP/Circuits.lean) defines a padded gate array, proves its counting bound and the XOR identity. | There is no formal Boolean DAG implementing the complete source for every length. The rank theorem is cited in the paper. No rank axiom is declared in Lean. |
| Theorem 7 | [Rao.lean](../MCSP/Rao.lean) proves the dimension bound for any family of small subsets and its binomial consequence on distinct sign rows given balanced parity and normalized weights. | Deriving parity balance from the distribution and asymptotic estimates are on paper. |
| Theorem 1 | [FiniteMCSP.lean](../MCSP/FiniteMCSP.lean) proves the **finite conditional consequence** for MCSP. | The assumptions listed below are specific to this route. The separate Direct route above proves the asymptotic results. |

## How to read the older conditional theorem

`finite_mcsp_tail` quantifies over an actual machine, an exact-recognition equivalence, a bijection packing block words as truth tables, and a polynomial source. It counts seeds on which there exists a physical acceptance by the horizon. It proves that this count times $2^t$ is at most the seed count and extracts an accepted YES input with no acceptance by that horizon.

In addition to finite parameters and field data, the theorem requires the following inputs.

* `synthesis` places every generated truth table in the concrete bounded-size circuit set. Nothing in this hypothesis asserts computational hardness.
* `compile` supplies for every fast seed a linked plan with physical paths, donor feasibility, projections and the two record-count bounds. Inspect `TraceData` for all fields. This route takes the witnesses as inputs. The Direct proof constructs its own records from arbitrary traces.
* `sep`, `bound`, `size` and `desc` relate the common code, projection sizes and bit lengths to the geometric parameters. The concrete serializer must establish these facts.
* `sparse` and `small` are numerical inequalities. Neither mentions short-accept probability. The former bounds the description count. The latter requires the cost deficit to be below half the truth-table length.
* The machine is a block reader. The specific binary packing and its bit-machine simulation must be formalized to obtain the ordinary model. The arbitrary packing in the theorem does not establish circuit feasibility for all permutations.

## Regression tests

[replay.py](../tests/replay.py) enumerates accepting paths of a small block reader, then uses one first and one pseudorandom witness per accepted word across nine width and epoch choices each. It checks the actual transition relation after recombination. Deliberately dropping either interface snapshot or the control cache produces a false splice on an equality language. It tests actual trajectories rather than estimating large asymptotics.

[source.py](../tests/source.py) counts exact fibers on small binary fields. It also emits AND, OR and NOT gates operating on bit-packed truth tables and compares each output with scalar Horner evaluation. It uses a schoolbook rank decomposition. These experiments do not verify the algebraic-geometry result, the large-size bound, or all machines. Counts can depend on Python's deterministic random sampling implementation.

[interpolation.py](../tests/interpolation.py) exhausts 70,992 pairs over six small binary fields. It evaluates chunk products, recovers their coefficients and compares both the unreduced binary polynomial and the reduced outer-field product with direct arithmetic. See [tests.txt](tests.txt).

[orbit.py](../tests/orbit.py) checks 1,474,560 integer exponent identities. It exhausts widths 1 through 4 at the minimum row count and samples larger widths through 64. It also builds three circuits from binary matrices and field operations, then checks every output coordinate for all 304 field arguments across the three cases against scalar Horner evaluation. These small examples exercise the algebra independently of the asymptotic window. The Lean proof covers the parameter window and gate budget for every seed.

[verifier.py](../tests/verifier.py) tests shifts, one-head arithmetic, input order and relocation against independent polynomial long division. It exercises all feedback vectors through width four and samples through width seven. Each bit flip is tested against the same certificate. Python supplies loop indices and dimensions. This check covers neither the existence of a uniform finite controller nor the large-parameter window.
