# Verification scope

The paper numbers refer to the 14 December 2026 manuscript. The repository uses Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. All modules are imported by the default target. The 27 declarations in [Audit.lean](../Audit.lean) were inspected using Lean's axiom reporting. Only propext, Classical.choice and Quot.sound were allowed. The checker also rejects unfinished proof commands in the project modules. The results concern the exact statements, including their hypotheses.

| Paper component | Checked statement or definition | Boundary of the check |
|---|---|---|
| §1 and §3 | [Machine.lean](../MCSP/Machine.lean) defines local rules with stationary steps, EOF, one head, one write and a clock. `lift_path` and `accepts_of_executes` turn a plan of physical runs into single-cell acceptance. | The plan is supplied. Cache compilation, early acceptance, tape folding and the movement variant remain paper arguments. |
| §2.1 | [Geometry.lean](../MCSP/Geometry.lean) proves `good_shift`, `epoch_bound`, `charge` and `budget_small`. [Code.lean](../MCSP/Code.lean) proves header separation and disjoint padding. | Extracting the lists of runs for every machine trace, deriving all counters and serializing the eight fields and snapshots into bits remain open in Lean. |
| Lemma 3 | [Replay.lean](../MCSP/Replay.lean) proves `replay_runs` and `splice`. A live strip carries a private value for one record or a shared snapshot. [Transfer.lean](../MCSP/Transfer.lean) proves `assemble` for disjoint projections. | Private paths are required from the donors. A separate plan may be supplied for every fast seed. |
| Theorem 2 | [Density.lean](../MCSP/Density.lean) proves the rectangle injection, the code bound, projection counting, global good-seed selection and `density`. | The proof uses finite uniform seeds. The weighted generalization is on paper. |
| Lemma 5 | [Source.lean](../MCSP/Source.lean) proves surjectivity via Lagrange interpolation and exact fiber cardinalities. [Selector.lean](../MCSP/Selector.lean) proves that the twist factors give an onto map and exact block frequencies. | A finite extension, independent elements, nonzero functional and distinct nodes are parameters. Constructing and matching the concrete address basis is pending. |
| Lemma 6 | `twisted_tensor` proves the contraction identity over an extension field from a supplied decomposition. [Circuits.lean](../MCSP/Circuits.lean) defines a padded gate array, proves its counting bound and the XOR identity. | There is no formal Boolean DAG implementing the complete source for every length. The rank theorem is cited in the paper. No rank axiom is declared in Lean. |
| Theorem 7 | [Rao.lean](../MCSP/Rao.lean) proves the dimension bound for any family of small subsets and its binomial consequence on distinct sign rows given balanced parity and normalized weights. | Deriving parity balance from the distribution and asymptotic estimates are on paper. |
| Theorem 1 | [FiniteMCSP.lean](../MCSP/FiniteMCSP.lean) proves the **finite conditional consequence** for MCSP. | The assumptions listed below are essential. No unconditional asymptotic MCSP theorem is declared. |

## Read the final theorem before citing it

`finite_mcsp_tail` quantifies over an actual machine, an exact-recognition equivalence, a bijection packing block words as truth tables, and a polynomial source. It counts seeds on which there exists a physical acceptance by the horizon. It proves that this count times $2^t$ is at most the seed count and extracts an accepted YES input with no acceptance by that horizon.

In addition to finite parameters and field data, the theorem requires the following inputs.

* `synthesis` places every generated truth table in the concrete bounded-size circuit set. Nothing in this hypothesis asserts computational hardness.
* `compile` supplies for every fast seed a linked plan with physical paths, donor feasibility, projections and the two record-count bounds. Inspect `TraceData` for all fields. Constructing these witnesses from arbitrary traces is the principal remaining machine-side obligation.
* `sep`, `bound`, `size` and `desc` relate the common code, projection sizes and bit lengths to the geometric parameters. The concrete serializer must establish these facts.
* `sparse` and `small` are numerical inequalities. Neither mentions short-accept probability. The former bounds the description count. The latter requires the cost deficit to be below half the truth-table length.
* The machine is a block reader. The specific binary packing and its bit-machine simulation must be formalized to obtain the ordinary model. The arbitrary packing in the theorem does not establish circuit feasibility for all permutations.

## Regression tests

[replay.py](../tests/replay.py) enumerates accepting paths of a small block reader, then uses one first and one pseudorandom witness per accepted word across nine width and epoch choices each. It checks the actual transition relation after recombination. Deliberately dropping either interface snapshot or the control cache produces a false splice on an equality language. It tests actual trajectories rather than estimating large asymptotics.

[source.py](../tests/source.py) counts exact fibers on small binary fields. It also emits AND, OR and NOT gates operating on bit-packed truth tables and compares each output with scalar Horner evaluation. It uses a schoolbook rank decomposition. These experiments do not verify the algebraic-geometry result, the large-size bound, or all machines. Counts can depend on Python's deterministic random sampling implementation.
