# Block independence and time lower bounds for small-threshold MCSP

**Research draft 0.4.0 · 14 December 2026 · Lean 4.19.0**

[Paper](paper/mcsp-density.pdf) · [LaTeX](paper/mcsp-density.tex) · [Proof map](docs/VERIFICATION.md) · [Prior work](docs/RELATED_WORK.md) · [Archiving](docs/ARCHIVING.md) · [CI](https://github.com/khanukov/mcsp-density/actions)

**Both time lower bounds are proved in Lean 4.** The source-specific upper bound has a mathematical proof in §9 and partial Lean coverage. The full proof of the fixed-machine upper bound is still open in this repository.

Let $N=2^n$, fix $0<\mu<1$ and take either $S=2^{\lfloor\mu n\rfloor}$ or $S=\lfloor 2^{\mu n}\rfloor$. YES inputs are truth tables, in binary address order, of AND, OR and NOT circuits with at most $S$ gates. Time is the length of the shortest accepting branch, with infinity for rejection. All machines have fixed finite control and one work head.

| Where the input is | Lower bound on the polynomial source | Exceptional probability | Upper bound on that source for rational $\mu$ |
|---|---|---|---|
| Separate one-way stream, work tape initially blank | $\Omega(NS)$ | $N^{-A}$ for arbitrary fixed $A>0$ | $O(NS\log N)$ |
| Initially on the sole writable tape | $\Omega(NS\log N)$ | $2^{-\Omega(nS)}$ | $O(NS\log N)$ |

The lower bounds apply to every fixed sound nondeterministic machine, with constants depending on the machine. An exact recognizer therefore has a hard YES instance for all large lengths. The upper bounds concern one exact recognizer per convention on the explicit polynomial family only. No upper bound on the hardest YES instance follows.

## New in 0.4.0

- [Theorem 10, §8](paper/mcsp-density.pdf#page=12) records crossing lists at many cuts. The [splice](MCSP/Direct/Loaded.lean) preserves the lists needed for the next cut. [Loaded.mcsp and Loaded.roundedMCSP](MCSP/Direct/LoadedFull.lean) and [Loaded.probability](MCSP/Direct/Comparison.lean) give the two roundings and the real exponential tail. No multiplication-rank hypothesis enters either lower bound.
- [Theorem 11, §9](paper/mcsp-density.pdf#page=12) gives a matching upper bound for the loaded **source distribution**. [Checker.sound and Checker.complete](MCSP/Direct/Feedback.lean) allow every binary feedback vector, including reducible moduli, and recover the chosen field sampler. [Checker.both](MCSP/Direct/Verifier.lean) bounds the block scans and [Checker.exactCertificates](MCSP/Direct/Rational.lean) identifies the accepted certificate language. [Checker.roundTrip](MCSP/Direct/ScanMachine.lean) compiles a single delimited scan to actual transitions. [Checker.counterMachine](MCSP/Direct/Counter.lean) checks the fixed-control binary counter for both input orders. The uniform controller, initialization, full I/O and circuit fallback have yet to be assembled into one machine in Lean. See [the exact verification boundary](docs/VERIFICATION.md#source-specific-upper-bound).

## Separate input stream

There is a distribution $X_n$ on YES words for which every fixed sound machine $M$ and every real $A>0$ admit a constant $C>0$ such that, for all sufficiently large $n$,

$$
\Pr[T_M^+(X_n)\le NS/C]\le N^{-A}.
$$

The distribution is chosen before the machine and exponent. The probability counts uniform seeds with their multiplicity. Soundness at a length means the machine accepts only YES tables. Exact recognition also requires completeness and yields a YES word with **every** accepting run longer than $NS/C$. The theorem concerns this machine model. Two-sided error, rewinding inputs and multiple work heads are outside its scope.

| Result | Lean entry point |
|---|---|
| Worst-case time, both thresholds | [Direct.fullMCSP and Direct.fullRoundedMCSP](MCSP/Direct/Full.lean) |
| Integer counts for fast seeds | [Direct.fullTail and Direct.fullRoundedTail](MCSP/Direct/Full.lean) |
| Normalized probability for real exponents | [Direct.FullTail.probability](MCSP/Direct/Probability.lean) |
| Independence of a constant fraction of S aligned blocks | [Direct.fullSource](MCSP/Direct/Probability.lean) |
| Finite inequality with explicit constants | [Direct.Orbit.finiteTail](MCSP/Direct/OrbitRate.lean) |

## Proof outline

1. Splice actual machine transitions across work-tape strips. Count seeds in each fiber of the local records to bound the fraction admitting a short accepting path.
2. Charge each partially covered input block to a switch or EOF. It suffices to have uniform projections on sets meeting few aligned blocks.
3. Evaluate a random polynomial over the binary field of degree $n$ on the high address bits. Interpolation gives independent blocks. The low bits select one output coordinate.
4. Cover consecutive exponents by $e=u_i4^t+b_j$. Each fourth-power iterate is binary linear. One tabulated matrix computes the weighted row sums from the powers $x^{u_i}$. With $d=\lfloor n/c\rfloor$, $c>2/\mu$ and $v=\lfloor S/(4096n^3)\rfloor$, the circuit handles $vd^3=\Theta_\mu(S)$ coefficients at cost at most $4096n^3v\le S$.

The older [rank-based implication](MCSP/Direct/Strong.lean) still takes an explicit rank hypothesis. The [recursive bounds](MCSP/Direct/Recursion.lean) and the [baseline](MCSP/Direct/Theorem.lean) remain as comparisons. See [the audit](docs/lean-audit.txt) for the actual theorem types and axiom reports.

## Reproduce

Use Git, Bash 4+, Python 3.10+, and Elan with the pinned Lean toolchain. The first run needs network access to the toolchain and Mathlib cache.

```sh
bash scripts/cache.sh
bash scripts/audit.sh
bash scripts/test.sh
```

The Lean audit builds all modules, checks 137 named declarations for unexpected axioms and prints the main theorem types. The final step replays the project declarations through the Lean kernel against the imported Mathlib modules. Only the standard propext, Classical.choice and Quot.sound are allowed. Tests use the Python standard library. See [the regression log](docs/tests.txt). Rebuild the PDF with `cd paper && tectonic mcsp-density.tex`.

## Provenance

The project was initiated by Dmitry Khanukov. The development builds on the D2699–D2702 and D2762–D2764 notes and adapts [earlier Lean code](https://github.com/khanukov/mcsp-adaptive-splicing/tree/201acedf3e08d93886e1c2b9c8bdd6131a213bef) from this research project. [The proof map](docs/VERIFICATION.md) distinguishes the two implementations and the hypotheses of each route. AI assistance was used in proof development, formalization, testing and writing. The manuscript has not undergone independent peer review.
