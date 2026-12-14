# Block independence and time lower bounds for small-threshold MCSP

**Research draft 0.1.0 · 14 December 2026 · partial Lean 4 verification**

[Read the paper](paper/mcsp-density.pdf) · [LaTeX](paper/mcsp-density.tex) · [Verification scope](docs/VERIFICATION.md) · [Related work](docs/RELATED_WORK.md) · [Archiving](docs/ARCHIVING.md)

For a fixed $0 < \mu < 1$, write $N=2^n$ and $S=2^{\lfloor\mu n\rfloor}$. The paper gives a proof of an $\Omega(NS)$ lower bound on the shortest accepting branch of exact MCSP. The machine has a separate one-way input and one blank work tape with a single head. On a specific distribution supported on YES instances, the probability of a branch of length at most $cNS$ is at most $N^{-A}$ for every fixed $A>0$ and a suitable constant $c>0$ depending on the machine, $A$ and $\mu$. The exponent tends to one as $\mu$ decreases. The result does not separate P and NP.

## How the argument works

1. Choose a spatial shift for each trace. Start a new local epoch after every $k$ blocks read in a strip. An epoch may include many visits. Two adjacent epochs share a strip snapshot.
2. Combining compatible visits gives an accepted rectangle. Encoding each record once bounds the probability of seeing any rare record. On a single good trace the rectangle gives a lower bound on acceptance density.
3. A cached block of $m=\Theta(\log N)$ bits increases usable information per epoch from $k$ to $mk$, while a boundary still costs $O(\log N)$ bits.
4. Use uniform polynomial coefficients and fold the low-address selector into the second power list before binary matrix synthesis. A published linear multiplication-rank bound gives $k=\Theta_\mu(S)$. The elementary single-matrix version already gives $\Omega(NS/\log N)$ in the block model.

The work develops the D2699–D2702 and D2762–D2764 project notes. The block result is an extension of their one-bit arguments. Prior work and limitations appear in the paper. This draft has not been peer reviewed.

## Verify locally

Use Elan, Git, Python 3.10 or newer and a POSIX environment with Bash. The toolchain and Mathlib revision are pinned. The first build requires access to Lean, GitHub and the Mathlib cache.

```sh
lake exe cache get Mathlib.LinearAlgebra.Lagrange Mathlib.Data.Fintype.Powerset Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Tactic.Positivity Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
bash scripts/audit.sh
bash scripts/test.sh
```

The audit builds the package and checks the axiom reports for 27 named declarations. The Python tests use only the standard library. The [build transcript](docs/lean-audit.txt) and [test transcript](docs/tests.txt) describe a local run. The CI workflow is provided separately. To rebuild the paper, run `cd paper && tectonic mcsp-density.tex` or use a standard LaTeX installation with `latexmk -pdf mcsp-density.tex`.

## What Lean establishes

The most specialized theorem is [finite_mcsp_tail](MCSP/FiniteMCSP.lean). It derives a bound on the number of fast polynomial seeds and the existence of a hard YES table from explicit hypotheses. The compiler producing all local records for an arbitrary machine, uniform construction of the applicable code, and the full gate-count construction still require formal proofs. The external rank theorem and the asymptotic extraction are also outside the Lean proof. A green build does not verify the headline theorem end to end.

Dmitry Khanukov initiated the research project. AI assistance was used for the mathematical reconstruction, new arguments, formalization, tests and writing. See [archiving notes](docs/ARCHIVING.md) for attribution, rights and version status.
