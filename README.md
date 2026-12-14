# Block independence and time lower bounds for small-threshold MCSP

**Research draft 0.2.0 · 14 December 2026 · Lean 4.19.0**

[Paper](paper/mcsp-density.pdf) · [LaTeX](paper/mcsp-density.tex) · [Proof map](docs/VERIFICATION.md) · [Prior work](docs/RELATED_WORK.md) · [Archiving](docs/ARCHIVING.md) · [CI](https://github.com/khanukov/mcsp-density/actions)

Let $N=2^n$ and $S=2^{\lfloor\mu n\rfloor}$ with fixed $0<\mu<1$. A machine has a separate one-way read-only input and one initially blank work tape with a single head and a fixed finite alphabet. It recognizes exactly the truth tables of Boolean circuits of size at most $S$. Time on a YES word means the length of the shortest accepting branch.

## What the code proves

| Bound | Lean status | Declarations |
|---|---|---|
| $\Omega(NS/\log N)$ | End to end | [mcsp, distributional](MCSP/Direct/Theorem.lean) |
| $\Omega(NS/\log\log N)$ and every fixed further iterate | End to end | [recursiveMCSP, iteratedMCSP](MCSP/Direct/Recursion.lean), [iteratedTail](MCSP/Direct/Checks.lean) |
| $\Omega(NS)$ | One explicit external hypothesis on multiplication in finite fields | [LinearRank, strongMCSP, strongTail](MCSP/Direct/Strong.lean) |

For the second row define $H(n)=2(1+\lfloor\log_2 n\rfloor)$. For every **fixed** integer $j\ge0$ the denominator is $H^{\circ j}(n)$, with the zero-fold iterate equal to $n$. The constant can depend on $j$. One specific distribution of YES words works for all fixed machines, all tail exponents and all these iterates. For each integer $A>0$ a suitable constant $C>0$ gives, eventually,

$$
\Pr[T_M^+(X)\le NS/(C H^{\circ j}(n))]\le N^{-A}.
$$

Probability is the fraction of uniform polynomial seeds, counting repeated outputs. The exact integer inequalities appear in [the audit](docs/lean-audit.txt). The code also proves the recursive tail for $S=\lfloor 2^{\mu n}\rfloor$. No claim covers two-sided error, unrestricted work tapes or a separation of P and NP.

The strongest paper bound uses a published theorem. In Lean the remaining input is that multiplication in $\mathbb F_{2^n}$ eventually admits a binary bilinear decomposition of length at most $68n$. The recursive proof gives an explicit loss that tends to infinity. The formal statement [penalty_unbounded](MCSP/Direct/Checks.lean) makes the distinction precise.

## Proof outline

1. Compile actual accepting paths into strip records and splice them at individual machine transitions. Counting bad fibers on a uniform seed space converts local recombination into a bound on the fraction of fast seeds.
2. Charge each partially covered input block to a switch or EOF. This uses the original bit input and allows a source uniform on sets meeting few aligned blocks.
3. Use polynomial interpolation on the high address bits and a multiplexer on the low bits. Tabulate binary parities of grouped input coordinates and count the resulting AND, OR and NOT gates, including all field operations.
4. Recursively multiply in smaller fields by interpolating chunk products. The same circuit and machine proofs accept any improved decomposition.

## Reproduce

Use Git, Bash 4+, Python 3.10+, and Elan with the pinned Lean toolchain. The first run needs network access to the toolchain and Mathlib cache.

```sh
bash scripts/cache.sh
bash scripts/audit.sh
bash scripts/test.sh
```

The Lean audit builds all modules, checks 57 named declarations for unexpected axioms and prints the main theorem types. Only the standard propext, Classical.choice and Quot.sound are allowed. Tests use the Python standard library. See [the regression log](docs/tests.txt). Rebuild the PDF with `cd paper && tectonic mcsp-density.tex`.

## Provenance

The project was initiated by Dmitry Khanukov. Version 0.2.0 develops the D2699–D2702 and D2762–D2764 notes and adapts [earlier Lean code](https://github.com/khanukov/mcsp-adaptive-splicing/tree/201acedf3e08d93886e1c2b9c8bdd6131a213bef) from this research project. [The proof map](docs/VERIFICATION.md) distinguishes the two implementations and the remaining hypothesis. AI assistance was used in proof development, formalization, testing and writing. The manuscript has not undergone independent peer review.
