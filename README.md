# Time lower bounds for Gap-MCSP with Hamming errors

**Review draft 0.5.0-rc1 · 14 December 2026**

[Manuscript (PDF)](paper/verified-gap.pdf) · [LaTeX](paper/verified-gap.tex) · [Lean entry point](MCSP/Direct/Publication.lean) · [Audit transcript](docs/audit.log) · [Prior work](docs/PRIORITY.md)

How much freedom can one give a machine on the NO side of MCSP before a time lower bound fails? Consider truth tables of length $N=2^n$ and either $S=2^{\lfloor\mu n\rfloor}$ or $S=\lfloor2^{\mu n}\rfloor$, for every fixed $0<\mu<1$. A circuit uses AND, OR and NOT with free wires, inputs and constants. Let $B_t(r)$ be the radius-$r$ Hamming neighborhood of all tables of circuit size at most $t$.

A nondeterministic stream machine must accept every table in $B_S(r)$ and reject every table outside $B_U(R)$, with

$$U=\lfloor N/(64n)\rfloor,\qquad R=\lfloor N/4\rfloor,\qquad 0\le r\le R.$$

It can do anything in between. The lower bound already holds for $r=0$. Positive $r$ also allows hard examples with prescribed flips.

| Input model | Required behavior | Verified conclusion |
|---|---|---|
| Separate one-way read-only input, one initially blank work tape, at most $N$ states and fixed alphabet bound | The promise above | Some YES word needs $\Omega(NS)$ steps on **every** accepting branch. The machine can vary with $n$. |
| Input initially on the sole writable tape, fixed finite control | Exact MCSP at $S$ | Some YES word needs $\Omega(NS\log N)$ steps on every accepting branch. |
| A fixed pair, one of each kind | Both exact at $S$ | A single polynomial-source table witnesses both lower bounds at each sufficiently large length. |

For any $A>0$ there is a $C$ for which the first fast fraction at cutoff $\lfloor NS/C\rfloor$ is at most $N^{-A}$. It suffices to constrain accepting branches through that cutoff plus $N$ steps. The probability is over uniform polynomial seeds. The same bound holds for each fixed XOR mask, which can depend on length and machine. A promised YES input is guaranteed if its weight is at most $r$. The mask must be fixed before sampling. In the loaded model the unshifted fast fraction is at most $2^{-\Omega(nS)}$ under soundness at all times.

## Reproduce

Use Lean 4.19.0 via elan, Git, Bash 4+ and Python 3. The manifest pins Mathlib. Run in a fresh checkout of this branch.

```sh
git clone --branch verified-gap-review https://github.com/khanukov/mcsp-density.git
cd mcsp-density
sha256sum -c SHA256SUMS
bash scripts/cache.sh
bash scripts/audit.sh
bash scripts/test.sh
```

The cache step retrieves the Mathlib imports. The audit builds the project, rejects proof placeholders and project axioms, checks named dependency reports and import closure, and replays the safe project declarations with Lean's kernel. The Python checks are separate finite regressions. To rebuild the paper, run `cd paper && tectonic verified-gap.tex`. Check the archived PDF against the manifest before rebuilding, since generated PDF metadata can differ.

Read [the verification guide](docs/VERIFICATION.md) for the statement map, trust boundary and independent checks. The combined theorem is `Direct.Gap.publication`. Read `Gap.Density`, `Gap.Result`, `Gap.Hard` and `Loaded.Tail` together with it.

## Research status

This branch isolates the fully proved lower bounds. The [0.4.0 draft](https://github.com/khanukov/mcsp-density/tree/e1fd453ee3f131be3451292249caa55a63457815) additionally described a source-specific upper bound. The full fixed-controller proof for that claim remains open in Lean. It is outside this manuscript. These results give no general separation of P and NP, two-sided error guarantee or matching algorithm for worst-case MCSP.

This is a working manuscript with substantial AI assistance. Independent review, confirmation of priority, author approval and a licensing decision are pending. No priority, peer review or DOI is claimed. See [archiving notes](docs/ARCHIVING.md).
