# Prior work and open priority questions

**Review date: 14 December 2026.** The strongest statement to evaluate is the one-way stream lower bound for a two-threshold promise with a Hamming neighborhood, time-local soundness and a distribution fixed independently of the machine. The search did not locate an earlier theorem matching these quantifiers. This is insufficient to establish priority. The exponent alone is a particularly poor basis for a priority claim.

## Primary literature

| Source | What is already there | Consequence for this draft |
|---|---|---|
| [Maass, 1985, ``2–3](https://igi-web.tugraz.at/PDF/25.pdf) | Crossing data, input positions and splicing for one-way-input machines, including nondeterminism | Tape geometry and cut-and-paste are classical. Check the quantitative product over local epochs across repeated visits. |
| [Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam, ITCS 2020](https://doi.org/10.4230/LIPIcs.ITCS.2020.70), [full version, Definition 6](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/CHOPRS20.pdf) | The two-size, two-approximation Gap-MCSP problem | Here the inner size and error are $S,r/N$ and the outer pair is $\lfloor N/(64n)\rfloor,1/4$ for large $n$. The problem definition predates this work. |
| [Cheraghchi, Hirahara, Myrisiotis and Yoshida, STACS 2021](https://doi.org/10.4230/LIPIcs.STACS.2021.23), [journal version](https://doi.org/10.1007/s00224-022-10113-9), [ECCC revision 1, Theorem 15](https://eccc.weizmann.ac.il/report/2020/103/revision/1/download/) | Separate one-way input, two-sided randomized time $N^{2(\mu'-o(1))}$ excluded in the specified short-query model for $1/2<\mu'<\mu<1$ | $2\mu'<1+\mu$. Two-sided error and existential acceptance with soundness have different quantifiers. This theorem alone does not verify the reported earlier nondeterministic $1+\mu$ bound. |
| [Viola, Theory of Computing 2022](https://doi.org/10.4086/toc.2022.v018a010) | Pseudorandomness and time lower bounds for randomized Turing machines | Our density hypothesis is exponentially strong. The proof does not handle two-sided error. |
| [Cheraghchi, Kabanets, Lu and Myrisiotis, author version, `4.1, Lemma 18](https://www.cs.sfu.ca/~kabanets/papers/MCSP_lower_bounds.pdf) | Independent symbols by finite-field evaluation | The relevant comparison is the Boolean cost of computing an addressed bit after the seed is fixed. |
| [Elia, Rosenthal and Schipani, 2011](https://arxiv.org/abs/1102.4772) | Frobenius methods for polynomial evaluation | Compare the specific integer exponent cover with a shared table of parities. No priority claim for Frobenius or interpolation. |
| [McKay, Murray and Williams, STOC 2019](https://doi.org/10.1145/3313276.3316396) | Hardness magnification motivates weak lower bounds at small thresholds | An exponent of $1+\mu$ gives no fixed improvement as $\mu$ tends to zero. An $\Omega$ bound at exponent 1.01 is compatible with an $O$ bound at that same exponent. No P versus NP consequence is claimed. |

## Announcements and adjacent results

The [Quantavane announcement](https://quantavane.com/results/new/one-tape-mcsp-lower-bound/) dates Theorem A to 21 November 2026 and the update to 12 December. It explicitly describes a single tape initially holding the input, with no separate input tape. It reports nondeterministic time $N^{1+\mu}$ for all fixed $0<\mu<1$, states that the high-threshold case was known and describes the circuit inputs to its Lean proof as hypotheses. The statement is an important overlap. The public page examined did not supply a primary reference for the earlier $\mu>1/2$ claim. Its full argument has not been independently checked here. A stronger rate or a different convention in an underlying manuscript could change the comparison.

A loaded-tape algorithm can be simulated by a stream machine with the corresponding fixed finite alphabet by copying the input and returning to the start in linear time. Thus the stream lower bound implies the exponent for the loaded model. A loaded lower bound alone cannot justify reversing that implication. The loaded result here has an additional logarithmic factor compared with the displayed announcement. How much of this follows from other proofs remains an open priority question.

Other public leads reviewed include [threshold transfer on rStation](https://rstation.ai/problems/p_vs_np/papers/2/v3), concerning exact deterministic materialization and branching programs, and [a manuscript on minimum KT complexity](https://www.academia.edu/180415175/A_One_Tape_Lower_Bound_for_the_Minimum_KT_Complexity_Problem_Superlinear_Time_Below_the_Square_Root_Threshold). These are adjacent problems. Neither lead is used as a proof dependency.

## Overlap with this project's previous work

- [Adaptive splicing](https://github.com/khanukov/mcsp-adaptive-splicing/tree/201acedf3e08d93886e1c2b9c8bdd6131a213bef) gives an earlier $\Omega(NS/n^3)$ result for binary work tapes with general address bijections. This paper assumes binary order.
- [Draft 0.4.0](https://github.com/khanukov/mcsp-density/tree/e1fd453ee3f131be3451292249caa55a63457815) already gives the block construction and the two exact lower bounds. This manuscript revises that line of work. It isolates the fully verified arguments.
- The extension uses a finite deadline in the stream soundness condition and retunes the coding cost for arbitrary fixed exponential density deficit. An elementary Hamming volume bound gives the outer promise. The fixed-mask conclusion uses invariance of the block law, and the common witness is a union bound. These are natural consequences of the method. A submission should highlight the combined theorem and the source construction, with the earlier draft explicitly acknowledged.

## Search scope and remaining risk

The search covered ECCC, conference and journal records, indexed preprints, arXiv full text, public proof documentation, GitHub and recent web announcements. Terms included “one-tape MCSP”, “one work tape”, “nondeterministic”, “Gap-MCSP”, “approximate minimum circuit size”, “one-way input”, “crossing sequences”, “threshold”, “Hamming”, “Frobenius polynomial evaluation” and combinations with “Lean”. Searches included the period before 21 November 2026. Unindexed material and alternative terminology remain material risks.

The most valuable unresolved check is a primary theorem or proof for the reported pre-November high-threshold case. Record the initial input layout, state bound, quantifier over $\mu$, exact exponent including logarithms, circuit convention, error model, and distributional claims before comparing rates. A second reader should check whether existing proofs already imply the promise result immediately. No outside researcher was contacted for this review.
