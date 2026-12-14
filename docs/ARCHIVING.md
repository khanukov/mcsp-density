# Archiving the draft

The archive contains a manuscript and supporting software. Version 0.4.0 is a dated research draft. There is no DOI or assertion of peer review. Dmitry Khanukov is the project initiator and the proposed creator for the research artifact. Final manuscript attribution and author approval must be settled before a deposit. The code and text have no explicit reuse license in this review version. The creator should choose the licenses before a public release. No third-party paper, Mathlib source tree, credentials or original private handoff is bundled.

## Proposed preprint record

| Field | Value |
|---|---|
| Resource type | Publication, Preprint |
| Title | Block independence and time lower bounds for small-threshold MCSP |
| Version | 0.4.0 |
| Language | English |
| Creator for confirmation | Khanukov, Dmitry |
| Subjects | Computational complexity, minimum circuit size problem, bounded independence, Turing machines, Lean 4 |
| Primary file | paper/mcsp-density.pdf |
| Supplement | Versioned source ZIP with the paper, Lean, build manifest, tests and audit transcripts |

**Proposed description**

We study exact MCSP on one work tape with a separate one-way input. A finite acceptance-density inequality for nondeterministic traces is combined with a blockwise polynomial source. For every fixed 0 < μ < 1, N = 2^n and S = 2^floor(μn), the paper derives an Ω(NS) shortest-accepting-time lower bound with inverse-polynomial exceptional probability on a distribution of YES inputs. A Frobenius construction covers consecutive exponents by shifted powers of four and compiles each fixed polynomial into a single binary matrix followed by a field inner product. Lean 4 verifies the Ω(NS) bound and probability estimate for both threshold roundings without a multiplication-rank premise. For input initially on the sole tape, Lean also verifies Ω(NS log N) with exponentially small exceptional probability. The paper proves a matching source-specific upper bound for rational μ in this latter model. Only the certificate, scan-level results and individual transition fragments of that upper bound have been formalized. The artifact includes the definitions, proofs, pinned dependencies and finite checks. This is an AI-assisted research draft.

## Release procedure

1. Review the exact paper and the claims in [VERIFICATION.md](VERIFICATION.md). Confirm author names, approval, contribution descriptions, AI disclosure, and separate terms for paper and code. Zenodo [requires license metadata](https://help.zenodo.org/docs/deposit/describe-records/licenses/). Check the default before accepting it.
2. For one preprint DOI, use a [manual deposit](https://help.zenodo.org/docs/deposit/) with the PDF and source ZIP. If the DOI needs to appear in the PDF, [reserve it in the draft](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/) and rebuild before publishing. Recompute the hashes of any changed files.
3. If a separately citable software artifact is desired, use a software record linked to the preprint. The [GitHub integration](https://help.zenodo.org/docs/vcs/) reads [CITATION.cff](https://help.zenodo.org/docs/vcs/describe-software/citation-file/) from a release. Enabling that integration and publishing a release is a separate decision. Avoid depositing the same artifact twice by accident.
4. Before a release, check the committed version, execute the audit and tests, confirm the repository visibility and remove any local build directories from the archive. Keep raw private notes out of the public archive.
