# Archiving the review manuscript

This draft is intended for independent review. The public review branch and its parent are development records. No release or DOI is represented here.

## Proposed record

| Field | Suggested value |
|---|---|
| Title | Time lower bounds for Gap-MCSP with Hamming errors |
| Type | Publication / Preprint, with supporting Lean sources |
| Creator | Dmitry Khanukov, subject to final author approval |
| Version | 0.5.0-rc1 for this review snapshot |
| Language | English |
| Keywords | Gap-MCSP, nondeterministic time, one work tape, circuit complexity, bounded independence, Lean 4 |
| Files | Manuscript PDF and source archive for the same reviewed commit, including manifest, verification scripts and audit records |

Use the paper abstract for the description and link the precise GitHub commit. If archiving code separately, link the two records and distinguish the software version from the preprint. The citation file describes the software component.

## Before a public deposit

1. Obtain an independent reading of the theorem statements, model, proof and literature comparison. The open priority question is described in [PRIORITY.md](PRIORITY.md). Keep the distinction between exact and promise problems.
2. Confirm authorship, contact details, attribution and the disclosure of substantial AI assistance. Choose reuse terms for code and text. No license was selected in this review branch.
3. Freeze a reviewed revision. Match version and citation metadata to that revision. Check the archive with `sha256sum -c SHA256SUMS` from its root. Rebuild Lean, replay the declarations and run the regressions in a clean checkout.
4. Inspect the actual upload, including the manuscript and the full source package. A deposited lower-bound paper should not describe the unfinished upper-bound controller as verified. Check the [Zenodo publication instructions](https://help.zenodo.org/docs/get-started/quickstart/) and [license guidance](https://help.zenodo.org/docs/deposit/describe-records/licenses/) before publishing.

The [ECCC call for papers](https://eccc.weizmann.ac.il/colloquium/call_for_papers/) asks for all proofs, a clear contribution, readability and fair comparison. It specifically flags substantial AI-generated contributions as a potential reason for rejection. A machine-checked proof does not resolve those editorial questions. The author should take responsibility for a personally reviewed version and evaluate venue eligibility before submission.
