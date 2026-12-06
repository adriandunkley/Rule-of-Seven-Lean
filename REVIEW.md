# Pre-publication review — 6 December 2026

Author: Adrian Dunkley. Editorial and validation review assisted by ChatGPT. The revised package is a preprint candidate, not a fresh Lean certification or a journal acceptance.

## Changes and sources

- Corrected the abstract and discussion to distinguish spectral stability, a defective heptagon, and nonlinear stability. Physical growing modes require nonzero circulation.
- Added an explicit analytical remainder bound to the vortex linearization; 348 supplementary numerical cases passed. This derivative/remainder argument is not a new Lean theorem.
- Distinguished Hall's potential, the defined second derivative, and Moeckel's cited small-mass theorem. Numerical tests support the application, not the general theorem.
- Re-read Xu (2013), Theorem 4.5, https://arxiv.org/html/1505.05246. The three stored mass-ratio endpoints reproduce Xu's values to within 5e-15. The heavier-half limiting explanation remains a numerical hypothesis.
- Fixed the related Lagrange citation to the revised title; tightened AI disclosure and captions.

## Reproducibility

- Original Lean files, axiom audit, dependency pins, original validation code and recorded outputs, figures and licence: byte-for-byte unchanged (see `ORIGINAL_SHA256.json`, 21 files).
- Source audit: 78 theorem/lemma declarations; 78 matching audit entries; no detected sorry/admit/native_decide or new axioms in proof sources. This is not kernel replay.
- Symbolic rerun: PASS (24 checks).
- Numerical rerun: PASS, entire script exited 0 (13 named PASS results). Re-run output is separate from original results.
- Supplementary analytical checks: PASS. See `validation/review_checks.py` and `validation/review_checks.json`.
- LaTeX PDF compiled twice with no remaining cross-reference warnings. Original source and author details preserved; prose and analytical additions revised.
- Fresh Lean kernel verification: NOT RUN (Lean/elan/lake absent from environment). Original manuscript reports successful builds. A clean pinned-toolchain CI build and axiom audit are required before public release.
- Destination repository subsequently confirmed: https://github.com/adriandunkley/Rule-of-Seven-Lean. This import is a research preprint candidate, not an independently kernel-certified release.

## Editorial quality scores

| Category | Before /20 | After /20 |
|---|---:|---:|
| Academic precision | 15 | 19 |
| Clarity and concision | 17 | 19 |
| Natural academic language | 16 | 19 |
| Structure and flow | 17 | 18 |
| Evidence and claim discipline | 13 | 18 |
| Total | 78 | 93 |

These are reviewer-assigned editorial rubric scores, not estimates of AI authorship or detection probabilities. The main changes concern claim scope, source attribution, precision, and removal of conversational filler. Prior literature cannot establish exhaustive novelty. All AI contributions are disclosed.
