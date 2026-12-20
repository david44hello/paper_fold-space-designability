# Nature's Favorite Protein Folds Are Not Just the Easiest to Design

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 17, 2026; This version: December 20, 2026 — Page-1 Lean verification summary update, mathematics and Lean source unchanged)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25457070](https://doi.org/10.5281/zenodo.25457070) · [Zenodo (latest version): 10.5281/zenodo.25363757](https://doi.org/10.5281/zenodo.25363757)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_fold-space-designability/tree/v2/lean

[Read the v2 paper](paper/fold_space_designability_v2.pdf) (`MD5 d657248bef841fbf6db3619e7bc3c31b`) · [v2 LaTeX source](paper/fold_space_designability_v2.tex) (`MD5 974c0b58de15f3c25c4b778a2766f3f6`) · [Companion replay archive](companion_archive.tar.gz)

## Abstract

About ten protein "superfolds" account for a disproportionate share of known proteins. The Protein Designability Hypothesis holds that they prevail because they are compatible with the largest numbers of foldable sequences. We test this hypothesis with three separately reported measures: wet-lab single-mutant stability tolerance (359,226 mutants in 360 domains), the sequence entropy of inverse-folding generators (149,520 ProteinMPNN decodes, plus ESM-IF1), and single-sequence structure-prediction recovery with AlphaFold 3, Boltz-2 and ESMFold (more than 10,000 predictions). We pair them with a structural census of 22,585 domains, including 14,751 CATH domains in 1,378 topologies. We find an asymmetric spectral duality. The normalized algebraic connectivity of the residue contact graph rises with superfamily diversity across topologies (partial t = +6.13, p = 1.2 × 10⁻⁹) and, in a primary 65-domain benchmark, with single-sequence foldability in all three predictors. Sites with high loading on the burial-weighted Perron eigenvector, by contrast, tolerate fewer mutations (cluster-collapsed mean ρ = −0.716 across 255 wet-lab domains). In stability-matched wet-lab data, designed "dark-matter" folds with no natural ancestry show a larger core-minus-surface tolerance gap than natural domains (+0.330 bits per residue across 6 design clusters; cluster-permutation p = 0.031). For sequences sampled at high temperature (T = 1.0), single-sequence AlphaFold 3 refolds 12 of 14 designed backbones to a TM-score of at least 0.5, against 5 of 17 superfolds (Fisher p = 0.003). Boltz-2 shows no significant overall contrast, and only an indicative positive contrast for designs released after 2023. These associations do not establish an ordering of global basin volumes. They are consistent with historical accessibility and functional constraints, rather than designability alone, shaping which folds nature uses. We also prove a lower bound on the number of sequences that a fixed predictor folds into a given backbone, distribution-free finite-sample lower confidence bounds for that number, an exact identity for the gap in the bound, and an exact decomposition of single-mutant energy variance in a pairwise contact-energy model with a dominant hydrophobic mode. These mathematical results are verified in Lean.

## Lean 4 Formalization

The main results are verified in Lean 4 using only Lean's three standard axioms, checked with `lake comparator` using `nanoda 0.4.32` (Theorems 1 to 3, Corollary 1, Proposition 1, and the contact-matrix log-determinant sign results of Section 4; zero custom axioms). The empirical data analyses and numerical benchmarks lie outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the exact scope and verification instructions.

## Reproducing the analyses

The companion replay archive [`companion_archive.tar.gz`](companion_archive.tar.gz) (SHA-256 `36f03ecad849f6a026d0102a15b34280abc76a69324a1010aaa03b8792d21d5c`) holds the 83-domain cohort ledgers and cleaned PDB files, the audited per-domain result tables for every modality, and the analysis and figure scripts. Its README refers to this paper by its working title, *Asymmetric Spectral Duality, High-Temperature Sequence Resilience, and Four Biophysical Regimes of Protein Fold Space*.

```sh
sha256sum companion_archive.tar.gz   # expect 36f03ecad849f6a026d0102a15b34280abc76a69324a1010aaa03b8792d21d5c
tar -xzf companion_archive.tar.gz
cd archive
sha256sum -c SHA256SUMS
pip install -r requirements.txt
chmod -R u+w results paper/figures
python3 src/s046_master_synthesis.py --root .
python3 src/s046_make_figures.py --root .
python3 src/eval_cd_physical_law.py
python3 src/verify_headline_claims.py --root .
```

These commands replay every downstream table, bound, asserted numerical check and figure. Upstream structure-prediction and language-model inference (AlphaFold 3, Boltz-2, ESM-IF1, Evo 2) ships as frozen result tables; re-running it needs the external model weights. Section 4 of the paper describes the scope of the replay.

## License

- **Manuscript, LaTeX source, figures and companion replay archive (`paper/`, `companion_archive.tar.gz`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (27 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:37:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v2_supplements`** — [`timestamps/v2_supplements/TIMESTAMP_PROOF.md`](timestamps/v2_supplements/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2_supplements/SHA256SUMS.txt`](timestamps/v2_supplements/SHA256SUMS.txt) (1 file: source archive) | RFC 3161 (DigiCert): `2026-12-20 17:41:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
