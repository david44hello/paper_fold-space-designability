# Nature's Favorite Protein Folds Are Not Just the Easiest to Design

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v4
**Permanent record:** https://mathpreprints.org/DTEAA.ZHPDA
**Zenodo DOI (v3):** https://doi.org/10.5281/zenodo.25549534
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25363757
**Hexagon preprint:** https://hexagonmath.org/2612.05129
**Timestamp proofs:** https://github.com/david44hello/paper_fold-space-designability/tree/main/timestamps

[Read the v3 paper](paper/fold_space_designability_v4.pdf) · [v3 LaTeX source](paper/fold_space_designability_v4.tex)

## Abstract

About ten protein "superfolds" account for a disproportionate share of known proteins. The Protein Designability Hypothesis holds that they prevail because they are compatible with the largest numbers of foldable sequences. We test this hypothesis with three separately reported measures: wet-lab single-mutant stability tolerance (359,226 mutants in 360 domains), the sequence entropy of inverse-folding generators (149,520 ProteinMPNN decodes, plus ESM-IF1), and single-sequence structure-prediction recovery with AlphaFold 3, Boltz-2 and ESMFold (more than 10,000 predictions). We pair them with a structural census of 22,585 domains, including 14,751 CATH domains in 1,378 topologies. We find an asymmetric spectral duality. The normalized algebraic connectivity of the residue contact graph rises with superfamily diversity across topologies (partial t = +6.13, p = 1.2 × 10⁻⁹) and, in a primary 65-domain benchmark, with single-sequence foldability in all three predictors. Sites with high loading on the burial-weighted Perron eigenvector, by contrast, tolerate fewer mutations (cluster-collapsed mean ρ = −0.716 across 255 wet-lab domains). In stability-matched wet-lab data, designed "dark-matter" folds with no natural ancestry show a larger core-minus-surface tolerance gap than natural domains (+0.330 bits per residue across 6 design clusters; cluster-permutation p = 0.031). For sequences sampled at high temperature (T = 1.0), single-sequence AlphaFold 3 refolds 12 of 14 designed backbones to a TM-score of at least 0.5, against 5 of 17 superfolds (Fisher p = 0.003). Boltz-2 shows no significant overall contrast, and only an indicative positive contrast for designs released after 2023. These associations do not establish an ordering of global basin volumes. They are consistent with historical accessibility and functional constraints, rather than designability alone, shaping which folds nature uses. We also prove a lower bound on the number of sequences that a fixed predictor folds into a given backbone, distribution-free finite-sample lower confidence bounds for that number, an exact identity for the gap in the bound, and an exact decomposition of single-mutant energy variance in a pairwise contact-energy model with a dominant hydrophobic mode.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_fold-space-designability/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 21 checked statements (Theorems 1–3, Corollary 1, Proposition 1, the contact-matrix log-determinant sign results of Section 4, and self-contained proofs of Clopper–Pearson coverage and the Maurer–Pontil empirical Bernstein inequality) are proved unconditionally using only Lean's three standard axioms. Empirical proteome, AlphaFold 3, Boltz-2, wet-lab, and numerical analyses are not formalized in Lean.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/` on tag `v2`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (27 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:37:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v2_supplements`** — [`timestamps/v2_supplements/TIMESTAMP_PROOF.md`](timestamps/v2_supplements/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2_supplements/SHA256SUMS.txt`](timestamps/v2_supplements/SHA256SUMS.txt) (1 file: source archive) | RFC 3161 (DigiCert): `2026-12-20 17:41:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:05:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:45:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
