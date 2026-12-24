<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved using only Lean's three standard axioms, with no external results assumed (scope exceptions listed below).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_fold-space-designability/
<!-- LIVE-LINKS-END -->

# Lean proofs: Asymmetric Spectral Duality and Sequence-Capacity Bounds

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_fold-space-designability).

We prove all mathematical theorems, corollaries, and propositions of the paper in Lean 4 from Lean's three standard axioms alone, with no custom axioms and no unproved external hypotheses:

- **Theorem 1 and Corollary 1:** the exact random-order Gibbs capacity lower bound `B(X; T) ≤ c_des(X)`, constructive non-emptiness, supremum preservation, autoregressive normalization, and the exact temperature-mismatch discrepancy identity with explicit 20-letter witnesses where the mismatched expression exceeds `c_des(X)` or yields a negative discrepancy.
- **Theorem 2:** distribution-free per-domain finite-sample lower confidence bounds (both Maurer–Pontil Empirical-Bernstein and one-sided Hoeffding, paired with Clopper–Pearson) and multi-temperature Bonferroni family-wise coverage, including self-contained proofs of the Beta–Binomial CDF identity, Clopper–Pearson coverage, and the Maurer–Pontil (2009) Empirical-Bernstein inequality.
- **Theorem 3:** the unbiased inverse-probability volume identity, the exact two-term non-negative base-2 KL gap decomposition of `c_des(X) - B(X; T)`, and the population `T → ∞` limit `B(X; T) → c_des(X)`.
- **Proposition 1:** the exact fixed-profile Boltzmann entropy derivative and `O(β³)` small-`β` expansion, the orthogonal pairwise-covariance variance quadratic form, the decorrelated-neighbor trace reduction, and the Perron-aligned specialization.
- **Section 4 (Methods):** vanishing on the empty contact graph and strict negativity of the regularized contact-matrix log-determinant for non-empty zero-diagonal symmetric contact matrices satisfying the threshold condition.

What is proved and what empirical analyses lie outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 21 distinct declarations across 21 mapped rows (1 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
