# Mathematical audit of A355259

## Indexing and source agreement

[A355259](https://oeis.org/A355259/internal) starts at row 0, orders coefficients by ascending powers, and specifies the nodes n = 0,…,k in column k+1 of [A355257](https://oeis.org/A355257/internal). A355257’s heading says 0 ≤ r ≤ n, but its antidiagonal array and examples include A(0,1) = 1, A(0,2) = 3 and A(0,3) = 14. Every requested node has r = k+1 > n. The formalization follows the examples and the cross-reference by applying the same coefficient formula to all natural n and r. This resolves the indexing discrepancy. The manuscript already uses that full array. Its mathematical argument required no correction.

## Formal proof

1. In ℚ[[X]], geo_inverse proves that the geometric series in aX inverts 1−aX. The theorem fraction verifies both the denominator identity and constant term one for F = (1−X)/(1−2X). The formal derivative D multiplies coefficient i+1 by i+1. The theorems normalized_log and log_unique prove existence and uniqueness of L with zero constant term and L′F = F′. Thus the definition by formal integration of F′/F is independent of the proposed coefficient expansion.
2. The logarithmic derivative is the product of the geometric series for 2X and X. Its coefficient at j−1 is 2ʲ−1 for j positive. Theorems log_coeff and log_expansion give (2ʲ−1)/j. The zero coefficient is explicitly proved zero. Lean’s total division also represents it by 0/0 in the uniform formula.
3. Inverse_power verifies the inverse of (1−X)ⁿ using Mathlib’s invOneSubPow. Binomial_coeff derives the rising factorial divided by d! from the binomial coefficients. The n = 0 branch gives 1 for d = 0 and 0 otherwise.
4. Convolution expands the Cauchy product, drops the zero term and writes i = j−1. For 1 ≤ j ≤ r, the factorial multiplier is r!/(j(r−j)!) = (j−1)! binom(r,j). This gives precisely the manuscript’s sum, including the empty sum when r = 0.
5. PNat is a polynomial over ℕ built from the weights and Mathlib’s ascending Pochhammer polynomials. P maps it into ℚ[X]. Formula and evaluation identify this map with the finite sum and its values. Only i = 0 reaches degree k. Its factor is monic and its weight is k+1.
6. Uniqueness uses k+1 distinct rational nodes and Mathlib’s bound on the roots of a nonzero difference. The definition p chooses the unique interpolant. Identification proves p = P pointwise in k. The theorem tebni quantifies over every interpolant satisfying the original conditions.
7. Zero_column proves p₀ = 1. Zero_node proves A(0,k+1) = k!(2^(k+1)−1). Coefficients and shape apply to the interpolant itself.

## Verification boundary

The local run used the existing source cache at the locked revisions, with Lake path dependencies during compilation. The distributed manifest pins the Git revisions. Both modules compiled with warnings treated as errors and were replayed by lean4checker. The 29 public theorem audits use only propext, Classical.choice and Quot.sound. There are no external mathematical hypotheses, custom axioms, native decision procedures or proof placeholders.

The independent Python calculation reproduced the supplied certificate byte for byte. It checked 31 interpolation orders and 3,131 values. All 45 coefficients in its nine published rows matched the OEIS examples. The Lean proofs use neither Python nor JSON as premises.
