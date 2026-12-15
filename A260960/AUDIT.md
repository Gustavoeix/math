# Mathematical and computational audit

## Sieve normalization

The manuscript’s positive weights are multiplied by H+1. Their integral sum is H(H+1). For shift t the number of overlapping pairs from [0,H] is H+1−t with natural subtraction. These identities and the weighted union bound are proved. In the intended character argument the Fourier transform of the autocorrelation is a squared modulus divided by H+1. Its sum is p. An even nonprincipal character vanishing at zero then gives the desired positive-side bound by Fourier inversion and the Gauss estimate. Deriving the two discrepancy estimates in Lean remains the main analytic gap.

For the precise connection with Estimate, let C denote core mass, L the sum of the losses over the complement, U = (H+1)θ(E), and X a rational upper bound for √p. The intended u/v is U. Put δ₀ = d/D and B/D = s−1+δ₀ for s positive. The manuscript gives C ≥ U(H−(W−1)X). At the actual δ it gives

    L ≤ (1−δ)C + U W (s−1+δ) X.

Replacing δ by δ₀ needs a sign check. If C ≥ UWX the right side decreases with δ. Otherwise the trivial bound L ≤ sC gives the required estimate at δ₀. For an empty complement the loss is zero. This justifies the intended form of the hypotheses on paper. In Lean, sieve combines these bounds with the union inequality and yields a scaling factor when H²d² > p((W−1)d+WB)².

## Numerical checks

The selected core sizes are 0 for k below 2, 1 up to 11, 2 up to 33 and 3 thereafter through 41. Only sufficiency is needed. The density recurrence uses unreduced fractions. Its numerator uses truncated subtraction, which stays at zero after a nonpositive step. The positive denominator checks on relevant rows exclude that case. The proof bounds the actual factor count by removing the maximum prime and counting smaller primes. At 42 factors the lower bound exceeds 10⁷⁴.

For the infinite range the proof uses W⁷ ≤ (2⁴²)⁷p and c ≤ (3(m+1))⁴. Induction proves (2⁴⁴)¹⁴(3(m+1))⁵⁶ < (10ᵐ)⁵ for m ≥ 74. Together these give (4c)¹⁴(W²p)⁷ < p¹⁴. The floor estimate p ≤ 4cH yields W²p < H². This avoids differentiating the manuscript’s real-valued ratios. The separate threshold theorem also tests the manuscript’s eighth-power inequalities with 75 in place of 74 in the logarithm upper bound, a stronger comparison.

## Bibliographic checks

* [OEIS A260960](https://oeis.org/A260960/internal) specifies the area condition and a least hypotenuse, with zero if none exists. Positivity is equivalent to existence. The separate perimeter conjecture is outside the statement.
* [Lamzouri, Li and Soundararajan, Corollary 1.1](https://arxiv.org/abs/1309.3595) states under GRH that the least quadratic nonresidue lies below (log p)² for primes p ≥ 5. Since p < 10^(m+1) and log 10 < 7/3, this implies the required integer cap by Euler’s criterion. Only the rational Taylor comparison and the use of the cap are formalized. No external GRH proof was integrated or authenticated.
* [Sorenson, Table 1](https://arxiv.org/abs/1001.3316) matches all four positive values. The [Lukes–Patterson–Williams paper](https://doi.org/10.1090/S0025-5718-96-00678-3) was inaccessible from the available network. The four negative entries were checked for the signed residue conditions but their transcription and minimality remain unverified. The table below gives the inputs used. Each upper endpoint is at most both entries.

| Range, upper endpoint excluded | R | Positive | Negative |
| --- | ---: | ---: | ---: |
| 10¹² to 10¹³ | 157 | 112434732901969 | 47375970146951 |
| 10¹³ to 10¹⁴ | 179 | 178936222537081 | 493092541684679 |
| 10¹⁴ to 10¹⁵ | 193 | 2854909648103881 | 1088144332169831 |
| 10¹⁵ to 3·10¹⁸ | 263 | 10198100582046287689 | 3546374752298322551 |

## Finite computation

The rerun reproduced the four CSVs, generated header, JSON certificates and wheel counts byte for byte. The independent prime count in the medium script does not itself prove that each omitted prime passed the sieve. The Lean membership hypothesis records this distinction explicitly.

| Computation | Observed result |
| --- | ---: |
| Eligible primes through 1,000,000 | 78,494 |
| Additional through 2,000,000 | 70,435 |
| Additional through 10⁹ | 50,698,601 |
| Of these, numerical sieve passes | 50,637,260 |
| Of these, individual certificates | 61,341 |
| Wheel exceptions in the next three decades | 95,616 / 11,380 / 18 |
| Total explicit records checked by Main.lean | 317,284 |

The wheel uses 142,560 classes modulo 892,371,480. For each lift, r = (r mod M) + M⌊r/M⌋ has quotient below q whenever r < Mq. Reduction modulo M preserves every previous square test. In the negative branch M−(p mod M) is nonzero and below M because the mod-8 condition excludes zero. The Lean proof establishes inclusion in these classes. Checking all blocks, filters and primality decisions against the table keys remains open.

For reproduction, copy original into a scratch directory. Use Python 3 with SymPy and a C++17 compiler. These scripts regenerate files in their current directory.

```sh
python medium_certificate.py
python gap_certificate.py
python final_analytic_certificate.py
python verify_prefix.py
python verify_scale_tail.py
g++ -O3 -std=c++17 medium_pilot.cpp -o medium
./medium
python verify_medium.py
g++ -O3 -std=c++17 wheel_gap.cpp -o wheel
./wheel >wheel_gap.txt
python verify_wheel.py
python pack.py
```

pack.py was added for this project. It sorts the legs and supplies candidate prime factors of p−1 with multiplicity. Compare witnesses.txt with Certificates/witnesses.txt. The Lean checker verifies the factor product, primality of each factor, nonzero area, modular power tests, parity, side bounds and identity. Its soundness theorem assumes p is prime, as supplied by the conjecture. The Python/C++ checks also test primality of p. The runtime row count alone provides no proof of exhaustive coverage. See logs/enumeration.txt and logs/witnesses.txt.
