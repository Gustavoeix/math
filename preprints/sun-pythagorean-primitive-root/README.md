# Sun’s Pythagorean Primitive-Root Conjecture under Dirichlet GRH

Gustavo Souza Gonçalves · [OEIS A260960](https://oeis.org/A260960) · Research model GPT 6.2 Astra

**Status — Formally verified reduction with additional explicit hypotheses.** The Lean conclusion matches the area conjecture. A proof from GRH alone remains open in this project.

## What the kernel checks

In Spec.lean, Target p requires natural numbers 0 < a < b < c < p, the integer identity a² + b² = c², even ab, and multiplicative order p−1 for the residue of the integer ab/2. The ordering agrees with the sequence definition. Sun.Conjecture quantifies over every prime p > 7.

Proof.lean proves the following theorem. Its inputs are propositions in the theorem type. The axiom audit alone cannot establish these inputs.

```lean
theorem reduction (ch : CharacterBounds) (db : List Record) (valid : Valid db)
    (fin : FiniteCoverage (db.map Record.p)) (qr : Reciprocity)
    (tbl : Tables) (dec : DecimalBound) : Conjecture
```

| Input still required | Exact scope |
| --- | --- |
| CharacterBounds | Core lower bound and aggregated complementary loss estimate in Lemmas/Sieve.lean, for the selected split and the full core. The character orthogonality, indicator expansion, Fourier inversion and Gauss bound have not been formalized here. |
| db and Valid db | A concrete list of witnesses with a proof that all pass the Boolean checker. Main.lean checked every supplied record at runtime. The complete data file is outside the kernel proof. |
| FiniteCoverage | Membership of every required prime in the keys of that same list. Covers the prefix from 100, medium primes failing the numerical test, and generated signed wheel candidates passing the remaining filters. |
| Reciprocity | The supplement for 2 and the two signed square implications in Lemmas/Bridge.lean. |
| Tables | Four positive and four negative pseudosquare lower bounds. Minimality remains external. |
| DecimalBound | For each prime in decade m ≥ 17, an Euler least nonresidue at most floor((7(m+1))²/9). This is the integer consequence needed from the analytic result. The GRH implication and real logarithm conversion remain external. |

### Proof map

* **Algebra.** Lemmas/Algebra.lean proves the odd construction, both alternatives when r = 2, nonsquareness, scaling, the side bounds and the prime-divisor order criterion. Least uses the Euler test. The proof needs only the direction from a failed test at a nonzero residue to nonsquareness.
* **Sieve.** Certificates/Extras.lean counts interval overlaps and proves the total weight. Lemmas/Sieve.lean proves the weighted union bound, a rational separation lemma, and positivity under the two discrepancy estimates. No square root or real rounding is used in this deduction.
* **Arithmetic.** Lemmas/Factors.lean bounds the primorial and the full-core factor. Certificates/Intervals.lean checks 65 bins against 42 possible factor counts with exact integers and proves the floor transfer. Extras verifies the medium coefficient ratios, Taylor polynomial comparison and small-prime count. Certificates/Tail.lean gives a discrete induction for every decade from 74 onward. Proof.lean combines all ranges.
* **Finite cases.** Certificates/Witness.lean proves modular exponentiation and checker soundness. Certificates/Prefix.lean proves every eligible prime below 100 succeeds, including primality enumeration. Lemmas/Wheel.lean proves that the CRT lift includes every qualifying residue for both signs, including the block bounds. This does not verify the entire C++ execution.
* **Pseudosquares.** Lemmas/Bridge.lean deduces the small-nonresidue conclusion from the signed reciprocity implications and the table lower bounds. Proof.lean checks all four applications.

## Reproduction

Install elan and Git. The toolchain is Lean 4.19.0 and the Mathlib commit is locked in lake-manifest.json. Run from the project root.

```sh
lake build
lake env lean Proof.lean
lake env lean --run Main.lean
```

The optional Mathlib cache can accelerate the first build. For replay with the matching external lean4checker v4.19.0 binary, run `lake env /path/to/lean4checker -v Spec Lemmas Certificates Proof`. The pinned lean-action workflow enables that checker and uploads the audit log. Hosted CI has not been run here.

Local verification reused the prior build’s pinned source archives and local path resolution. The distributed configuration uses the Git revisions. See verification.txt for actual commands, 42 public theorem audits and replay of 12 modules. Sun.reduction depends only on propext, Classical.choice and Quot.sound. No native_decide is used. The separate Lean runtime scan relies on the interpreter and file parsing for its reported result. No runtime result enters Lean as an axiom.

See AUDIT.md for the mathematical checks, reproduction of the external enumeration, and remaining gaps. original/final_proof.md is the supplied Portuguese manuscript, preserved byte for byte. The checkpoint contained no LaTeX or typeset PDF. Statements about GRH formalizations in the original are the manuscript’s claims and have not been relied upon.

[Lean project and audit material](../../lean/sun-pythagorean-primitive-root/).
