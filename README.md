**SELF-CONTAINED / EXPLICIT** for the Lean results below. **Partial classification.**

# Primitive prime divisors on a family of elliptic curves

For each integer $t\ge 4$, let $E_t$ be the curve $y^2-txy+y=x^3-x^2$
with $Q=(0,0)$ and $W_i=\psi_i(Q)$. A prime is primitive at a positive
index if it divides that term and divides no earlier positive term.
This includes primes of bad reduction. The sequence starts with
$1,1,-1,t-1,t$ at index one.

## Exact domain

For every such parameter, `EDS.Verified.exact_on_domain` proves the
equivalence below on the union of the following sets of positive indices.

| Indices | Proof |
| --- | --- |
| 1 through 64 | Initial values, index eight, prime indices and polynomial certificates |
| Every prime | Strict growth at odd indices and first occurrence |
| Every power of two | Doubling, specializations and index eight |
| Twice a prime congruent to 2 or 3 modulo 5 | Doubling and two residue tests |
| Every power of three | A tripling identity and growth |
| Three times any prime | Small-index certificates and the tripling identity |

On this domain, a term lacks a primitive prime divisor exactly when

* the index is 1, 2 or 3, or
* the index is 8 and $3t=2^h+1$ for some odd natural number $h\ge 5$.

The equation expresses exact division by three. The sufficient direction
holds for **all** positive indices. The converse outside the displayed
union is **UNVERIFIED**. This includes the remaining composite indices
from 65 to 4096 and the general analytic exclusion above 4096.
The full L5 classification and the general upstream problems remain
outside the claims of this repository.

## Proof structure

* `Curve.lean` proves positivity of the discriminant and evaluates the
  Mathlib division polynomials for every integer index. The normalized
  EDS construction commutes with casting and evaluation. `Nonzero.lean`
  proves nonvanishing at every nonzero integer index.
* `Rank.lean` proves that the first positive occurrence of a prime divides
  every index where the prime appears. Thus the test for an old prime can
  be restricted to proper divisor indices of at least four.
* `OddBound.lean` derives a sum of squares from elliptic net identities.
  `OddGrowth.lean` proves strict growth of absolute values within each odd
  residue class modulo four. At a prime index a nonunit must have a new prime.
* `Powers.lean` proves that the tripling quotient has magnitude greater
  than one in the indicated range. Any shared prime must be three.
  The occurrences of three at indices 4, 5 or 7 exclude that possibility
  for the arguments used here.
* `Eight.lean` proves that the eighth term has a new prime exactly when
  $3t-1$ has an odd prime divisor, and derives the exponent conditions.
* `DoubleCoprime.lean` bounds the contribution of shared primes to the
  doubling quotient. `Specialize.lean` derives periodic tables at zero and
  one. At $t=4$, `FourMod.lean` uses two alternating windows of seven
  terms modulo nine. `Twos.lean` and `Twice.lean` combine the bounds
  with these congruences. This also covers $4096=2^{12}$.
* `Table.lean` and `MoreTerms.lean` check the polynomials in $t-4$ by the even and odd
  recurrences. `Certificates.lean` and `MoreFactors.lean` supply a factor for each required
  composite term except the eighth. Bézout identities confine shared
  primes to the divisors of a small positive integer $D$. Residue checks
  exclude roots modulo the squares of those primes. Nonnegative shifted
  coefficients and direct checks below the shift give an absolute value
  greater than $D$. The gcd argument in `Sieve.lean` supplies a new prime.
  The interpreter and its correctness proofs are in `Poly.lean`.

The dense polynomial certificates replace the input archive's finite
sieve within the displayed interval. Their degrees and kernel reduction
cost grow rapidly. The coefficient lists are untrusted data. Lean checks
each identity and residue test by kernel reduction. No external numerical
calculation or analytic estimate is assumed.

## Reproduction

Use Lean 4.36.0 and the pinned Mathlib v4.36.0 revision. The Ubuntu 24.04
workflow installs Bubblewrap and loads its AppArmor profile. In a clean
checkout with Python 3.11 or later, PyYAML and working user namespaces, run

```bash
set -euo pipefail
ulimit -s 262144
python3 scripts/manifest.py --check
sha256sum -c SHA256SUMS
python3 scripts/verify.py metadata
mapfile -t modules < <(python3 scripts/verify.py imports)
lake exe cache get "${modules[@]}"
lake --wfail build
lake env lean Audit.lean | tee axioms.log
python3 scripts/verify.py axioms axioms.log
lake env python3 scripts/verify.py leanchecker
lake comparator | tee comparator.log
python3 scripts/verify.py comparator comparator.log
```

`Challenge.lean` and `Solution.lean` give twelve statements over the same
checked proof development. The comparator checks exports and proof
dependencies. Only `propext`, `Quot.sound` and `Classical.choice` are
permitted. The workflow also replays each local module with leanchecker.

## Provenance

Section 1 of `proof.md` in `FC-scout-l5-eds-exact-20261230.zip` supplies
the target. Both digests are recorded in `formalization.yaml`. The archive's
`L4/upstream.md` identifies the following pinned sources.

* [Elliptic divisibility sequences](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/EllipticDivisibilitySequence.lean)
* [Primitive prime divisors](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjecturesForMathlib/NumberTheory/PrimitivePrimeDivisor.lean)

The nonsingularity definition is reproduced under the EDS namespace.
The primitive divisor predicate specializes the upstream definition to
this integer sequence.

Copyright 2026 Hirofumi Nakano. Licensed under Apache-2.0.
