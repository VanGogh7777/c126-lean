# Reachability and retained memory in finite correlated catalysis

This project accompanies Mark Gladden’s [C126 v0.6 article](paper/c126_manuscript_v0_6_finaldraft.pdf)
and [technical supplement](paper/c126_technical_supplement_v0_6_finaldraft.pdf).
One Comparator checks seven statements about finite covariant catalysis:

- Theorem 1 classifies approximate reachability and exact reachability for
  positive-definite targets. The constructive statements give separable output,
  exact return of the whole catalyst, and the stated correlation tolerances.
- Theorem 2 bounds the retained memory of one physical protocol for an admissible
  positive-definite target. It keeps the actual least eigenvalue, exact sample
  prescription, finite dimension estimate, and the remainder above its threshold.
- Supplement S4.1 gives the one-factor Fourier-projector rank and exact row
  support, and the mixed-sector rank factorization with both row cutoffs. These
  formulas describe the sectors in the physical construction.

See [scope](SCOPE.md) for the exact premises and [formalization metadata](formalization.yaml)
for the manuscript locators and source credits. The package pins Lean 4.36.0
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake build C126Proofs Audit ChallengeCatalysis SolutionCatalysis AuditCatalysis
lake comparator --config comparator.json
```

The intentional placeholders are in the standalone Mathlib-only Challenge.
The Solution invokes the accepted proofs. The Comparator runs Lean and NanoDa.
The Lean code and included article and supplement use [Apache-2.0](LICENSE).
Mark Gladden is the responsible maintainer.
