# Exact compression equalities for the C126 physical catalyst

This project concerns C126 v0.6, Technical Supplement §S3,
p. 3, Eqs. (S12) and (S14), and the identity-coset placement in article
Appendix B, p. 11. The approved article and supplement appear in the paper
directory.

For the actual Haar/cyclic joint state and the entire catalyst, the local
physical encoder preserves trace distance to every product of a target
density and the catalyst. It also preserves the target–catalyst mutual
information. The finite-index lift preserves both quantities after placement
in the identity-coset block. The output, catalyst and comparison use the same
parameters and tableau anchors. Singular states and empty retained ranges
are allowed. The equalities concern the recoverable family specified in the
theorem statements.

The Challenge defines the original joint by its entrywise Haar integral.
The Solution uses the accepted equality between that integral and the actual
cyclic protocol output. It invokes the accepted local and finite-index
distance and information theorems on this same family. The Challenge imports
Mathlib and uses theorem placeholders for the two equality statements and
the explicitly listed constructor certificates. The Solution uses the
existing accepted proofs of those certificates.

The package pins Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and carries the selected native proof
closure. Build and audit it with the lockfile in this directory.

```sh
lake build AuditNative AuditCompression
lake comparator --config comparator.json
```

## License and maintainer

The Lean code and the included manuscript and supplement PDFs are licensed under [Apache-2.0](LICENSE). Mark Gladden is the responsible maintainer.
