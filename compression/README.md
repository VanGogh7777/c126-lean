# Exact compression equalities for the C126 entrywise estimator variant

This project concerns C126 v0.6, Technical Supplement §S3, p. 3, Eqs. (S12)
and (S14), and the finite-index identity-coset placement in article
Appendix B, p. 11. The article and supplement are in [paper](paper).

The Lean estimator selects an orbit element by minimizing the sum of
absolute differences between entries of the empirical and orbit matrices.
The manuscript minimizes quantum trace distance at that step. The two
criteria can choose different orbit elements and hence different prepared
target states.

Both equalities concern the joint state and entire catalyst produced by the
entrywise estimator. The local encoder preserves quantum trace distance
to every product of a target density and the catalyst, and preserves
target–catalyst mutual information. The finite-index lift preserves both
after placement in the identity-coset block. The distance in these
equalities is half the trace norm of the difference of the states.
The output, catalyst and comparison use the same parameters and tableau
anchors. The equalities allow singular states and empty retained ranges.

The Challenge gives the original joint state by its entrywise Haar integral.
The Solution identifies that integral with the native cyclic output for
this same estimator and invokes the accepted preservation theorems.
The supporting proof library reuses the [C126 v0.5 companion modules
as ported for Compression](https://github.com/VanGogh7777/c126-lean/tree/9d9bed22a5c1632f279ea778eccb8a291abe9560/compression/proofs/LeanPool/C126).

## Eight supporting Comparator checks

In addition to the two compression statements, the Comparator checks that:

1. `power_density` gives a density matrix for every tensor power of a density matrix.
2. `power_unitary` keeps a tensor power of a unitary matrix unitary.
3. `power_rawMul` makes tensor powers preserve matrix multiplication.
4. `power_rawOne` gives the identity on the tensor-power basis.
5. `pair_nonneg` gives a nonnegative trace pairing of two positive semidefinite matrices.
6. `productPOVM_posSemidef` gives a positive semidefinite effect for every outcome of the finite product measurement in positive dimension.
7. `exists_nearest` guarantees a minimizer of the entrywise distance on the compact orbit.
8. `units_laws` checks the codec's matrix units: adjoints, within-block multiplication, zero products across blocks, and the diagonal sum equal to the identity.

## Verification

[Mechanical run 47706971182](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/47706971182)
checked the ten declarations on these executable inputs. The earlier
standalone C126 v0.6 proof port also had an independent source review of
the two equalities, the binding to the accepted Lean endpoints, and the
compatibility edits.

The package pins Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Build and audit it with the
lockfile in this directory.

```sh
lake build AuditNative AuditCompression
lake comparator --config comparator.json
```

## License and maintainer

The Lean code and the included manuscript and supplement PDFs are licensed
under [Apache-2.0](LICENSE). Mark Gladden is the responsible maintainer.
