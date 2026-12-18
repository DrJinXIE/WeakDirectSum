# Optimized spectral branch

The base revision of [WeakDirectSum](https://github.com/DrJinXIE/WeakDirectSum/tree/0987a242132d2975d7021c5c48a265b45224520f)
contains the upstream notices and the original local arrangement. The
[change list](optimized-modules.tsv) records prior module hashes and
their destinations. Each new section is labeled with its previous module.
The earlier grouping records in this directory describe the base edition.

## Scope

The comparator still checks `OMA.disproof` against `Challenge`. The two
tensor definitions, rank definition, proof of the reduction, proof of the
crossing bound, final theorem and comparator configuration are byte-identical
to the base revision. The proof still invokes the all-field theorem
`OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane`. This record describes the first optimization pass. The later
[calendar changes](hotspots.md) also affect prerequisites of W0273.

## Changes

* Keep the geometric comparisons used for the plane argument and the
  relevant subcubic-grid projections. Omit auxiliary counting, parser and
  signed-verifier constructions outside this proof.
* In `EveryField`, derive the non-tree metric directly from the reference
  field witness and transfer it across equal characteristic. This drops the
  companion Gaussian alternative and the extra rectangular rank and square
  exponent conclusions. Those APIs remain available in the base revision.
* Regroup 220 source modules as 35 modules. Each group shares one
  import phase. The source sections remain in topological order.
* Make the filter equalities in the slot argument explicit, specify the
  exterior degrees and the two matrix types in the cut factorization,
  qualify the additive antidiagonal
  and close the failing decoder guard by simplification.

The assembly removed 56 project modules outside the retained dependency
graph. The independent challenge contains its original placeholder.
