# A weak form of Strassen’s direct sum conjecture fails for complex three-tensors

Jin Xie · Lean 4.36.0 · Mathlib v4.36.0

The main theorem concerns ordinary rank over the complex numbers. For every
real ε > 0 some pair of three-tensors has direct sum rank strictly less than
(1/2 + ε) times the sum of the two ranks. The compared declaration is
`OMA.disproof`. The comparison excludes the two additional corollaries
in Section 5 of the accompanying manuscript.

## Reading the proof

* [Challenge.lean](Challenge.lean) gives the definitions and the negated
  uniform bound. The single hole belongs to this independent specification.
* [TensorDefs.lean](TensorDefs.lean) gives the same definitions on the proof side.
* [CrossingStatement.lean](CrossingStatement.lean) defines a bound for
  two finite sums supported on different bipartitions.
* [TensorReduction.lean](TensorReduction.lean) constructs witnesses and
  deduces the negative answer from that bound.
* [PlanarBound.lean](PlanarBound.lean) proves the bound from the planar
  spectral theorem in [EveryField.lean](OAI/LinearAlgebra/SpectralBooks/EveryField.lean).
* [Solution.lean](Solution.lean) combines the two results. It neither imports
  the challenge nor assumes the spectral theorem as an axiom.

## Building

Use the toolchain in `lean-toolchain` and the exact Mathlib revision in
`lake-manifest.json`. After installing Lean via elan, run the following
from the project root. The final command builds a large dependency tree.

```sh
lake exe cache get
lake build Challenge
lake build TensorReduction
lake build Solution
```

## Mechanical preflight

The manually triggered [GitHub Actions workflow](.github/workflows/palomar.yml)
uses the full Palomar pipeline with the standard execution profile. Run it
on the exact commit intended for submission. It declares that the submitter
is a responsible author or maintainer of this formalization. See the [submission instructions](https://submit.palomar-registry.org/llms.txt)
for the preflight and intake requirements.
Registration is a separate decision.

## Scope of the local checks

The [source layout](audit/line-limits.md) includes 335 auxiliary modules
and five main proof modules. Challenge is the independent specification.
The [compact build](audit/compact.md), [graph build](audit/graph-build.md) and [warning cleanup](audit/warnings.md)
describe earlier editions. The comparison targets Theorem 1.1. The proof
of its geometric step differs from the argument in the manuscript.

For fast iteration, build TensorReduction alone. Its only project imports
are TensorDefs and CrossingStatement. The theorem Geo.Pivot.negative_of_unbounded
takes a hypothesis about crossing length. The full build discharges it via
Geo.Pivot.of_bound and the planar spectral theorem. Only the full build
proves OMA.disproof.

The local build used the pinned Mathlib artifacts and treated warnings as
errors in the proof modules. For this revision we rebuilt the affected modules
and checked the source and build records of the other modules. A separately
compiled Challenge agreed with the solution on the theorem statement and
the definitions of the tensor type, rank and direct sum. The one expected
placeholder warning is confined to the independent specification.

The Lean 4.36.0 kernel, NanoDa 0.4.17 with four threads and its default stack,
and con-ron in verified mode accepted the same complete local export on
Windows. These checks are separate from Palomar's hosted verification.
The updated proofs abstract the cost of two fixed templates and keep
dependent report evidence together to reduce repeated type checking.

This revision changes how the planar bound stores dependent programs and
lookup evidence. The Lean kernel checks the resulting declarations. The
tensor theorem, its specification, the imported modules and the allowed
axioms are unchanged from the [previously checked revision](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50446587313).
That run covers commit `ad9399c1b66dbc7225d1e375d3b2258ec528aa6f`.

For a short check after the build, put the following in a separate file
and run `lake env lean Check.lean`. Import only `Solution` in this file.
The two modules declare the same names in separate environments.

```lean
module
import Solution
#check OMA.disproof
#print axioms OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane
#print axioms Geo.negative_of_crossing
#print axioms Geo.proven_crossing
#print axioms OMA.disproof
```

The local check reported only `propext`, `Classical.choice` and `Quot.sound`.
It also checked `OMA.disproof` against the explicit negation in the specification.
Palomar performs its own comparison and review using
[comparator.json](comparator.json) and [formalization.yaml](formalization.yaml).

## Sources and credit

The [original problem](https://mathoverflow.net/questions/444412)
is due to Nick Chen. The statement adapts [MBMMurad's formalization](https://github.com/lefttosolve2/open-math-agents/blob/44a8e963848a30969d5242d01a9072ac9aa3e352/statements/mo-444412.lean).
See [NOTICE](NOTICE) for dependency attribution, licensing, and AI assistance.
The [earlier Lean proof](https://github.com/DrJinXIE/open-math-agents/tree/a302fd9d66e6732b95def4e2ecf8472a4b4c9b66)
uses a different argument. This proof uses a balanced construction and
does not invoke a bound on the exponent of matrix multiplication.
