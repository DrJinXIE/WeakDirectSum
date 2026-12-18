# The graph edition

## Reduction

Let Crossing(t, w, r) denote the identity in
[CrossingStatement](../CrossingStatement.lean), allowing r terms on each cut.
The condition Geo.Pivot.Unbounded says that for each natural C there is a
positive n for which Crossing(n², n, C n²) fails. Padding by zero products
covers all smaller lengths. No fixed rate of growth is needed.

[TensorReduction](../TensorReduction.lean) uses the derivative space of
an alleged short decomposition. A dimension count selects rows in distinct
blocks. A single projection is onto on the image of every selected row.
Triangular interpolation then produces a crossing with the original length
on each cut. See selectRows, commonProjection, projectedCrossing and
extraction. With k = M + 1, the choice C = 4 k⁶ suffices for the witnesses
at accuracy M.

To obtain the condition from CrossingBound, take n = k⁴⁰ for sufficiently
large k ≥ max(1,C), restrict the small labels to k³⁹ and pad up to k⁸⁴.
The proof of the resulting contradiction is Geo.Pivot.of_bound.
[PlanarBound](../PlanarBound.lean) still proves CrossingBound. The
[closed theorem](../Solution.lean) has the same statement as before.
There is no assumption about an external spectral result in its type.

## Build layout and provenance

The parent Stack edition has 1,370 proof modules. Of those, 993 are
represented by 138 grouped modules listed in [graph-groups.json](graph-groups.json).
Groups were selected using dependent sets, estimated time, size, private
names, critical paths and acyclicity. Imports are shared and declarations
are grouped in source order. Some identifier resolutions required explicit
qualification after joining namespaces and notation scopes.

The 55 paths in [machine-sources.json](machine-sources.json) are replaced by
[MachineProofs](../OAI/Computability/MachineProofs.lean). Its SOURCE comments
identify the retained passages from six files. The rest of that general
library is intentionally omitted. The reduced library targets OMA.disproof
and does not promise API compatibility with general uses of those modules.

The active frozen prefix writer retains two theorems. The marker lemmas in
W0257p1 moved into DiagonalCalendarEmissionRowsOnOriginalReports, separating
their use by DiagonalCalendarEarnedOriginalReportPoints from the lookup proof.
Earlier files under audit describe historical editions. Their module names
and timing records refer to those editions.

## Reproduction

Use the commands in the [project README](../README.md). The specification
includes one placeholder. It is built separately from the solution.
The solution was compiled using Lean 4.36.0 with two worker threads per
process, a 65536 KiB thread stack and the pinned Mathlib cache. The project
default is autoImplicit=false, except for the bundled Lemmata library.
Three independent roots were built first. TensorReduction was checked in
isolation against its two new inputs before building its only consumer.
The old Stack build is used for a separate compatibility comparison.
