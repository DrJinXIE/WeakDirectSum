# Calendar compilation and local checks

This pass follows the [earlier memory measurements](calendar-memory.md).
The four files below still have their original module names and imports.
The public tensor statement, the reduction, the planar spectral theorem
and the comparator settings remain unchanged.

* [W0232](../OAI/Fused/W0232.lean) reads the original cursor, register and
  address evidence from the source assignment. The marked fields retain
  the explicit AssignedFields return type, which W0242 uses when reading
  their operands.
* [W0234](../OAI/Fused/W0234.lean) uses the guarded decoder and route
  already present in the selected preparation. The registered packet
  refers to the data of the actual dispatch. Lean checks the new terms.
* [W0251](../OAI/Fused/W0251.lean) shares the frozen lookup parameters
  across the geometry and opening results and extracts the indices
  required by the markers and packet reports.
* [W0254](../OAI/Fused/W0254.lean) uses the indices from the writer and
  the supplied observations to instantiate the 125 arguments of the
  control theorem. The proof still discharges all 11 remaining premises.

[Measurements](calendar-build.tsv) include all 33 affected proof modules.
The previous timings refer to the most recent verified builds of the
same modules. The test used Lean 4.36.0 with two threads per process and
the pinned Mathlib revision on Windows. Each column represents a single
measurement under varying concurrent loads. Peak working set includes
mapped files. Sums of module durations do not measure parallel elapsed
time. A hosted Linux build can have different timing and memory usage.

The independent specification is excluded from the proof environment.
Lean checked the declarations with the standard kernel. Local tests
compared the named interfaces and transparent definitions with their
predecessors. Further verification by the registry would be separate.
