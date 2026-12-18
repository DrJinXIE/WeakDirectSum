# Compiling the route and lookup proofs

This revision builds on the [previous pass](calendar-build.md).
It keeps all local imports and the original benchmark statement. The
edits are local to six files. Several commands assemble Lean expressions
from existing declarations. Each new definition or theorem is submitted
to the Lean kernel through the ordinary declaration interface.

* [W0225](../OAI/Fused/W0225.lean) obtains network and placement data
  from the funded history. The runner reuses the saved route arguments.
* [W0247](../OAI/Fused/W0247.lean) reuses the measured column parameters
  when constructing the execution and its observations.
* [W0249a](../OAI/Fused/W0249a.lean) projects the checked inputs directly
  from the readback, retaining the original frame entry function. It
  constructs the original candidate, prepared row and emission in the
  context of that readback.
* [W0249b](../OAI/Fused/W0249b.lean) derives the registered image, memory
  and layout from the same lookup and replay. The geometric statements
  refer to the original recorded visits.
* [W0253](../OAI/Fused/W0253.lean) uses the receipt type determined by
  the native delivery and extracts the selected site's header fields.
* [W0268p1](../OAI/Fused/W0268p1.lean) uses the stored report parameters,
  the route pins and the clock already fixed by the preceding proof.

[Measurements](route-build.tsv) give the Windows elapsed time of one
successful compilation per project module, with two Lean threads per
process in this pass. Historical rows use the shortest available local
record for the old source. Missing CPU and peak memory data are blank.
Peak working set includes memory-mapped data. Concurrent load and cache
state varied. Summed times count overlapping intervals and do not predict
the Linux runner's elapsed time or peak memory.

The comparisons check declaration types and transparent definition
bodies up to kernel definitional equality. The names of certain local
binders can differ. In W0225 the history argument of the functions
returned by frozenRegistrationAtNativeNext and frozenSourceRegistrationRunner
is called h in this revision. The project uses those arguments positionally.
