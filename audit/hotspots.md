# Calendar proofs in the planar bound

The specification, solution statement, tensor argument and comparator
settings have the same SHA-256 digests as in the [base revision](https://github.com/DrJinXIE/WeakDirectSum/tree/0987a242132d2975d7021c5c48a265b45224520f).
The [first pass](optimization.md) regrouped the spectral branch. This
second pass changes how Lean builds three parts of its dependency tree.

## Source map

* W0222 reuses the typed arguments of the routing and decoding operations.
  It builds applications with those operands and packages related claims
  and proofs together. The previous private construction of a preparation
  at a separate address is redundant. Consumers still obtain the native
  preparation and the candidate postcondition through the same operations.
* W0234 shares the proof terms for source selection, measurement, registered
  completion and packet return before adding the definitions to the kernel.
  The four calculations are the same as in the base source. The surrounding
  calls and public projections keep their original statements.
* W0250 publicly imports five files, so the existing import path still works.
  The ranges below refer to the base revision of OAI/Fused/W0250.lean.

| New file stem | Source lines | Purpose |
| --- | --- | --- |
| W0250Geometry | 1–293 | Register the geometry at the selected site |
| W0250Writer | 294–515 and 847–923 | Recover the original writer and the report words |
| W0250Window | 516–846 | Obtain the argument window and the call bounds |
| W0250Lookup | 924–1273 | Recover the lookup and emission owners |
| W0250Returned | 1274–1514 | Transport the writer at the returned sites |

The geometry and writer commands share common subterms. The window proof
determines the statement in a single elaboration. The lookup and return
theorems project claims and proofs from the same packages. All generated
declarations go through Lean's kernel. The new geometry function uses
storeSelectedGeometry. The unused final wrapper physicalLookupWriterEvidence
and its projection SignedCalendarAt.publishedWriterForPhysicalLookup have
been omitted. External code using that pair should use the base revision.

W0222 no longer exports applyPreparationAtAddress. The signatures of
candidateReaderKept and CandidatePostReaderPreservation now describe
a single package and its proposition, respectively. There are no direct
references to those helpers outside W0222. In frozenIssuedPreparationOfCandidates
the explicit parameter code is named source. W0234 applies
frozenKeptOfCandidatePost to the first 54 arguments of a registered source
and then to eight additional arguments. A focused kernel test checked that
application with W0222 from this edition and the previous W0234 environment.

The last explicit binder of publishedWriterForReturnedSites is now
named _allowed. W0255 supplies it positionally. A caller using named
arguments can pass the final argument positionally as well.

The W0234 comparison checked the types of 24 named entries and the
bodies of 14 transparent definitions. All agreed up to definitional
equality after expanding numbered auxiliary proofs from the earlier
W0222 and W0234 builds.

The comparison of W0250 read the original and split module exports in
both directions. All 28 retained named entries, including syntax entries,
had unchanged universe parameters and identical, alpha-equivalent or
definitionally equal types. Nine retained transparent definition bodies
also agreed up to definitional equality after expanding numbered auxiliary
proofs from the original module. This comparison excludes generated names
and does not require opaque theorem proofs to be textually identical.

## Local checks

A comparison against the previous W0222 checked ten definitional equalities
by reflexivity. Direct compilation covered W0222 and W0234, all five W0250 sections
and their common entry point. Fifteen calendar declarations used only propext,
Classical.choice and Quot.sound. This is a local check of the changed
modules. The [subsequent build](W0223.md) also rechecked the proof through
Solution. Registry verification is still pending.

The following unchanged consumers also compiled against the new imports.

* OAI.Computability.BorderVNP.DiagonalCalendarReportWordsOnOriginalReports
* OAI.Computability.BorderVNP.DiagonalCalendarHostSetupOnOriginalReports
* OAI.Computability.BorderVNP.DiagonalCalendarWriterOnOriginalReports

Run the following in a fresh checkout with the pinned toolchain.

~~~sh
lake exe cache get
lake build OAI.Fused.W0222 OAI.Fused.W0250 OAI.Fused.W0234
lake build Challenge
lake build Solution
~~~

After building the two calendar modules, save the following as CheckHot.lean
outside the source tree and run `lake env lean /path/to/CheckHot.lean`.

~~~lean
module
import OAI.Fused.W0250
import OAI.Fused.W0222

open OAI.Computability.BorderVNP.Diagonal

#print axioms SignedCalendarAt.registeredPhysicalOnOriginalSelection
#print axioms SignedCalendarAt.writerOnOriginalSelection
#print axioms SignedCalendarAt.argumentOnOriginalSelection
#print axioms SignedCalendarAt.reportWordsOnOriginalSelection
#print axioms SignedCalendarAt.frozenLookupOwnerReadback
#print axioms SignedCalendarAt.frozenLookupSourceOwners
#print axioms SignedCalendarAt.frozenLookupEmissionOwners
#print axioms SignedCalendarAt.publishedWriterForReturnedSites
#print axioms SignedCalendarAt.frozenKeptOfCandidatePost
~~~

The second test checks the packet operations after the W0234 change.

~~~lean
module
import OAI.Fused.W0234
open OAI.Computability.BorderVNP.Diagonal

#print axioms SignedCalendarAt.frozenOriginalRunsOfCandidates
#print axioms SignedCalendarAt.frozenSubstantiatedAtSources
#print axioms SignedCalendarAt.frozenSubstantiatedAtRegisteredSources
#print axioms SignedCalendarAt.frozenGuardedPacketsAtCandidateNext
#print axioms SignedCalendarAt.guardedRegisteredPacket
#print axioms SignedCalendarAt.measuredOwnedColumn
~~~

## Timing

The [measurements](hotspots.tsv) are elapsed seconds per Lean process on
Windows with two Lean threads, a 65,536 KiB thread stack and cached
prerequisites. Peak working set is per process. The two historical records
are earlier local minima for the listed source digests. Concurrent machine
load and dependency caches varied. Adding module times counts overlapping
work more than once. These values do not predict the Linux runner's elapsed
time, simultaneous memory use or outcome.
