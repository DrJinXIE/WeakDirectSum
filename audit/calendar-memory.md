# Local calendar build

This pass follows the [W0223 build](W0223.md). Both builds use Lean 4.36.0
and Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The mathematical statement, the tensor definitions, the proof in Solution,
the planar spectral argument and the comparison configuration are unchanged.

## Source changes

* [W0255](../OAI/Fused/W0255.lean) — Reuse the calibrated parameters and the restored writer evidence. This preserves the opening, delivery and replay conditions.
* [DiagonalCalendarIssuedRowEmission](../OAI/Computability/BorderVNP/DiagonalCalendarIssuedRowEmission.lean) — Build the four pieces of evidence over the shared arguments of the frozen lookup. Project the statement and proof from the resulting dependent pair.
* [W0257p1](../OAI/Fused/W0257p1.lean) — Reuse the emission parameters, share the values of intermediate observations and derive marker inputs from the selected lookup. Lean checks the resulting declarations.
* [W0270](../OAI/Fused/W0270.lean) — Derive all three report theorems from one calibrated telescope. Only the predicates that omit the header bound receive a shorter argument list.
* [DiagonalCalendarEarnedOriginalReportPoints](../OAI/Computability/BorderVNP/DiagonalCalendarEarnedOriginalReportPoints.lean) — Reuse the checked route operands, assemble native reader arguments in batches and share the final witness. Inline the local values before abstracting the remaining arguments and drop intermediate inference caches. The kernel checks the complete existence proof.
* [W0273](../OAI/Fused/W0273.lean) — Infer the type of the pin while building the witness. The complete closed program receives the kernel check when its definition is added.

## Local measurements

[Module data](calendar-memory.tsv) covers the 12 affected proof modules.
Each invocation used two Lean threads, a 65536 KiB thread stack and the
same file-specific options on Windows. Timings are from one build of each
version on the same machine, with varying concurrent work. Memory denotes
the peak working set of one Lean process. It includes mapped data and can
differ from the aggregate memory charged to a Linux cgroup.

The local build reuses identical source dependencies. Module times cannot
be added to obtain wall time for a parallel build. The hosted workflow,
the comparator and independent kernel replay require separate validation.
