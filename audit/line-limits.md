# Source layout for mechanical preflight

The [split index](line-limits.tsv) lists the modules extracted from 15
files in the [compact build](compact.md). Each file was divided at a
pre-existing section boundary. The last part retains the original module
name and publicly imports its predecessor. Clients continue to use the
original imports. Concatenating the bodies in the order shown recovers
the original text after the exposed public section header.

The 341 Lean files include the independent Challenge and the 340 modules
used by Solution. All begin with a module header. The largest has 9,892
physical lines. The direct import graph was checked with Lean. The five
top-level proof files, the specification and comparator.json remain
unchanged. License and credit information is in [NOTICE](../NOTICE).

The local checks used Lean 4.36.0 with warnings treated as errors for
each proof module. The specification was compiled separately. It has
one expected placeholder warning and no proof module imports it.
The comparison target is OMA.disproof. The hosted workflow records its
own result for the exact Git commit it runs against.
