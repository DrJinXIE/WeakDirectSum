# Compact build

This edition starts with the warning-free build of the proof of MO-444412.
The imported mathematical argument still uses the planar spectral theorem.
The five top-level proof files, Challenge, the pinned dependency versions,
and the comparator configuration are unchanged.

## Import paths

The [module index](compact.tsv) covers the 456 earlier auxiliary modules.
Of those, 244 remain standalone. Another 211 now occupy 75 files in
OAI.Grouped. Each original body has its own section marked with its
previous name. Six importers of OAI.Fused.W0250 now import its five
dependencies directly. Historical paths and hashes in other audit records
describe the corresponding earlier editions. The compact build has 3,756
direct project dependencies. This is a source distribution for the main
theorem. Clients of internal helpers may need to update imports and code.

## Changes in supporting proofs

- MachineProofs, StackProofs, B0023, P006, P019 and P020 use specific imports
  or existing transitive imports. G013 supplies local decidable equality for
  packets. Two custom parsers in G001 use distinct delimiters to protect
  identifiers in downstream declarations.
- Prune unused auxiliary statements identified from the earlier proof and
  source references. W0182 retains the notation needed for packet operands.
  W0183 additionally drops the unused frozen_profile_header_selection.
- W0183 reuses the physical-path witness with Exists.imp and shares ledger
  expressions. Lean checks the projected theorem under the original name
  frozen_profile_chosen_paths. The proof appears in the dependency trace.
- W0212 shares the calendar context and qualifies publicWork explicitly.
  W0228 and ten further modules share local parameters and notation.
  W0213 keeps the original proof body.

## Local verification

The proof build used Lean 4.36.0 with -j 2, --tstack=65536, and
-DwarningAsError=true. It used the autoImplicit setting of each library.
The specification was compiled into a separate directory. The comparison
checked Tensor3, rank, dsum and the type of OMA.disproof in independent
environments. The proof uses only propext, Classical.choice and Quot.sound.
The transitive project dependency trace had no unresolved entries.
