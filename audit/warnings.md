# Warning cleanup

The project keeps the graph edition's proof and import graph. The changes
are confined to the 54 supporting modules listed in [the manifest](warnings.tsv).
In particular, the independent specification, tensor definitions, reduction,
crossing statement, planar bound, solution and comparator configuration
are byte-identical to their graph edition versions.

The previous log index listed 260 rows. Eight hint lines contained the
text “warning” and were counted twice with their parent diagnostics.
The 252 distinct compiler warnings were addressed without disabling linters.

- Replace deprecated APIs and imports, and remove unused simplification rules.
- Resolve Cube explicitly to the namespace used in the earlier build.
- Simplify tactic sequences, treating subgoals that are already closed separately.
- Keep the parameter order in four circuit lemmas using explicit instances.
- Pass arguments explicitly to the host elaborator in W0232. In W0255,
  check the presence of the names required by the stored context.
- Remove the unused compatibility alias eval.match_1 in Batch02. This was
  an internal name for an automatically generated matcher.

The local check ran Lean 4.36.0 with -j 2 --tstack=65536
-DwarningAsError=true for each proof file. Project autoImplicit settings
were the same as in lakefile.toml. No cached project modules were imported
from the graph edition. The reference build was used for a separate
comparison. A normal build of Challenge emits one expected placeholder
warning. Do not import it into a proof file.
