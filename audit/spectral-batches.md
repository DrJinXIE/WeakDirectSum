# Spectral proof groups

Each group contains the original declarations of the listed spectral
parts in dependency order and shares a single import header. The
grouping changes the internal module paths. It does not modify the
statement, the proof of the reduction or the verifier configuration.
The only change to EveryField is the import list.

| New module | Former parts | Local seconds | Peak MiB |
| --- | --- | ---: | ---: |
| [Batch01](../OAI/SpectralParts/Batch01.lean) | P01, P03, P07 | 50.5 | 3071.1 |
| [Batch02](../OAI/SpectralParts/Batch02.lean) | P02, P04, P05, P06, P09 | 61.72 | 3567.7 |
| [Batch03](../OAI/SpectralParts/Batch03.lean) | P08, P10, P11, P12, P13 | 55.51 | 3164.7 |
| [Batch04](../OAI/SpectralParts/Batch04.lean) | P14 | 62.53 | 2731.3 |
| [Batch05](../OAI/SpectralParts/Batch05.lean) | P15, P16, P17, P18, P19, P20 | 36.67 | 3088.2 |
| [Batch06](../OAI/SpectralParts/Batch06.lean) | P21, P22, P23, P24 | 35.87 | 2871.7 |
| [Batch07](../OAI/SpectralParts/Batch07.lean) | P25, P26, P27, P28, P29 | 60.32 | 2964.8 |
| [Batch08](../OAI/SpectralParts/Batch08.lean) | P30, P31, P32 | 33.66 | 2856.2 |
| [Batch09](../OAI/SpectralParts/Batch09.lean) | P33, P34, P35 | 36.67 | 2890.8 |

Local times use two Lean threads per process. Peak denotes the maximum
working set of an individual Windows process. Timings vary with file
cache and competing jobs. The build kept the mathematical statements
and used the original toolchain and Mathlib revision. The local comparison
of EveryField, PlanarBound and Solution checked 95 exported declaration
types and 40 transparent bodies. Internal names, especially generated
pattern matching and recursor helpers, can differ in grouped modules.
This is a local test and does not certify a hosted preflight.
