# StackProofs and calendar edits

## Dependency selection

This version is intended for the proof of OMA.disproof. The former 46
RationalHitting module paths are gone. [StackProofs](../OAI/Computability/StackProofs.lean)
retains declarations from 21 source files in order, including Model and
BinaryFactorial. It omits 25 files unrelated to this build. Each retained
section has a SOURCE comment. The reduced library does not preserve all
upstream interfaces. Generated helper names may change. Three old
matchers are now shared with wordValue and incrementWord. After unfolding
the corresponding matchers, all nine affected auxiliary bodies agreed
up to bound variable names. Four generated theorems had a different
export classification. The private module data contained their closed
proofs and the axiom check found no unexpected dependencies.

The following eight modules now import StackProofs. Their bodies are unchanged.

- OAI.Computability.BorderVNP.CellStructured
- OAI.Computability.BorderVNP.StackFrameMachine
- OAI.Fused.B0214
- OAI.Fused.B0224x0
- OAI.Fused.B0224x1
- OAI.Fused.B0275
- OAI.Fused.B0302
- OAI.Fused.B0347

## Seven further edits

Generated proof terms are checked by Lean. The local comparison examined
the listed exported type signatures and transparent bodies against the
preceding bundled version. It excluded compiler-generated proof auxiliaries.
The original challenge, solution, comparison configuration, pinned dependency
versions and submission workflow remain unchanged.

| Module | Change | Types | Bodies |
| --- | --- | ---: | ---: |
| [DiagonalCalendarBareOwnedHostWords](../OAI/Computability/BorderVNP/DiagonalCalendarBareOwnedHostWords.lean) | Use the 56 binders of the selected lookup directly for the host-word family. | 4 | 3 |
| [DiagonalCalendarEarnedOriginalReportPoints](../OAI/Computability/BorderVNP/DiagonalCalendarEarnedOriginalReportPoints.lean) | Reuse the stored point type and insert the header instance at the original execution argument. Reuse the point theorem for the family. | 3 | 2 |
| [DiagonalCalendarHostWordsOnOriginalReports](../OAI/Computability/BorderVNP/DiagonalCalendarHostWordsOnOriginalReports.lean) | Reuse the checked calendar arguments for the original writer and word count. | 1 | 1 |
| [DiagonalCalendarSuppliedHostSource](../OAI/Computability/BorderVNP/DiagonalCalendarSuppliedHostSource.lean) | Use the calendar arguments of the checked readback and the transport lemma. | 7 | 4 |
| [W0183](../OAI/Fused/W0183.lean) | Group repeated parameters of the history proofs. Serialize elaboration locally for the largest proofs. | 15 | 6 |
| [W0252p1b](../OAI/Fused/W0252p1b.lean) | Build the families from the same selected admission and the fields of the checked return. | 13 | 8 |
| [W0256b](../OAI/Fused/W0256b.lean) | Reuse the inferred proposition of each selected witness in a dependent pair. Share the resulting expression and reuse the calibrated reader arguments. | 8 | 5 |

## Former RationalHitting sources

| Former module | Status |
| --- | --- |
| OAI.Computability.RationalHitting.Model | retained |
| OAI.Computability.RationalHitting.Evaluation | omitted |
| OAI.Computability.RationalHitting.Affine | omitted |
| OAI.Computability.RationalHitting.Wronskian | omitted |
| OAI.Computability.RationalHitting.LaurentReduction | omitted |
| OAI.Computability.RationalHitting.SmallExpansion | omitted |
| OAI.Computability.RationalHitting.Rectangular | omitted |
| OAI.Computability.RationalHitting.PaddedRank | omitted |
| OAI.Computability.RationalHitting.QuantumSeries | omitted |
| OAI.Computability.RationalHitting.QuantumMatrices | omitted |
| OAI.Computability.RationalHitting.BlockDivision | omitted |
| OAI.Computability.RationalHitting.Deformation | omitted |
| OAI.Computability.RationalHitting.CyclotomicGrid | omitted |
| OAI.Computability.RationalHitting.Certificates | omitted |
| OAI.Computability.RationalHitting.Generator | omitted |
| OAI.Computability.RationalHitting.IntegralLift | omitted |
| OAI.Computability.RationalHitting.EncodingBounds | omitted |
| OAI.Computability.RationalHitting.Determinant | omitted |
| OAI.Computability.RationalHitting.Executable | omitted |
| OAI.Computability.RationalHitting.StackLanguage | retained |
| OAI.Computability.RationalHitting.StackSimulation | omitted |
| OAI.Computability.RationalHitting.FiniteCompiler | omitted |
| OAI.Computability.RationalHitting.InputAdapter | omitted |
| OAI.Computability.RationalHitting.OutputAdapter | omitted |
| OAI.Computability.RationalHitting.Compiler | omitted |
| OAI.Computability.RationalHitting.StackWords | retained |
| OAI.Computability.RationalHitting.BinaryAddition | retained |
| OAI.Computability.RationalHitting.BinaryMultiply | retained |
| OAI.Computability.RationalHitting.BinarySubtract | retained |
| OAI.Computability.RationalHitting.BinaryDivision | retained |
| OAI.Computability.RationalHitting.BinaryGcd | retained |
| OAI.Computability.RationalHitting.BinaryFactorial | retained |
| OAI.Computability.RationalHitting.BinaryBinomial | retained |
| OAI.Computability.RationalHitting.BinomialBounds | omitted |
| OAI.Computability.RationalHitting.DenseRecords | retained |
| OAI.Computability.RationalHitting.SignedBinary | retained |
| OAI.Computability.RationalHitting.RationalBinary | retained |
| OAI.Computability.RationalHitting.Procedures | retained |
| OAI.Computability.RationalHitting.ProcedurePairs | retained |
| OAI.Computability.RationalHitting.ProcedureControl | retained |
| OAI.Computability.RationalHitting.Feasibility | retained |
| OAI.Computability.RationalHitting.Tabulation | retained |
| OAI.Computability.RationalHitting.ListProcedures | retained |
| OAI.Computability.RationalHitting.SignedArithmetic | retained |
| OAI.Computability.RationalHitting.DenseDeterminant | omitted |
| OAI.Computability.RationalHitting.UnaryArithmetic | retained |
