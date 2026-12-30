# Unlabeled Projective Line Reconstruction and Error Correction

This Lean 4 library formalizes results from *Unlabeled Projective Line Reconstruction and Error Correction*. Each camera sees a collection of projected lines. The main question is how many views determine the spatial lines when the observations do not say which lines correspond across images.

[Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Arithmetic certificates](paper/certificates) · [Lean library](Unlabeled.lean)

## What changes when labels are lost?

Suppose the camera sequence is known. Let $n \ge 9$ be the number of spatial lines. An adversary may replace at most $b \ge 1$ projections of each line and at most $c$ entries of each view, with $1 \le c \le n$. Over both the reals and the complex numbers, the sharp generic thresholds for recovering the unordered world are

| Information supplied | Minimum number of views |
| --- | --- |
| Cameras and labels | $2b+2$ |
| Cameras alone | $(n+1)b+2$ |

The difference is $(n-1)b$ views. For example, with nine lines and one error allowed per line, the minimum rises from four views to twelve. With labels, each row retains two common correct projections across any two explanations at the threshold. Without labels, the explanations may assign the same observations to different rows. The lower-bound examples use **identical cameras** for the two inequivalent worlds.

[LabelCost.lean](Unlabeled/LabelCost.lean) combines the [labeled upper bound](Unlabeled/LabeledUpper.lean), [labeled collisions](Unlabeled/LabeledCollision.lean), and [unlabeled collisions with fixed cameras](Unlabeled/KnownCameraBoundary.lean). The theorem `LabelCost.minima` expresses the thresholds as least elements.

## Build and inspect

Install Lean through elan. The repository pins Lean 4.36.0 in [lean-toolchain](lean-toolchain) and mathlib v4.36.0 in [lakefile.toml](lakefile.toml). Keep [lake-manifest.json](lake-manifest.json) to reproduce the dependency revisions. From the repository root, run

```sh
lake exe cache get
lake build Unlabeled
```

The first command downloads cached mathlib artifacts. To inspect the statements, save the following as `Example.lean` and run `lake env lean Example.lean`.

```lean
import Unlabeled

open Unlabeled

#check Complete.complex
#check LineErrors.real
#check LabelCost.real
#check LabelCost.complex
#check LabelCost.minima
#print axioms LabelCost.real
```

## Guide to the proofs

All names below are relative to the `Unlabeled` namespace. In the recovery results, genericity concerns the clean source. The adversary can inspect the entire clean sequence before choosing errors. A competing explanation need only satisfy the stated validity and budget constraints.

| Paper | Lean entry points | Result |
| --- | --- | --- |
| Theorem 1 | [Complete](Unlabeled/Complete.lean) — `real`, `complex`, `lower_real`, `lower_complex`, `count_matchings` | Complete-view threshold, ambiguity below it, and the complex matching count |
| Theorem 2 | [Errors](Unlabeled/Errors.lean) — `real`, `complex` | Sharp world recovery threshold for whole-image replacements |
| Proposition 11 | [DegreeComplete](Unlabeled/DegreeComplete.lean) — `degree` | 36 simple complex solutions for general ordered data from nine lines in three views |
| Theorem 14 and the comparison following it | [LineErrors](Unlabeled/LineErrors.lean) and [LabelCost](Unlabeled/LabelCost.lean) — `real`, `complex` | Line substitutions, boundary ambiguity, and the cost of unknown correspondence |
| Theorem 17 | [CameraDistance](Unlabeled/CameraDistance.lean) — `real`, `complex` | Camera disagreement on a fixed world |
| Corollary 18 | [MixedErrors](Unlabeled/MixedErrors.lean) — `real`, `complex` | Combined line and whole-image replacements |
| Section 9, finite decoding | [DecoderCorrect](Unlabeled/DecoderCorrect.lean) — `real`, `complex` | Correctness under the exact solving contract |
| Proposition 19 | [RealMatch](Unlabeled/RealMatch.lean) — `eight`, `nine` | Realizable matchings on nonempty Euclidean open sets in coordinates |
| Theorem 20 | [Missing](Unlabeled/Missing.lean) — `real`, `complex` | Separate deletion limits for camera recovery and full reconstruction in three views |

## Scope of verification

**Geometry.** The degree proof establishes simplicity through invertible derivatives in normalized local coordinates. It treats the specific counting problem in the paper. It does not develop a general intersection theory or construct a global quotient scheme.

**Computation.** The [oracle contract](Unlabeled/DecoderOracle.lean) requires exact equality tests and a finite list of solutions over the chosen field that are isolated after complexification. The contract also applies to degenerate systems. [OracleExistence](Unlabeled/OracleExistence.lean) proves `DecoderOracle.Oracle.nonempty` by classical choice. The decoder proof establishes mathematical correctness for any such oracle. It gives no executable polynomial solver or bit-complexity bound.

**Certificates.** Lean checks the mathematical claims used by the proofs. The individual Python programs and all of their example outputs are outside the scope of the formalization.
