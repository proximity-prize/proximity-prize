import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareFinite6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareLow6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearDivisibility6407
import ProximityPrize.SubmissionBinaryLower.ExteriorRootCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureSquare

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6402HardFactor B6407Table4Common B6407Table4Common.KerD45Syzygy
open B6407Table4K B6407NativePlace B6407ExteriorNative B6407ScaledShearPullback
open B6407NativeLabelAssembly

local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing Fld[X]
local notation (priority := high) "X" => Polynomial.X

noncomputable def physicalBase (D : KerD45Data) (q : Fld[X]) (rootK : E) (marked : Finset I) :
    ℕ → ℚ
  | 1 => D.W_F
  | 2 => (denominator (D.gj 2)).natDegree
  | 3 => D.n0
  | 4 => D.n1
  | 5 => D.n3
  | 6 => B6407H16Total.nativeExceptional D
  | 7 => (D.n0 : ℚ)+D.n1
  | 8 => (D.W_F : ℚ)-5242874
  | 9 => marked.card
  | 10 => (D.gj 2).natDegree
  | 11 => ((D.gj 1).natDegree : ℚ)-2097152
  | 12 => q.natDegree
  | 13 => spatialDegree rootK
  | _ => 0

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureSquare
