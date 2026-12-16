import ProximityPrize.SubmissionBinaryLower.FourthMotionMargin48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48

theorem local_0_2072 :
    rankKerD 0 2072 = 0 ∧ localMoment 0 2072 = 0 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_0_2071 :
    rankKerD 0 2071 = 0 ∧ localMoment 0 2071 = 0 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_4588_2072 :
    rankKerD 4588 2072 = 35264365002 ∧ localMoment 4588 2072 = 134213233239254 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_4587_2071 :
    rankKerD 4587 2071 = 35233808922 ∧ localMoment 4587 2071 = 134060166925158 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_4586_2071 :
    rankKerD 4586 2071 = 35216950537 ∧ localMoment 4586 2071 = 133973012706176 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_4744_2072 :
    rankKerD 4744 2072 = 37946787264 ∧ localMoment 4744 2072 = 148292802939762 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_4742_2071 :
    rankKerD 4742 2071 = 37896947467 ∧ localMoment 4742 2071 = 148033728618068 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_5866_2072 :
    rankKerD 5866 2072 = 60211384443 ∧ localMoment 5866 2072 = 279667585901228 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem local_5863_2071 :
    rankKerD 5863 2071 = 60120518000 ∧ localMoment 5863 2071 = 279104058361822 :=
  B6402DimensionBudget.fm_bridgeRL _ _ _ _ (by decide +kernel) (by decide +kernel)


end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
