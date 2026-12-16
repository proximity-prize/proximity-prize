import ProximityPrize.SubmissionBinaryLower.FourthMotionCost48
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

private theorem g2_src_early :
    affineMoments 1048575 2072 13538 2073 =
      ![2149701, 2969453648, 0, 3113693374224776, 4839457926888858098, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_src_long :
    affineMoments 1048575 2072 13538 13537 =
      ![25908841, 188397664644, 0, 197549055110824788, 1795158605351198347050, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2072 13538 2073 5732 0 2072 0 2073 0 0 (by decide) _ _ g2_src_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_src_full :
    affineMoments 1048575 2072 13538 13538 =
      ![25910913, 188425713308, 0, 197578466236533032, 1795556743759910846078, 0, 0, 0] := by
  rw [show (13538 : ℕ) = 13537 + 1 by decide, momentsNext, g2_src_long]
  decide +kernel

private theorem g2_src_moments :
    moments 1048575 2072 13538 =
      (25910913, 188425713308, 197578466236533032, 1795556743759910846078) := by
  rw [moments_eq_affineMoments, g2_src_full]; rfl

private theorem g2_cof_early :
    affineMoments 1048575 2071 13533 2072 =
      ![2147628, 2965158392, 0, 3109189478312204, 4830125854558008914, 0, 0, 0] :=
  earlyVectorReceipt _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)

private theorem g2_cof_long :
    affineMoments 1048575 2071 13533 13532 =
      ![25887018, 188168012342, 0, 197308247482728524, 1792305423830972974604, 0, 0, 0] := by
  apply extendPairReceipt 1048575 2071 13533 2072 5730 0 2071 0 2072 0 0 (by decide) _ _ g2_cof_early
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · intro j hj
    constructor <;> simp only [diagonalWidth, diagonalTop, cut] <;> (try split_ifs) <;> omega
  · decide +kernel

private theorem g2_cof_full :
    affineMoments 1048575 2071 13533 13533 =
      ![25889089, 188196037114, 0, 197337633555884939, 1792703076172925582384, 0, 0, 0] := by
  rw [show (13533 : ℕ) = 13532 + 1 by decide, momentsNext, g2_cof_long]
  decide +kernel

private theorem g2_cof_moments :
    moments 1048575 2071 13533 =
      (25889089, 188196037114, 197337633555884939, 1792703076172925582384) := by
  rw [moments_eq_affineMoments, g2_cof_full]; rfl

theorem gate2_src_linear_eq (W q T : ℕ) (h : 1048575 * 13537 ≤ W) (r : q * 13537 ≤ T + 1) :
    (linearDimension 1048575 W 2072 q T 13537 1 : ℤ) =
      ((W : ℤ) + 1) * (((T : ℤ) + 1) * 25910913 - q * 188425713308) -
        (((T : ℤ) + 1) * 197578466236533032 - q * 1795556743759910846078) := by
  have ss := dimension_eq_moments 1048575 W 2072 q T 13537 1 (by decide) (by decide) h r
  dsimp only at ss
  rw [g2_src_moments] at ss
  dsimp only at ss
  zify at ss
  linear_combination ss

theorem gate2_cof_linear_eq (W WF q T H : ℕ) (hW : WF ≤ W) (hT : H ≤ T)
    (h : 1048575 * 13532 ≤ W - WF) (r : q * 13532 ≤ T - H + 1) :
    (linearDimension 1048575 (W - WF) 2071 q (T - H) 13532 2 : ℤ) =
      ((W : ℤ) - WF + 2) * (((T : ℤ) - H + 1) * 25889089 - q * 188196037114) -
        (((T : ℤ) - H + 1) * 197337633555884939 - q * 1792703076172925582384) := by
  have cs := dimension_eq_moments 1048575 (W - WF) 2071 q (T - H) 13532 2 (by decide) (by decide) h r
  dsimp only at cs
  rw [g2_cof_moments] at cs
  dsimp only at cs
  zify [hW, hT] at cs
  linear_combination cs


end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
