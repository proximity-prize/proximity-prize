import ProximityPrize.SubmissionBinaryLower.FourthMotionLocal48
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

theorem ep_1_5
    (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d : ℕ)
    (part : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (pass : Pressure t n₀ n₁ n₃ L M dt B o d) :
    0 < gate2ExactMargin 1 (9176*A48-1+312*(nᵣ:ℤ)+4200*L+2556*n₃+10346*M+8288*dt+B)
        ((t:ℤ)+5242874) (5*1) n₀ n₁ n₃ nᵣ nₑ M dt o d := by
  have nr : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  unfold Pressure at pass
  norm_num [gate2ExactMargin, gate2GroupedCost, gate2LocalCost, feeRows, A48, slot, graphBill,
      local_0_2072.1,local_0_2072.2,
      local_0_2071.1,local_0_2071.2,
      local_4588_2072.1,local_4588_2072.2,
      local_4587_2071.1,local_4587_2071.2,
      local_4586_2071.1,local_4586_2071.2,
      local_4744_2072.1,local_4744_2072.2,
      local_4742_2071.1,local_4742_2071.2,
      local_5866_2072.1,local_5866_2072.2,
      local_5863_2071.1,local_5863_2071.2,nr]
  omega

theorem ep_1_42
    (t n₀ n₁ n₃ nᵣ nₑ L M dt B o d : ℕ)
    (part : n₀ + n₁ + n₃ + nᵣ + nₑ = 2097152)
    (pass : Pressure t n₀ n₁ n₃ L M dt B o d) :
    0 < gate2ExactMargin 1 (9176*A48-1+312*(nᵣ:ℤ)+4200*L+2556*n₃+10346*M+8288*dt+B)
        ((t:ℤ)+5242874) (42*1) n₀ n₁ n₃ nᵣ nₑ M dt o d := by
  have nr : (nᵣ : ℤ) = 2097152 - (n₀ : ℤ) - n₁ - n₃ - nₑ := by omega
  unfold Pressure at pass
  norm_num [gate2ExactMargin, gate2GroupedCost, gate2LocalCost, feeRows, A48, slot, graphBill,
      local_0_2072.1,local_0_2072.2,
      local_0_2071.1,local_0_2071.2,
      local_4588_2072.1,local_4588_2072.2,
      local_4587_2071.1,local_4587_2071.2,
      local_4586_2071.1,local_4586_2071.2,
      local_4744_2072.1,local_4744_2072.2,
      local_4742_2071.1,local_4742_2071.2,
      local_5866_2072.1,local_5866_2072.2,
      local_5863_2071.1,local_5863_2071.2,nr]
  omega


end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
