import ProximityPrize.SubmissionBinaryLower.FourthMotionMoment48
import ProximityPrize.SubmissionBinaryLower.FourthMotionLoad48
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

def slot (q H n₀ M dt:ℕ) : ℤ :=
  let T:=246247809*q
  (n₀:ℤ)*22368016*((T:ℤ)+15448*H+1)+
  (dt:ℤ)*(2*2072*13538+4*2072*2072)*((T:ℤ)+2072*H+1)+
  ((dt:ℤ)*1036^2+(M:ℤ)*(10797^2-1036^2))*((T:ℤ)+23897*H+1)

def graphBill (q o d:ℕ) : ℤ :=
  (q:ℤ)*(320595425562760680*o+26494120576000000*d)

def gate2ExactMargin (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d : ℕ) : ℤ :=
  let T := 246247809 * q
  ((W + 1) * (((T : ℤ) + 1) * 25910913 - q * 188425713308) -
    (((T : ℤ) + 1) * 197578466236533032 - q * 1795556743759910846078)) -
  ((W - WF + 2) * (((T : ℤ) - H + 1) * 25889089 - q * 188196037114) -
    (((T : ℤ) - H + 1) * 197337633555884939 - q * 1792703076172925582384)) -
  2 * (gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ M +
    (nᵣ : ℤ) * (feeRows 4744 2072 156 13537 : ℤ) * ((T : ℤ) + 2072 * H + 1) +
    slot q H n₀ M dt)-graphBill q o d

def Pressure (t n₀ n₁ n₃ L M dt B o d:ℕ) : Prop :=
  30048330000000+120220000*n₃+5029000000*o+415600000*d <
  100000000*t+193080000*n₀+130230000*n₁+354000000*L+212460000*M+124180000*dt+84298*B

theorem gate2_endpoint_positive (q : ℕ) (W WF : ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d : ℕ)
    (hp : 0 < q) (hl : 5 * q ≤ H) (hi : H ≤ 42 * q)
    (p0 : 0 < gate2ExactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ M dt o d)
    (p1 : 0 < gate2ExactMargin q W WF (42 * q) n₀ n₁ n₃ nᵣ nₑ M dt o d) :
    0 < gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d := by
  have eq : (37 * (q : ℤ)) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d =
      ((42 * (q : ℤ)) - H) * gate2ExactMargin q W WF (5 * q) n₀ n₁ n₃ nᵣ nₑ M dt o d +
      ((H : ℤ)-5*q) * gate2ExactMargin q W WF (42 * q) n₀ n₁ n₃ nᵣ nₑ M dt o d := by
    unfold gate2ExactMargin gate2GroupedCost gate2LocalCost slot
    push_cast; ring
  by_contra! hle
  have hL : 37 * (q : ℤ) * gate2ExactMargin q W WF H n₀ n₁ n₃ nᵣ nₑ M dt o d ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  have h1 : 0 ≤ (H : ℤ)-5*q := by omega
  have h2 : 0 ≤ 42 * (q : ℤ) - H := by omega
  rcases (show 0 < (H : ℤ)-5*q ∨ 0 < 42 * (q : ℤ) - H by omega) with a | a
  · have := mul_pos a p1; have := mul_nonneg h2 p0.le; omega
  · have := mul_pos a p0; have := mul_nonneg h1 p1.le; omega


end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
