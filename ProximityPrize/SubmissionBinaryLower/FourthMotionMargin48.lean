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
open B6407MixedTotal (regular three interpolate)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
open Tangent47
namespace Motion48
def slot (q H n₀ M dt:ℕ):ℤ:=
 let T:=433500000*q
 (n₀:ℤ)*29648850*((T:ℤ)+17472*H+1)+
 (dt:ℤ)*71354068*((T:ℤ)+2072*H+1)+
 ((dt:ℤ)*1036^2+(M:ℤ)*(10797^2-1036^2))*((T:ℤ)+23897*H+1)
def graphBill (q o d:ℕ):ℤ:=
 (q:ℤ)*(323837169069200680*o+46624060922080000*d)
def gate2ExactMargin (q:ℕ) (W WF:ℤ) (H n₀ n₁ n₃ nᵣ nₑ M dt o d:ℕ):ℤ:=
 let T:=433500000*q
 ((W+1)*(((T:ℤ)+1)*25910913 - q*188425713308) -
  (((T:ℤ)+1)*197578466236533032 - q*1795556743759910846078)) -
 ((W - WF+2)*(((T:ℤ) - H+1)*25889089 - q*188196037114) -
  (((T:ℤ) - H+1)*197337633555884939 - q*1792703076172925582384)) -
 2*(gate2GroupedCost q T H n₀ n₁ n₃ nᵣ nₑ M +
  (nᵣ:ℤ)*(feeRows 4747 2072 159 13537:ℤ)*((T:ℤ)+2072*H+1) +
  slot q H n₀ M dt)-graphBill q o d
def Pressure (t n₀ n₁ n₃ L M dt B o d:ℕ):Prop:=
 30355500000000+120076100*n₃+2900000000*o+415500000*d <
 100000000*t+136880000*n₀+130236400*n₁+524674280*L+213959000*M+139077000*dt+84298*B
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
