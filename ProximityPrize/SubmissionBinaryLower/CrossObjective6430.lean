import ProximityPrize.SubmissionBinaryLower.DegreeOne40
import ProximityPrize.SubmissionBinaryLower.NativeCompanionProjection6430
import ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

def CrossObjective6430 (D : KerD45Data) : Prop :=
  (281129*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2501797*(D.n0:ℤ)+1250812*(D.n1:ℤ)-
      1061749*(D.n3:ℤ)-56232*((denominator (D.gj 2)).natDegree:ℤ) ∨
  278117*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2486883*(D.n0:ℤ)+1243340*(D.n1:ℤ)-
      1104113*(D.n3:ℤ)-63521*((denominator (D.gj 2)).natDegree:ℤ) ∨
  271757*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2358636*(D.n0:ℤ)+1179185*(D.n1:ℤ)-
      1110476*(D.n3:ℤ)-85757*((denominator (D.gj 2)).natDegree:ℤ)+136*(B6407H16Total.nativeExceptional D:ℤ) ∨
  274280*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2428972*(D.n0:ℤ)+1214369*(D.n1:ℤ)-
      1130926*(D.n3:ℤ)-76245*((denominator (D.gj 2)).natDegree:ℤ)+144*(B6407H16Total.nativeExceptional D:ℤ) ∨
  279636*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2509181*(D.n0:ℤ)+1254479*(D.n1:ℤ)-
      1106501*(D.n3:ℤ)-59673*((denominator (D.gj 2)).natDegree:ℤ)+36027*(B6407H16Total.nativeExceptional D:ℤ) ∨
  277568*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2486266*(D.n0:ℤ)+1243011*(D.n1:ℤ)-
      1120518*(D.n3:ℤ)-65614*((denominator (D.gj 2)).natDegree:ℤ)+29605*(B6407H16Total.nativeExceptional D:ℤ) ∨
  281148*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2548255*(D.n0:ℤ)+1274037*(D.n1:ℤ)-
      1122039*(D.n3:ℤ)-57958*((denominator (D.gj 2)).natDegree:ℤ)+168*(B6407H16Total.nativeExceptional D:ℤ))

/-- The interpolation plans charge the same reduced denominator. -/
theorem second_objective_6430 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (input : NativeInputs A r)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ))
    (short39 : 1000*((D.W_F:ℤ)-5242874)+1314*(2*(D.n0:ℤ)+(D.n1:ℤ)) ≤ 296700000+1186*(D.n3:ℤ))
    (tight42 : 1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ)) ≤ 297570000+1142*(D.n3:ℤ)) :
    CrossObjective6430 D := by
  by_cases h : A.secondPhi B = 0
  · have obj := terminal_leading_objective input h short39 tight42
    unfold terminalPrices directObjective leadingObjective at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
  · exact native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B h input.width gate input.cap input.primitive

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
