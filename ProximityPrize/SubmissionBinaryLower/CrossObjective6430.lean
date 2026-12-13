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
  278000*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2502900*(D.n0:ℤ)+1251300*(D.n1:ℤ)-
      1062000*(D.n3:ℤ)-56200*((denominator (D.gj 2)).natDegree:ℤ) ∨
  274900*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2486888*(D.n0:ℤ)+1243344*(D.n1:ℤ)-
      1104112*(D.n3:ℤ)-63522*((denominator (D.gj 2)).natDegree:ℤ) ∨
  277773*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2547428*(D.n0:ℤ)+1273631*(D.n1:ℤ)-
      1114842*(D.n3:ℤ)-57188*((denominator (D.gj 2)).natDegree:ℤ)+13410*(B6407H16Total.nativeExceptional D:ℤ)

/-- The interpolation plans charge the same reduced denominator. -/
theorem second_objective_6430 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (input : NativeInputs A r)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576) :
    CrossObjective6430 D := by
  by_cases h : A.secondPhi B = 0
  · have obj := terminal_leading_objective input h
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
