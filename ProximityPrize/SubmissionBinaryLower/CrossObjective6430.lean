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
  277593*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2550967*(D.n0:ℤ)+1275392*(D.n1:ℤ)-
      1189521*(D.n3:ℤ)-59482*((denominator (D.gj 2)).natDegree:ℤ) ∨
  274866*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2486888*(D.n0:ℤ)+1243344*(D.n1:ℤ)-
      1104112*(D.n3:ℤ)-63522*((denominator (D.gj 2)).natDegree:ℤ) ∨
  277484*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2497181*(D.n0:ℤ)+1248498*(D.n1:ℤ)-
      1061237*(D.n3:ℤ)-56681*((denominator (D.gj 2)).natDegree:ℤ) ∨
  (273505*1000000 ≤ 1000000*((D.W_F:ℤ)-5242874)+2456367*(D.n0:ℤ)+1228079*(D.n1:ℤ)-
      1104576*(D.n3:ℤ)-67773*((denominator (D.gj 2)).natDegree:ℤ) ∧
    (D.W_F:ℤ)-5242874+4*(D.n0:ℤ)+2*(D.n1:ℤ) ≤ 294529)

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
    unfold terminalPrices directObjective leadingObjective highObjective sharpObjective at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃ | ⟨h₄,hg⟩
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right
      left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right
      right
      left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]
    · right
      right
      right
      constructor
      · apply (Int.cast_le (R:=ℚ)).mp
        push_cast at h₄ ⊢
        linarith only [h₄]
      · apply (Int.cast_le (R:=ℚ)).mp
        push_cast at hg ⊢
        linarith only [hg]
  · have h' := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B h input.width gate input.cap input.primitive
    rcases h' with h'|h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
