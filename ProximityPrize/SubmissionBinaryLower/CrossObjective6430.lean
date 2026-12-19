import ProximityPrize.SubmissionBinaryLower.NativeCompanionProjection6430
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def CrossObjective6430 (D:KerD45Data):Prop:=
 (289577*1000000≤1000000*((D.W_F:ℤ)-5242874)+2501795*(D.n0:ℤ)+1250811*(D.n1:ℤ)-
   1061750*(D.n3:ℤ)-56231*((denominator (D.gj 2)).natDegree:ℤ) ∨
 285937*1000000≤1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
   1104114*(D.n3:ℤ)-63521*((denominator (D.gj 2)).natDegree:ℤ) ∨
 269392*1000000≤1000000*((D.W_F:ℤ)-5242874)+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 280118*1000000≤1000000*((D.W_F:ℤ)-5242874)+2418971*(D.n0:ℤ)+1209370*(D.n1:ℤ)-
   1148532*(D.n3:ℤ)-81618*((denominator (D.gj 2)).natDegree:ℤ)+124*(B6407H16Total.nativeExceptional D:ℤ) ∨
 289965*1000000≤1000000*((D.W_F:ℤ)-5242874)+2557810*(D.n0:ℤ)+1278825*(D.n1:ℤ)-
   1148120*(D.n3:ℤ)-59318*((denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 285135*1000000≤1000000*((D.W_F:ℤ)-5242874)+2505284*(D.n0:ℤ)+1252538*(D.n1:ℤ)-
   1172183*(D.n3:ℤ)-72181*((denominator (D.gj 2)).natDegree:ℤ)+131*(B6407H16Total.nativeExceptional D:ℤ) ∨
 279776*1000000≤1000000*((D.W_F:ℤ)-5242874)+2417871*(D.n0:ℤ)+1208819*(D.n1:ℤ)-
   1227965*(D.n3:ℤ)-83896*((denominator (D.gj 2)).natDegree:ℤ)+118*(B6407H16Total.nativeExceptional D:ℤ) ∨
 285223*1000000≤1000000*((D.W_F:ℤ)-5242874)+2501623*(D.n0:ℤ)+1250715*(D.n1:ℤ)-
   1154869*(D.n3:ℤ)-68043*((denominator (D.gj 2)).natDegree:ℤ)+142*(B6407H16Total.nativeExceptional D:ℤ) ∨
 289683*1000000≤1000000*((D.W_F:ℤ)-5242874)+2548253*(D.n0:ℤ)+1274035*(D.n1:ℤ)-
   1122040*(D.n3:ℤ)-57958*((denominator (D.gj 2)).natDegree:ℤ)+167*(B6407H16Total.nativeExceptional D:ℤ) ∨
 (290091*1000000≤1000000*((D.W_F:ℤ)-5242874)+2557551*(D.n0:ℤ)+1278677*(D.n1:ℤ)-
   1131422*(D.n3:ℤ)-58328*((denominator (D.gj 2)).natDegree:ℤ)+34683*(B6407H16Total.nativeExceptional D:ℤ) ∨
 290706*1000000≤1000000*((D.W_F:ℤ)-5242874)+2559488*(D.n0:ℤ)+1279636*(D.n1:ℤ)-
   1152883*(D.n3:ℤ)-56308*((denominator (D.gj 2)).natDegree:ℤ)+54093*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276761*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355499*(D.n0:ℤ)+1177617*(D.n1:ℤ)-
   1136653*(D.n3:ℤ)-94010*((denominator (D.gj 2)).natDegree:ℤ)+107*(B6407H16Total.nativeExceptional D:ℤ)) ∨
 (281289*1000000≤1000000*((D.W_F:ℤ)-5242874)+2411625*(D.n0:ℤ)+1205709*(D.n1:ℤ)-
   1110330*(D.n3:ℤ)-75537*((denominator (D.gj 2)).natDegree:ℤ)∨splitD54 D))
theorem cross54 (D:KerD45Data) (h:splitD54 D):CrossObjective6430 D:=by
 unfold CrossObjective6430
 iterate 11 right
 exact h
/-- The interpolation plans charge the same reduced denominator. -/
theorem second_objective_or_cap_6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (gate:3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤304300000+1195*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤305860000+1142*(D.n3:ℤ)):
  CrossObjective6430 D∨(((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤323318)∧D.n0+D.n1≤20320∧D.n3≤15911∧236330≤(denominator (D.gj 2)).natDegree ∧
   1000*((D.W_F:ℤ)-5242874)+1538*((D.n0:ℤ)+D.n1)≤
    244140000+250*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)):=by
 by_cases no54:splitD54 D
 ·exact Or.inl (cross54 D no54)
 by_cases h:A.secondPhi B=0
 ·rcases terminal_leading_cap47 input h short39 no54 tight42 with obj|cap
  swap
  ·exact Or.inr cap
  left
  unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
  simp only [terminalCoordinates] at obj
  unfold CrossObjective6430
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only [h₁]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only [h₂]
  ·right;right;right;right;right;right;right;right;right;right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only [h₃]
 ·left
  have hComp:=native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate short39 input.cap input.primitive
  unfold CrossObjective6430
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp
