import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 40000
set_option Elab.async false
set_option maxRecDepth 5900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
local notation "ι" => algebraMap L[X] EL
local notation (priority := high) "X" => Polynomial.X

private theorem nz (f : K[X]) (h : f≠0) : planeMap f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h


private theorem locator_nonzero (s : Finset L) : (∏ x∈s,(X-C x):L[X])≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _)





namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def terminalY (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : E :=
  planeMap (alphaY (C A.eta) B.num B.den)

theorem terminalY_ne (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    A.terminalY B≠0 := nz _ (alphaY_separable (c:=C A.eta) B.coprime).ne_zero

noncomputable def TerminalData.fourthErrA (data : TerminalData A B r) : E :=
  (planeMap B.den*((planeMap (C A.gamma))^2*planeMap (D.gj 2)))*
    (A.terminalZ B)^2*data.S^2/(A.terminalV B)

noncomputable def TerminalData.fourthErrB (data : TerminalData A B r) : E :=
  (planeMap (A.secondG B)/(A.terminalD B))*data.S*A.terminalY B*
    planeMap A.layer.den*B.next*(A.terminalV B)

theorem TerminalData.fourthErrA_ne (data : TerminalData A B r) : data.fourthErrA≠0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (nz _ B.den_ne) (mul_ne_zero (pow_ne_zero _ (nz _ (C_ne_zero.mpr A.gamma_ne))) (nz _ D.g2_ne_zero)))
    (pow_ne_zero _ data.terminalZ_ne)) (pow_ne_zero _ data.S_ne)) data.terminalV_ne


theorem TerminalData.fourth_error_identity (data : TerminalData A B r) :
    A.terminalV B*data.S*A.terminalY B+planeMap B.den*(A.terminalD B*A.terminalV B)^4=
      data.fourthErrA+data.fourthErrB := by
  unfold TerminalData.fourthErrA TerminalData.fourthErrB terminalY
  exact data.companion



end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
