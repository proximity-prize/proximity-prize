import ProximityPrize.SubmissionBinaryLower.DeepLossNative6415
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossHBridge6412
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossGBridge6412
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSmallTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointTransport6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalTransportGlobal6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLossFBridge6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5700

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

/-- Elimination of every terminal alpha power from eight upward, on the true
second-layer source and physical coefficient degrees. -/
theorem native_terminal_higher_excluded
    (data : A.TerminalData B r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (degreeRows : TerminalComparisonRows (terminalCoordinates A B r))
    (j : ℕ) (level : 3≤j) (J e : K[X]) (Jn : J≠0) (en : e≠0)
    (gPow : A.secondG B=J^(2^j)) (dPow : B.den=e^(2^j)) (df : (J*e).derivative≠0) :
    False := by
  by_cases h : j=3
  · exact native_terminal_small_power_excluded data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      degreeRows j h J e Jn en gPow dPow df
  have large : 4≤j := by omega
  have fourth := native_terminal_fourth_place_rows data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J Jn gPow
  obtain ⟨C₄,cPow⟩ := native_terminal_easy_fourth data degreeRows p0 bn qn p2 q2 r2 Tn norm width
    cap primitive j large J e Jn gPow dPow fourth
  have hRoot : ∃ root : FractionRing (AlgebraicClosure K)[X],
      terminalNormalizedV A B j e C₄=root^(2^(j-4)) := by
    by_cases h4 : j=4
    · subst h4
      exact ⟨terminalNormalizedV A B 4 e C₄, by simp⟩
    · have large5 : 5≤j := by omega
      have log := native_terminal_log_place_rows data p0 bn qn p2 q2 r2 Tn norm width cap primitive
        j large5 J Jn gPow
      have logTight := native_terminal_log_tight_place_rows data p0 bn qn p2 q2 r2 Tn norm width cap primitive
        j large5 J Jn gPow
      exact native_terminal_transport_log data degreeRows p0 bn qn q2 r2 width cap
        j large5 J e Jn gPow dPow C₄ cPow log logTight
  obtain ⟨root,ratioPow⟩ := hRoot
  exact native_terminal_transport_loss_excluded data degreeRows p0 bn qn q2 r2 width cap
    j J e Jn en df gPow dPow
    (native_terminal_loss_D_6410 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow C₄ root cPow ratioPow)
    (native_terminal_loss_E_6410 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow C₄ root cPow ratioPow)
    (native_terminal_loss_F_6411 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow C₄ root cPow ratioPow)
    (native_terminal_loss_G_6412 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow C₄ root cPow ratioPow)
    (native_terminal_loss_H_6412 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow C₄ root cPow ratioPow)
    (native_terminal_loss_I_6413 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow C₄ root cPow ratioPow)
    (native_terminal_loss_j_6415 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow C₄ root cPow ratioPow)


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
