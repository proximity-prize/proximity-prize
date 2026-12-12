import ProximityPrize.SubmissionBinaryLower.JointNine226416
import ProximityPrize.SubmissionBinaryLower.JointNine216416
import ProximityPrize.SubmissionBinaryLower.R3HighTransportFixed9R21
import ProximityPrize.SubmissionBinaryLower.R3HighTransportFixed9R22
import ProximityPrize.SubmissionBinaryLower.NativeJointNineDegrees6416
import ProximityPrize.SubmissionBinaryLower.R3JointExcludeFixed56416
import ProximityPrize.SubmissionBinaryLower.R3JointExcludeFixed66416
import ProximityPrize.SubmissionBinaryLower.R3JointExcludeFixed76416
import ProximityPrize.SubmissionBinaryLower.R3JointExcludeFixed86416
import ProximityPrize.SubmissionBinaryLower.R3JointExcludeFixed106416
import ProximityPrize.SubmissionBinaryLower.R3JointExcludeFixed116416
import ProximityPrize.SubmissionBinaryLower.R3JointPowerEleven6416
import ProximityPrize.SubmissionBinaryLower.NativeJointFourTransport6416
import ProximityPrize.SubmissionBinaryLower.TransportLossCutsJoint6412
import ProximityPrize.SubmissionBinaryLower.R3HighTransportX06416
import ProximityPrize.SubmissionBinaryLower.R3HighTransportX16416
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
    (j : ℕ) (level : 3≤j) (last : j≤19) (J e : K[X]) (Jn : J≠0) (en : e≠0)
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
  have res := native_terminal_higher_rows6416 data degreeRows p0 bn qn q2 r2 width cap
    j J e Jn en df gPow dPow
    (native_terminal_high_extra_X06416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow df C₄ root cPow ratioPow)
    (native_terminal_high_extra_X16416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large J e Jn en gPow dPow df C₄ root cPow ratioPow)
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
  have cutoff := joint_power_at_most_eleven6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn en gPow dPow df last C₄ root cPow ratioPow degreeRows
    res.rd res.re res.rf res.rg res.rh res.ri res.gate res.fit res.lo res.hi res.price
  by_cases four : j=4
  · have site := native_terminal_high_extra_Four6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
      j large four J e Jn en gPow dPow df C₄ root cPow ratioPow
    exact transportLossCutsJoint6412.exclude _ degreeRows res.rd res.re res.rf res.rg res.rh res.ri
      res.gate res.fit res.lo res.hi res.price res.cost0 res.cost1 site
  have neq5 : j≠5 := joint_exclude_fixed_5_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn en gPow dPow df last C₄ root cPow ratioPow degreeRows
    res.rd res.re res.rf res.rg res.rh res.ri res.gate res.fit res.lo res.hi res.price
  have neq6 : j≠6 := joint_exclude_fixed_6_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn en gPow dPow df last C₄ root cPow ratioPow degreeRows
    res.rd res.re res.rf res.rg res.rh res.ri res.gate res.fit res.lo res.hi res.price
  have neq7 : j≠7 := joint_exclude_fixed_7_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn en gPow dPow df last C₄ root cPow ratioPow degreeRows
    res.rd res.re res.rf res.rg res.rh res.ri res.gate res.fit res.lo res.hi res.price
  have neq8 : j≠8 := joint_exclude_fixed_8_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn en gPow dPow df last C₄ root cPow ratioPow degreeRows
    res.rd res.re res.rf res.rg res.rh res.ri res.gate res.fit res.lo res.hi res.price
  have neq10 : j≠10 := joint_exclude_fixed_10_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn en gPow dPow df last C₄ root cPow ratioPow degreeRows
    res.rd res.re res.rf res.rg res.rh res.ri res.gate res.fit res.lo res.hi res.price
  have neq11 : j≠11 := joint_exclude_fixed_11_6416 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn en gPow dPow df last C₄ root cPow ratioPow degreeRows
    res.rd res.re res.rf res.rg res.rh res.ri res.gate res.fit res.lo res.hi res.price
  have nine : j=9 := by omega
  have high := native_terminal_high_extra_Fixed9R22 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j large J e Jn en gPow dPow df C₄ root cPow ratioPow nine
  have smallY : terminalCoordinates A B r 15 - 2*terminalCoordinates A B r 19 < 2048 := by
    by_contra! value
    exact JointNine226416.exclude _ degreeRows res.rd res.re res.rf res.rg res.rh res.ri
      res.gate res.fit res.lo res.hi res.price high value
  subst j
  obtain ⟨den,yd,_,dv⟩ := joint_degrees_at_nine6416 data bn qn p0 q2 r2 width J e gPow dPow smallY
  have low := native_terminal_high_extra_Fixed9R21 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    9 large J e Jn en gPow dPow df C₄ root cPow ratioPow rfl den yd dv
  have val := (native_terminal_high_degrees data bn qn p0 q2 r2 width).degree_Y
  rw [spatialDegree_algebraMap,yd] at val
  exact JointNine216416.exclude _ degreeRows res.rd res.re res.rf res.rg res.rh res.ri
    res.gate res.fit res.lo res.hi res.price low val.symm res.cost0


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
