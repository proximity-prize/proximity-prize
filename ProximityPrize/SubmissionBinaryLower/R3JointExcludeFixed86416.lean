import ProximityPrize.SubmissionBinaryLower.R3JointPowerCutoffRows6416
import ProximityPrize.SubmissionBinaryLower.R3JointCoordinateFloor6416
import ProximityPrize.SubmissionBinaryLower.R3JointFixed8Comparison6416
import ProximityPrize.SubmissionBinaryLower.R3HighTransportFixed8R20
import ProximityPrize.SubmissionBinaryLower.R3HighTransportFixed8R32
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem joint_exclude_fixed_8_6416
    (data : A.TerminalData B r) (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T ≠ 0) (norm : (D.f1.map planeMap).eval (planeValue s) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 433774)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (j : ℕ) (level : 4 ≤ j) (J e : K[X]) (Jn : J ≠ 0) (en : e ≠ 0)
    (gPow : A.secondG B = J ^ (2 ^ j)) (dPow : B.den = e ^ (2 ^ j))
    (df : (J*e).derivative≠0) (last : j≤19) (C₄ root : G) (cPow : C₄ ^ 4 = ext (A.terminalV B) * ext data.S * ext (A.terminalY B))
    (ratioPow : terminalNormalizedV A B j e C₄ = root ^ (2 ^ (j - 4)))
 (z : TerminalComparisonRows (terminalCoordinates A B r))
    (rd : terminalTransportLoss.Predicate17 (terminalCoordinates A B r)) (re : terminalTransportLoss.Predicate26 (terminalCoordinates A B r))
    (rf : terminalTransportLoss.Predicate28 (terminalCoordinates A B r)) (rg : terminalTransportLoss.Predicate1350 (terminalCoordinates A B r))
    (rh : terminalTransportLoss.Predicate1351 (terminalCoordinates A B r)) (ri : terminalTransportLoss.Predicate1352 (terminalCoordinates A B r))
    (a102 : PXLJointLocatorRowsStrong.Aux102 (terminalCoordinates A B r)) (a105 : PXLJointLocatorRowsStrong.Aux105 (terminalCoordinates A B r)) (a107 : PXLJointLocatorRowsStrong.Aux107 (terminalCoordinates A B r)) (a109 : PXLJointLocatorRowsStrong.Aux109 (terminalCoordinates A B r)) (price : flatWronskianJoint6412.PriceFailure (terminalCoordinates A B r)) (fixed : j=8) : False := by
  have h20 := native_terminal_high_extra_Fixed8R20 data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en gPow dPow df C₄ root cPow ratioPow fixed
  have h32 := native_terminal_high_extra_Fixed8R32 data p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en gPow dPow df C₄ root cPow ratioPow fixed
  subst j
  apply PXLJointFixed86416.exclude _ z rd re rf rg rh ri a102 a105 a107 a109 price
  · exact h20
  · exact h32
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
