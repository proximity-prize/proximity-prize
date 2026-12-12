import ProximityPrize.SubmissionBinaryLower.R3JointPowerCap6416
import ProximityPrize.SubmissionBinaryLower.R3HigherJointYBoundStrong6416
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
set_option autoImplicit false
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem joint_power_cutoff_on_rows6416 (data : A.TerminalData B r)
    (bn : D.gj 1≠0) (qn : q≠0) (p0 : s.P0≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (j : ℕ) (last : j≤19) (a e : K[X]) (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j))
 (z : TerminalComparisonRows (terminalCoordinates A B r))
    (rd : terminalTransportLoss.Predicate17 (terminalCoordinates A B r)) (re : terminalTransportLoss.Predicate26 (terminalCoordinates A B r))
    (rf : terminalTransportLoss.Predicate28 (terminalCoordinates A B r)) (rg : terminalTransportLoss.Predicate1350 (terminalCoordinates A B r))
    (rh : terminalTransportLoss.Predicate1351 (terminalCoordinates A B r)) (ri : terminalTransportLoss.Predicate1352 (terminalCoordinates A B r))
    (cost : PXLJointLocatorRowsStrong.LocatorHighCost1 (terminalCoordinates A B r)) (a102 : PXLJointLocatorRowsStrong.Aux102 (terminalCoordinates A B r)) (a105 : PXLJointLocatorRowsStrong.Aux105 (terminalCoordinates A B r)) (a107 : PXLJointLocatorRowsStrong.Aux107 (terminalCoordinates A B r)) (a109 : PXLJointLocatorRowsStrong.Aux109 (terminalCoordinates A B r)) (price : flatWronskianJoint6412.PriceFailure (terminalCoordinates A B r))  : j≤12 := by
  apply joint_level_le_twelve6416 data bn qn p0 q2 r2 width j last a e gd ed
  exact PXLJointLocatorRowsStrong.jointYUpper6416 _ z rd re rf rg rh ri cost a102 a105 a107 a109 price
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
