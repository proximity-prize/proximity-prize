import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalHighDegrees6407
import ProximityPrize.SubmissionBinaryLower.R3JointLocatorFloor6416
import ProximityPrize.SubmissionBinaryLower.R3LocatorCoefficients6416
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
set_option autoImplicit false
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem joint_locator_floor_coordinates6416 (data : A.TerminalData B r)
    (bn : D.gj 1≠0) (qn : q≠0) (p0 : s.P0≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (j : ℕ) (last : j≤19) (a e : K[X]) (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j))
 :
    ((2^(j+1):ℕ):ℚ)+2*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)≤
      terminalCoordinates A B r 15-2*terminalCoordinates A B r 19 := by
  have lower := A.second_ratio_locator_floor6416 B j a e gd ed (R3Locator6416.locatorCoeff_ne (j+1) (by omega))
  have links := native_terminal_high_degrees data bn qn p0 q2 r2 width
  have g := links.degree_G
  have y := links.degree_Y
  rw [spatialDegree_algebraMap,(A.second_G_degree B bn width).2] at g
  rw [spatialDegree_algebraMap] at y
  push_cast at g y
  have l : ((2^(j+1):ℕ):ℚ)+4*(B.den.natDegree:ℚ)≤(alphaY (C A.eta) B.num B.den).natDegree := by exact_mod_cast lower
  linarith only [l,g,y]
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
