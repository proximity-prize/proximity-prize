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

theorem joint_level_le_fourteen6416 (data : A.TerminalData B r)
    (bn : D.gj 1≠0) (qn : q≠0) (p0 : s.P0≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (j : ℕ) (last : j≤19) (a e : K[X]) (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j))
    (capY : terminalCoordinates A B r 15-2*terminalCoordinates A B r 19<38881) : j≤14 := by
  have h := A.second_ratio_locator_floor6416 B j a e gd ed (R3Locator6416.locatorCoeff_ne (j+1) (by omega))
  have l := (native_terminal_high_degrees data bn qn p0 q2 r2 width).degree_Y
  rw [spatialDegree_algebraMap] at l
  have yr : (((alphaY (C A.eta) B.num B.den).natDegree:ℕ):ℚ)<38881 := by exact l.trans_lt capY
  have yn : (alphaY (C A.eta) B.num B.den).natDegree<38881 := by exact_mod_cast yr
  by_contra! fail
  have pos : (2:ℕ)^16 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  change 65536 ≤ 2^(j+1) at pos
  omega
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem joint_level_le_twelve6416 (data : A.TerminalData B r)
    (bn : D.gj 1≠0) (qn : q≠0) (p0 : s.P0≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (j : ℕ) (last : j≤19) (a e : K[X]) (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j))
    (capY : terminalCoordinates A B r 15-2*terminalCoordinates A B r 19<15765) : j≤12 := by
  have h := A.second_ratio_locator_floor6416 B j a e gd ed (R3Locator6416.locatorCoeff_ne (j+1) (by omega))
  have l := (native_terminal_high_degrees data bn qn p0 q2 r2 width).degree_Y
  rw [spatialDegree_algebraMap] at l
  have yr : (((alphaY (C A.eta) B.num B.den).natDegree:ℕ):ℚ)<15765 := by exact l.trans_lt capY
  have yn : (alphaY (C A.eta) B.num B.den).natDegree<15765 := by exact_mod_cast yr
  by_contra! fail
  have pos : (2:ℕ)^14 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
  change 16384 ≤ 2^(j+1) at pos
  omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
