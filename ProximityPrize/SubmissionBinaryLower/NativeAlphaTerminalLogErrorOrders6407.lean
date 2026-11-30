import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrorOrders6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 450000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz (f : K[X]) (h : f≠0) : planeMap f≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem terminalLogError_orders (data : A.TerminalData B r) (z : L) :
    let d := ord z (ext (A.terminalD B))
    let g := ord z (ext (planeMap (A.secondG B)))
    let v := ord z (ext (A.terminalV B))
    let sc := ord z (ext data.S)
    let a := ord z (ext (planeMap (D.gj 2)))
    let zd := ord z (ext (planeMap B.den))
    let yd := ord z (ext (planeMap A.layer.den))
    let y := ord z (ext (A.terminalY B))
    let wp := ord z (ext (A.terminalCross B))
    ord z (ext (terminalLogErrA data))=zd+a+2*(g-3*d)+sc-2*v-y ∧
      ord z (ext (terminalLogErrB A B))=g+yd-wp := by
  have vn := data.terminalV_ne
  have sn := data.S_ne
  have yn := A.terminalY_ne B
  have lift (u : E) (un : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr un
  have eq : terminalLogErrA data=data.fourthErrA/(A.terminalV B*data.S*A.terminalY B) := by
    unfold terminalLogErrA NativeAlphaData.TerminalData.fourthErrA
    field_simp
    <;> ring
  constructor
  · have row := (data.fourth_error_orders z).1
    rw [eq,map_div₀,map_mul,map_mul,
      ord_div z (lift _ data.fourthErrA_ne) (mul_ne_zero (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn)),
      ord_mul z (mul_ne_zero (lift _ vn) (lift _ sn)) (lift _ yn),ord_mul z (lift _ vn) (lift _ sn)]
    linarith only [row]
  · unfold terminalLogErrB
    rw [map_div₀,map_mul,ord_div z
      (mul_ne_zero (lift _ (nz _ data.secondG_ne)) (lift _ (nz _ A.layer.den_ne)))
      (lift _ data.terminalCross_ne),ord_mul z (lift _ (nz _ data.secondG_ne)) (lift _ (nz _ A.layer.den_ne))]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
