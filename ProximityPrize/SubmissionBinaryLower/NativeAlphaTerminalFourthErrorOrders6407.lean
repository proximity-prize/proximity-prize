import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrors6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 45000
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

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

/-- The two local error orders before clearing the common denominator. -/
theorem TerminalData.fourth_error_orders (data : TerminalData A B r) (z : L) :
    let d := ord z (ext (A.terminalD B))
    let g := ord z (ext (planeMap (A.secondG B)))
    let v := ord z (ext (A.terminalV B))
    let sc := ord z (ext data.S)
    let a := ord z (ext (planeMap (D.gj 2)))
    let zd := ord z (ext (planeMap B.den))
    let yd := ord z (ext (planeMap A.layer.den))
    let y := ord z (ext (A.terminalY B))
    let f := ord z (ext B.next)
    ord z (ext data.fourthErrA)=zd+a+2*(g-3*d)+2*sc-v ∧
      ord z (ext data.fourthErrB)=g-d+sc+y+yd+f+v := by
  let D₀ := ext (A.terminalD B)
  let vVal := ext (A.terminalV B)
  let sVal := ext data.S
  let yVal := ext (A.terminalY B)
  let gVal := ext (planeMap (A.secondG B))
  let Z₀ := ext (A.terminalZ B)
  let zdVal := ext (planeMap B.den)
  let ydVal := ext (planeMap A.layer.den)
  let F₂ := ext B.next
  let γ := ext (planeMap (C A.gamma))
  let a := ext (planeMap (D.gj 2))
  have lift (u : E) (un : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr un
  have dn : D₀≠0 := lift _ data.den_ne
  have vn : vVal≠0 := lift _ data.terminalV_ne
  have sn : sVal≠0 := lift _ data.S_ne
  have yn : yVal≠0 := lift _ (A.terminalY_ne B)
  have gn : gVal≠0 := lift _ (nz _ data.secondG_ne)
  have zn : Z₀≠0 := lift _ data.terminalZ_ne
  have zdn : zdVal≠0 := lift _ (nz _ B.den_ne)
  have ydn : ydVal≠0 := lift _ (nz _ A.layer.den_ne)
  have fn : F₂≠0 := lift _ B.next_ne
  have γn : γ≠0 := lift _ (nz _ (C_ne_zero.mpr A.gamma_ne))
  have an : a≠0 := lift _ (nz _ D.g2_ne_zero)
  have γ0 : ord z γ=0 := extended_constant_order z _
  have ratio : Z₀=gVal/D₀^3 := by simp only [Z₀,gVal,D₀,terminalZ,map_div₀,map_pow]
  have Zord : ord z Z₀=ord z gVal-3*ord z D₀ := by
    rw [ratio,ord_div z gn (pow_ne_zero 3 dn),ord_pow z dn] <;> rfl
  have left : ext data.fourthErrA=zdVal*(γ^2*a)*Z₀^2*sVal^2/vVal := by
    simp only [TerminalData.fourthErrA,zdVal,γ,a,Z₀,sVal,vVal,map_mul,map_pow,map_div₀]
  have right : ext data.fourthErrB=(gVal/D₀)*sVal*yVal*ydVal*F₂*vVal := by
    simp only [TerminalData.fourthErrB,gVal,D₀,sVal,yVal,ydVal,F₂,vVal,map_mul,map_div₀]
  change ord z (ext data.fourthErrA)=ord z zdVal+ord z a+
      2*(ord z gVal-3*ord z D₀)+2*ord z sVal-ord z vVal ∧
    ord z (ext data.fourthErrB)=ord z gVal-ord z D₀+ord z sVal+ord z yVal+
      ord z ydVal+ord z F₂+ord z vVal
  constructor
  · let part := zdVal*(γ^2*a)
    have pn : part≠0 := mul_ne_zero zdn (mul_ne_zero (pow_ne_zero 2 γn) an)
    have partOrd : ord z part=ord z zdVal+ord z a := by
      unfold part
      rw [ord_mul z zdn (mul_ne_zero (pow_ne_zero 2 γn) an),
        ord_mul z (pow_ne_zero 2 γn) an,ord_pow z γn,γ0,mul_zero,zero_add]
    rw [left,ord_div z (mul_ne_zero (mul_ne_zero pn (pow_ne_zero 2 zn)) (pow_ne_zero 2 sn)) vn,
      ord_mul z (mul_ne_zero pn (pow_ne_zero 2 zn)) (pow_ne_zero 2 sn),
      ord_mul z pn (pow_ne_zero 2 zn),ord_pow z zn,ord_pow z sn,Zord,partOrd]
    push_cast
    ring
  · rw [right,ord_mul z (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (div_ne_zero gn dn) sn) yn) ydn) fn) vn,
      ord_mul z (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero gn dn) sn) yn) ydn) fn,
      ord_mul z (mul_ne_zero (mul_ne_zero (div_ne_zero gn dn) sn) yn) ydn,
      ord_mul z (mul_ne_zero (div_ne_zero gn dn) sn) yn,
      ord_mul z (div_ne_zero gn dn) sn,ord_div z gn dn]

end NativeAlphaData
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
