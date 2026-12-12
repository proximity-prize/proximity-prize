import ProximityPrize.SubmissionBinaryLower.TerminalPowerLog6416
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalLogErrorOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalPointNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

private theorem nz_li (u : K[X]) (h : u ≠ 0) : planeMap u ≠ 0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem power_near6416 (data : A.TerminalData B r)
    (j : ℕ) (level : 4≤j) (e : K[X]) (dPow : B.den=e^(2^j))
    (C₄ : G) (cPow : C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
    (atOne : terminalNormalizedV A B j e C₄+1≠0) (x : L) (m : ℤ) :
    min (data.pointNumbers x m).logFirst (data.pointNumbers x m).logSecond ≤
      4*ord x (terminalNormalizedV A B j e C₄+1) := by
  let u := terminalNormalizedV A B j e C₄
  let g := ext (planeMap (A.secondG B))
  let d := ext (A.terminalD B)
  let k := ext A.terminalK
  let cost := ext (terminalCost s p q r)
  let v := ext (A.terminalV B)
  let f := ext data.S
  let y := ext (A.terminalY B)
  let zd := ext (planeMap B.den)
  let z := (ext (planeMap e))^(2^(j-2))
  have nz₀ (w : E) (h : w≠0) : ext w≠0 := (_root_.map_ne_zero ext).mpr h
  have Dn : d≠0 := nz₀ _ data.den_ne
  have Vn : v≠0 := nz₀ _ data.terminalV_ne
  have Sn : f≠0 := nz₀ _ data.S_ne
  have Yn : y≠0 := nz₀ _ (A.terminalY_ne B)
  have En : e≠0 := fun z => B.den_ne (by rw [dPow,z,zero_pow (by positivity)])
  have zn : z≠0 := pow_ne_zero _ (nz₀ _ (nz_li _ En))
  have cn : C₄≠0 := fun z => mul_ne_zero (mul_ne_zero Vn Sn) Yn
    (by rw [←cPow,z,zero_pow (by decide)])
  have pw : (2:ℕ)^(j-2)*4=2^j := by
    rw [←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide : 2≤4).trans level)]
  have zEq : z^4=zd := by
    unfold z zd
    rw [←pow_mul,pw,dPow,map_pow,map_pow]
  have id : (u+1)^4=ext (terminalLogErrA data)+ext (terminalLogErrB A B) := by
    have clearance : d=ext B.next*ext (A.terminalCross B) := by
      unfold d NativeAlphaData.terminalD
      rw [map_mul]
    have core := congrArg ext data.fourth_error_identity
    simp only [map_mul,map_add,map_pow] at core
    have val := terminal_normalized_fourth d v f y zd z
      (ext ((planeMap (C A.gamma))^2*planeMap (D.gj 2))) (ext (A.terminalZ B))
      g (ext (planeMap A.layer.den)) (ext B.next) (ext (A.terminalCross B)) C₄
      Vn Sn Yn (nz₀ _ B.next_ne) (nz₀ _ data.terminalCross_ne) zEq cPow clearance
      (by simpa only [v,f,y,zd,d,g,NativeAlphaData.TerminalData.fourthErrA,
          NativeAlphaData.TerminalData.fourthErrB,map_mul,map_pow,map_div₀] using core)
    simpa only [u,terminalNormalizedV,z,d,v,f,y,zd,g,terminalLogErrA,terminalLogErrB,
      map_mul,map_pow,map_div₀] using val
  have aN : terminalLogErrA data≠0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz_li _ B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (nz_li _ (C_ne_zero.mpr A.gamma_ne))) (nz_li _ D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B))
  have bN : terminalLogErrB A B≠0 :=
    div_ne_zero (mul_ne_zero (nz_li _ data.secondG_ne) (nz_li _ A.layer.den_ne)) data.terminalCross_ne
  have n : ext (terminalLogErrA data)+ext (terminalLogErrB A B)≠0 :=
    fun zero => pow_ne_zero 4 atOne (id.trans zero)
  have lim := min_le_ord_add x (nz₀ _ aN) (nz₀ _ bN) n
  rw [←id,ord_pow x atOne] at lim
  obtain ⟨e1,e2⟩ := terminalLogError_orders data x
  have e1' : ord x (ext (terminalLogErrA data))=(data.pointNumbers x m).logFirst := by
    rw [e1]
    unfold TerminalPointNumbers.logFirst NativeAlphaData.TerminalData.pointNumbers
    change _=ord x (ext (planeMap B.den))+ord x (ext (planeMap (D.gj 2)))+
      ord x (ext data.S)+2*(ord x (ext (planeMap (A.secondG B)))-
      3*ord x (ext (A.terminalD B)))-2*ord x (ext (A.terminalV B))-ord x (ext (A.terminalY B))
    ring
  rw [e1',e2] at lim
  exact lim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
