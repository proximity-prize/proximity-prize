import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative B6407HighThreeProfile
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (x : K[X]) (h : x≠0) : planeMap x≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

theorem NativeAlphaData.TerminalData.resultant_order {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (x : L) :
    ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+
      ord x (ext (planeMap (D.gj 2)))+ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))+
      4*ord x (ext data.S) := by
  have en (u : E) (hn : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr hn
  let gamma := ext (planeMap (C A.gamma))
  let a := ext (planeMap (D.gj 2))
  let M := ext (planeMap Ndom)
  let source := ext (planeMap (alphaY (C A.eta) B.num B.den))
  let S := ext data.S
  have gamman := en _ (nz _ (C_ne_zero.mpr A.gamma_ne))
  have an := en _ (nz _ D.g2_ne_zero)
  have mn := en _ (nz Ndom (fun z => by
    have h := locator_degree
    rw [z,natDegree_zero] at h
    omega))
  have yn : source≠0 := en _ (nz _ (alphaY_separable B.coprime).ne_zero)
  have sn := en _ data.S_ne
  have ga : ord x gamma=0 := extended_constant_order x _
  have res : ext (planeMap D.ResY)=gamma^4*M^11*a*source*S^4 := by
    simpa only [gamma,a,M,source,S,map_mul,map_pow] using congrArg ext (data.resultant p2 q2 r2)
  have v := congrArg (ord x) res
  rw [ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn)
      (pow_ne_zero 4 sn),
    ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn,
    ord_mul x (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an,
    ord_mul x (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn),ord_pow x gamman,ord_pow x mn,
    ord_pow x sn,ga] at v
  simpa only [Nat.cast_ofNat,mul_zero,zero_add] using v

theorem terminal_resultant_lower {D : KerD45Data} (i : I) (x : L)
    (ix : x=jK (BinaryIRSProfile.domain i)) :
    ((KerD45Data.resOrdU0 (D.k i):ℕ):ℤ)≤ ord x (ext (planeMap D.ResY)) := by
  rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast (le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.pow_dvd_ResY_U0 i)

theorem terminal_leading_at_three {D : KerD45Data} (i : I) (three : D.k i=3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (x : L) (ix : x=jK (BinaryIRSProfile.domain i)) :
    ord x (ext (planeMap (D.gj 2)))=1 := by
  rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast (order_three_fibre i three primitive).2.2.2

theorem terminal_middle_at_three {D : KerD45Data} (i : I) (three : D.k i=3)
    (bn : D.gj 1≠0) (x : L) (ix : x=jK (BinaryIRSProfile.domain i)) :
    2≤ ord x (ext (planeMap (D.gj 1)))-1 := by
  have h := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D:=D) i)
  rw [three] at h
  have e : 3≤ ord x (ext (planeMap (D.gj 1))) := by
    rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
    exact_mod_cast h
  linarith only [e]

theorem terminal_middle_charge_at_two {D : KerD45Data} (i : I) (two : D.k i=2) (x : L)
    (ix : x=jK (BinaryIRSProfile.domain i)) :
    if terminalExceptional D i then 1≤ ord x (ext (planeMap (D.gj 2)))
    else ord x (ext (planeMap (D.gj 2)))=0 := by
  rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
  unfold terminalExceptional
  rw [two]
  by_cases h : (D.gj 2).eval (BinaryIRSProfile.domain i)=0
  · rw [if_pos ⟨rfl,h⟩]
    exact_mod_cast (rootMultiplicity_pos D.g2_ne_zero).mpr h
  · rw [if_neg (fun e => h e.2),rootMultiplicity_eq_zero h,Nat.cast_zero]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
