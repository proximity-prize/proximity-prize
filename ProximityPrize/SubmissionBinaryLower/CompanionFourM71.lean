import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.CompanionHaXBase72
import ProximityPrize.SubmissionBinaryLower.CompanionHaXAlt71

import ProximityPrize.SubmissionBinaryLower.CompanionHaX72
import ProximityPrize.SubmissionBinaryLower.BetaClose62
import ProximityPrize.SubmissionBinaryLower.CompanionCharge70
set_option linter.all false
set_option Elab.async false
section
open ProximityPrize.SubmissionBinaryLower.IntSum73
private def Za:Proof:=0x21e21e8602
private def Zb:Proof:=0xc112e26d45049259e107a34c4a12819d781a10cdaa110cebc43a5d0e20b40aedd3217438a25541e802c211bc88936a2923826c3646061e185630f0c8049b5150d0396fe141a62540650226840059de160f95
private def Zc:Proof:=0x964b8e61b04934e701e8b1b4129020e4220ee602b408381681e1c991020e44ae61b01617a51113986c91c58da4063b982013986d0d06eeb85019d782a4d5821007110160e93
private def Zd:Proof:=0x145e701afa6a0924c5861e85179894533010e299804220a0841594cc005a04dd13214cc044a950280b078d0444be9a9238a6600683e6400aca0844025f4d50d06e58c28086ff07800f24b806ff4160f15
private def Ze:Proof:=0xc112e26d45049259e107a0cebc0d41878615815dba642e87144aa83d00581361b2324d642104da8a48e0e5bf85069894250675e21d219b505c30f0c8049b5150d281132241a625406211bc888059de160f95
private def Zf:Proof:=0x1910299c8248d501e8bbd0381911080f93219b11299c80b03b70a24890819c92380fa1599b0170579008ce50d33611203b60a8259110096160c13
private def Zg:Proof:=0x6725c33c1209221e200f4768a10e0b1cf015813524c8295f489493bf80b040d0614210e64206782491c09ac8158768a0353252205c13590804678250d2380e22402143c160f1f888808788160f94
private def Zh:Proof:=0x1682c1190f811009781480932119122b900231080201e918170581580311856160a0d
private def Zi:Proof:=0x97018ee16379121bd129910980d321bc1737908033228962c032258c61e88a158c82525814a29030a10
private def Zj:Proof:=0x660308a15ae88443b85801a64191061148183209412c4b0301e84b1606f05c37a25258148a8e
private def Zk:Proof:=0x970183322b79089910980d320c82522903032258c61e8962c1bc1708a158ee161bd12a58148a0f
end
section ProofsCompanionSecond73
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz69 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem cop69 {D:KerD45Data} {s:KerD45Syzygy D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
 IsCoprime (A.secondG B) B.den:=by
 obtain ⟨u,v,h⟩:=B.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.secondG alphaG
 calc
  _=u*(inv*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem reduced69 (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0∨ord x (ext (planeMap q))=0:=by
 rw[extended_polynomial_order,extended_polynomial_order]
 by_contra! bad
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X] => (z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq

private theorem rootFourthCap68a73 {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^4)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^8)<8) (dn:∂ h≠0) :
  4*deg ((∂ h)^4)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have cap:deg (v^4)≤max 7 ((b-2097152-4*deg T)/4):=by
  have form:v^4=(R/T+ν)+(ν+a^8):=by
   unfold v
   rw[show (h+a^2)^4=h^4+(a^2)^4 from add_pow_char_pow _ _ 2 2,
    ←pow_mul,eq,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have nz:=pow_ne_zero 4 vn
  rw[form] at nz ⊢
  refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) nz
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ tn]]
  intro n
  have rt:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[spatialDegree_div rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=rational_derivative_spatial_degree_le v (dv ▸ dn)
 rw[dv] at bound
 rw[spatialDegree_pow vn] at cap
 rw[spatialDegree_pow dn]
 omega

private theorem rootCap67a73 {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^2)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^4)<4) (dn:∂ h≠0) :
  4*deg ((∂ h)^2)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have cap:deg (v^2)≤max 3 ((b-2097152-4*deg T)/4):=by
  have form:v^2=(R/T+ν)+(ν+a^4):=by
   unfold v
   rw[show (h+a^2)^2=h^2+(a^2)^2 from add_pow_char_pow _ _ 2 1,
    ←pow_mul,eq,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have nz:=pow_ne_zero 2 vn
  rw[form] at nz ⊢
  refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) nz
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ tn]]
  intro n
  have rt:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[spatialDegree_div rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=rational_derivative_spatial_degree_le v (dv ▸ dn)
 rw[dv] at bound
 rw[spatialDegree_pow vn] at cap
 rw[spatialDegree_pow dn]
 omega

private theorem muldeg69 (u v:K[X]):(u*v).natDegree≤u.natDegree+v.natDegree:=natDegree_mul_le
private theorem adddeg69 (u v:K[X]):(u+v).natDegree≤max u.natDegree v.natDegree:=natDegree_add_le _ _
private theorem nuSplit69 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^16)<16:=by
 obtain ⟨l,m,_,bound,_,split⟩:=native_locator_power_split 6 (by decide)
 change l.natDegree<64 at bound
 change Ndom=l+m^64 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
  have r:=muldeg69 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg69 (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=muldeg69 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(A.nu+m^16)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc
  rw[show (A.nu+m^16)^4=A.nu^4+(m^16)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^64)-P)*CharTwo.two_eq_zero (R:=K[X])
 have sm:(A.nu+m^16).natDegree<16:=by
  have dc:=natDegree_add_le l P
  rw[← form,natDegree_pow] at dc
  omega
 refine ⟨ext (planeMap m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^16=0
 ·rw[z,map_zero,map_zero]
  simp[spatialDegree]
 rw[spatialDegree_extend jK _ (show planeMap (A.nu+m^16)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem rootEighthCap69 {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^8)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^16)<16) (dn:∂ h≠0) :
  4*deg ((∂ h)^8)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have cap:deg (v^8)≤max 15 ((b-2097152-4*deg T)/4):=by
  have form:v^8=(R/T+ν)+(ν+a^16):=by
   unfold v
   rw[show (h+a^2)^8=h^8+(a^2)^8 from add_pow_char_pow _ _ 2 3,
    ←pow_mul,eq,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have nz:=pow_ne_zero 8 vn
  rw[form] at nz ⊢
  refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) nz
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ tn]]
  intro n
  have rt:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[spatialDegree_div rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=rational_derivative_spatial_degree_le v (dv ▸ dn)
 rw[dv] at bound
 rw[spatialDegree_pow vn] at cap
 rw[spatialDegree_pow dn]
 omega



inductive SecTier73 where
 | two | four | eight | full

def secSite73 (tier:SecTier73) (g z cost:ℤ):Prop:=
 match tier with
 | .two => g%2=0 ∧ z%2=0 ∧ g-g%4≤cost
 | .four => g%4=0 ∧ z%4=0 ∧ g-g%8≤cost
 | .eight => g%8=0 ∧ z%8=0 ∧ g-g%16≤cost
 | .full => g%16=0 ∧ z%16=0

/-- A separate derivative controls even orders of the second locator. -/
theorem secondWitness73 {D:KerD45Data} {s:KerD45Syzygy D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856):
 ∃ (flat:Bool) (tier:SecTier73) (cost:G),cost≠0 ∧
   deg cost≤(max B.num.natDegree B.den.natDegree:ℤ)+B.den.natDegree ∧
   ∀ x:L,let g:=ord x (ext (planeMap (A.secondG B)))
         let z:=ord x (ext (planeMap B.den))
         ((g=0∨z=0) ∧ (if flat then (g-z)%2=0 ∧ g%2=0
          else g-(g-z)%2≤ord x cost ∧ g-g%2≤ord x cost)) ∧
         (flat=true→secSite73 tier g z (ord x cost)):=by
 let U:ℤ:=max B.num.natDegree B.den.natDegree
 let xx:=ext (planeMap (A.secondG B))
 let yy:=ext (planeMap B.den)
 let ν:=ext (planeMap A.nu)
 have gn:=(A.second_G_degree B bn width).1
 have xn:xx≠0:=(_root_.map_ne_zero ext).mpr (nz69 _ gn)
 have yn:yy≠0:=(_root_.map_ne_zero ext).mpr (nz69 _ B.den_ne)
 have rel:xx+ν*yy=ext (planeMap (C A.gamma*B.num)):=by
  unfold xx yy ν NativeAlphaData.secondG alphaG
  simp only[map_add,map_mul]
  rw[add_comm (_+_),←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have red (x:L):ord x xx=0∨ord x yy=0:=reduced69 x _ _ gn B.den_ne (cop69 A B)
 have yd:deg yy=B.den.natDegree:=by
  unfold yy;rw[spatialDegree_extend jK _ (nz69 _ B.den_ne),spatialDegree_algebraMap]
 have ud:4*deg yy≤4*U:=by unfold U;omega
 have xd:xx+ν*yy=0∨4*deg (xx+ν*yy)≤4*U:=by
  rw[rel]
  by_cases z:planeMap (C A.gamma*B.num)=0
  ·left;rw[z,map_zero]
  right
  rw[spatialDegree_extend jK _ z,spatialDegree_algebraMap]
  have v:natDegree (C A.gamma*B.num)≤(C A.gamma).natDegree+B.num.natDegree:=natDegree_mul_le
  rw[natDegree_C] at v
  unfold U;omega
 by_cases h:∂ (xx*yy)=0
 case neg =>
  have q:=product_degree39 xx yy ν (4*U) yn (ext_deriv (nu_low A)) ud xd h
  refine ⟨false,.two,_,h,by unfold U at q;omega,?_⟩
  intro x
  have a:=rational_derivative_lower_order x (mul_ne_zero xn yn) h
  rw[ord_mul x xn yn] at a
  have z:0≤ord x yy:=by unfold yy;rw[extended_polynomial_order];omega
  have r:=red x
  refine ⟨⟨r,?_⟩,by simp⟩
  simp only[Bool.false_eq_true,ite_false]
  unfold xx yy at r a z ⊢
  clear * - r a z
  omega

 have td:4*deg yy≤(4*U+2097152)-2097152:=by omega
 have rd:xx+ν*yy=0∨4*deg (xx+ν*yy)≤(4*U+2097152)-2097152:=by
  simpa only[add_sub_cancel_right] using xd
 obtain ⟨w,sq⟩:=(rational_derivative_eq_zero_iff_square (xx*yy)).mp h
 let v2:=w/yy
 have eq2:xx/yy=v2^2:=by
  unfold v2
  rw[div_pow,←sq]
  field_simp
 have normal (x:L):0≤ord x yy:=by unfold yy;rw[extended_polynomial_order];omega
 have n2:v2≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[eq2,z,zero_pow (by decide)] at o
  exact o rfl
 have ord2 (x:L):ord x xx-ord x yy=2*ord x v2:=by
  rw[←ord_div x xn yn,eq2,ord_pow x n2];rfl
 by_cases dv2:∂ v2=0
 case neg =>
  have cap:=rootCap67a73 yn eq2 td rd (nu_split39 A) dv2
  have nc:=pow_ne_zero 2 dv2
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.two,(∂ v2)^2*yy^2,mul_ne_zero nc ny,?_,?_⟩
  ·rw[spatialDegree_mul nc ny,spatialDegree_pow yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord2 x
  have l:=rational_derivative_lower_order x n2 dv2
  simp only[ite_true,secSite73,true_implies,ord_mul x nc ny,ord_pow x dv2,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear * - r t z l
  omega
 obtain ⟨v4,sq4⟩:=(rational_derivative_eq_zero_iff_square v2).mp dv2
 have eq4:xx/yy=v4^4:=by rw[eq2,sq4,←pow_mul]
 have n4:v4≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[eq4,z,zero_pow (by decide)] at o
  exact o rfl
 have ord4 (x:L):ord x xx-ord x yy=4*ord x v4:=by
  rw[←ord_div x xn yn,eq4,ord_pow x n4];rfl
 by_cases dv4:∂ v4=0
 case neg =>
  have cap:=rootFourthCap68a73 yn eq4 td rd (nu_split52 A) dv4
  have nc:=pow_ne_zero 4 dv4
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.four,(∂ v4)^4*yy^2,mul_ne_zero nc ny,?_,?_⟩
  ·rw[spatialDegree_mul nc ny,spatialDegree_pow yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord4 x
  have l:=rational_derivative_lower_order x n4 dv4
  simp only[ite_true,secSite73,true_implies,ord_mul x nc ny,ord_pow x dv4,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear * - r t z l
  omega
 obtain ⟨v8,sq8⟩:=(rational_derivative_eq_zero_iff_square v4).mp dv4
 have eq8:xx/yy=v8^8:=by rw[eq4,sq8,←pow_mul]
 have n8:v8≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[eq8,z,zero_pow (by decide)] at o
  exact o rfl
 have ord8 (x:L):ord x xx-ord x yy=8*ord x v8:=by
  rw[←ord_div x xn yn,eq8,ord_pow x n8];rfl
 by_cases dv8:∂ v8=0
 case neg =>
  have cap:=rootEighthCap69 yn eq8 td rd (nuSplit69 A) dv8
  have nc:=pow_ne_zero 8 dv8
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.eight,(∂ v8)^8*yy^2,mul_ne_zero nc ny,?_,?_⟩
  ·rw[spatialDegree_mul nc ny,spatialDegree_pow yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord8 x
  have l:=rational_derivative_lower_order x n8 dv8
  simp only[ite_true,secSite73,true_implies,ord_mul x nc ny,ord_pow x dv8,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear * - r t z l
  omega
 obtain ⟨v16,sq16⟩:=(rational_derivative_eq_zero_iff_square v8).mp dv8
 have eq16:xx/yy=v16^16:=by rw[eq8,sq16,←pow_mul]
 have n16:v16≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[eq16,z,zero_pow (by decide)] at o
  exact o rfl
 refine ⟨true,.full,1,one_ne_zero,by simp[spatialDegree];omega,?_⟩
 intro x
 have t:ord x xx-ord x yy=16*ord x v16:=by
  rw[←ord_div x xn yn,eq16,ord_pow x n16];rfl
 have r:=red x
 simp only[ite_true,secSite73,true_implies]
 simp only[xx,yy] at r t ⊢
 clear * - r t
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionSecond73

section ProofsCompanionHaX73
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree73haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (A:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (Xh:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:0≤ -yr∨0≤ -2+yr)
 (b6:0≤ -1-d∨0≤ d)
 (r5:0≤ -xr+rE∨0≤ -4+xr-rE)
 (h6:0≤ -4-k+2*z∨0≤ k-2*z)
 (q9:0≤ -k-2*a∨0≤ -4+k+2*a)
 (c3:0≤ -rA∨0≤ -2+rA)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (k1:0≤ -rE∨0≤ -2+rE)
 (v1:0≤ -8-4*R∨0≤ 4+4*R)
 (j6:0≤ -4-R+T+2*zz∨0≤ R-T-2*zz)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (x9:0≤ 4-5*R+T∨0≤ -8+5*R-T)
 (y1:0≤ 8-k-2*z∨0≤ -12+k+2*z)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv28:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-6∨0≤ 4-(m-a-e+i-(2*o)))
 (plusadv34:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(2*o))-8∨0≤ 6-(m-a-e+i-(2*o)))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v)
 (base73_14:0≤ s)
 (base73_18:0≤ 1+4*R-e+π₀)
 (base73_19:0≤ 1+4*T+π₀)
 (base73_21:0≤ 2*a+2*i+4*R+m)
 (base73_28:0≤ -a+o-2*R+T+2*g-uu)
 (base73_30:0≤ -xr∨0≤ -yr)
 (base73_31:0≤ uu-zz∨0≤ -yr+uu)
 (base73_45:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (base73_52:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (base73_54:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (base73_55:0≤ -(R)+(0)∨0≤ (R)-(1))
 (base73_64:0≤ -g∨0≤ -yy)
 (b73:0≤ i-b)
 (bn73:0≤b)
 (z73:0≤1-z)
 (f273:0≤a-o+2*R-T-2*g+uu)
 (f373:0≤-a+o+yy-R+g-zz)
 (t173:0≤xr-yr∨0≤xr)
 (t473:0≤yr-uu∨0≤yr-zz)
 (q73:0≤-s∨0≤-2*s+l+o)
 (m73:0≤-l+2*i∨0≤2*m+2*i-o-2*g-l)
 (sk73:0≤-s∨0≤π₀-4*yy-4*s∨0≤2*d-o-4*T-4*s)
 (red73:0≤e-H)
 (max73:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+2*a+2*i-3*o+2*d)
 (pr73_keep:0≤5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v)
 (pr73_r71haX:0≤59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v)
 (v073:0≤v-g+yy+rA)
 (r73loA:0≤rA)
 (r73hiA:0≤2-rA)
 (r73loB:0≤rB)
 (r73hiB:0≤2-rB)
 (r73loE:0≤rE)
 (r73hiE:0≤2-rE)
 (extra122:0≤(2)-(k-2*o)∨0≤(k-2*o)-(3))
 (extra123:0≤(-4)-(R)∨0≤(R)-(-3))
 (extra124:0≤(4)-(g-yy-rA)∨0≤(g-yy-rA)-(8))
 (extra125:0≤(32)-(R-T)∨0≤(R-T)-(36))
 (extra126:0≤(-3)-(R)∨0≤(R)-(-2))
 (extra127:0≤(16)-(xr-rE)∨0≤(xr-rE)-(20))
 (extra128:0≤(20)-(xr+uu-rB)∨0≤(xr+uu-rB)-(24))
 (extra129:0≤(28)-(R-T)∨0≤(R-T)-(32))
 (extra130:0≤(0)-(a-z)∨0≤(a-z)-(2))
 (extra131:0≤(-1)-(k-4*d)∨0≤(k-4*d)-(0))
 (extra132:0≤(0)-(v)∨0≤(v)-(1))
 (extra133:0≤(8)-(xr+uu-rB)∨0≤(xr+uu-rB)-(12))
 (extra134:0≤(0)-(rB)∨0≤(rB)-(2))
 (extra135:0≤(4)-(xr+uu-rB)∨0≤(xr+uu-rB)-(8))
 (extra136:0≤(0)-(k-4*d)∨0≤(k-4*d)-(1))
 (extra137:0≤(3)-(d)∨0≤(d)-(4))
 (extra138:0≤(0)-(k-2*o)∨0≤(k-2*o)-(1))
 (extra139:0≤(0)-(H)∨0≤(H)-(1))
 (extra140:0≤(0)-(k+T)∨0≤(k+T)-(1))
 (extra141:0≤(4)-(v)∨0≤(v)-(5))
 (extra142:0≤(1)-(k-2*o)∨0≤(k-2*o)-(2))
 (extra143:0≤(-5)-(R)∨0≤(R)-(-4))
 (extra144:0≤(24)-(R-T)∨0≤(R-T)-(28))
 (extra145:0≤(-7)-(R)∨0≤(R)-(-6)):
 0≤25*k-50*s+23*a+42*d+4*o-23*z+100*i+74*yy+37*v:=by
 by_contra! bad62
 exact FastIntSum73.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (open ProximityPrize.SubmissionBinaryLower.ContextRows73 in (Yae (YF (Ym (Yu (YN (YaI XcM (Yac XW (Yc (Yb Xa (Ye Xca Xn))))) (YC (YP XaH Xct) (Yp XgU (Yc (Yb Xa Xd))))) (Yj (Yi (Yv Xcq XdO) (Yw Xb0 XaS)) (Yg (Yf (Yc (Yb Xa (Ya (Ye XP Xan) Xr))) (Yc (Yb Xa Xdp))) (Yh XeX Xcp)))) (Yt (Yo (Yn (Yk XeV X0) (Yl Xaf XeY)) (Yr (Yq Xcn (Yc (Yb Xa (Ye Xd8 XdT)))) (Ys (Yc (Yd (Yb Xa (Ya (Ye XP Xan) XdT)) (.both (Yb Xa (Ye (Ya Xfj Xal) Xr)) (Yb Xa (Ya (Ye Xhb Xal) Xr))))) (Yc (Yd XX (Yd Xhy (Yb Xa (Ya XhI Xf)))))))) (YA (Yy (Yx (Yc (Yd (Yb Xa (Ye Xed Xf)) (Yb Xa (Ya (Ya (Ye Xd7 (.mulL 8 Xf)) Xax) Xr)))) (Yc (Yb Xa (Ye Xfe XbD)))) (Yz (Yc (Yb Xa (Ya Xee XbD))) (Yc (Yb Xa (Ye (Ya Xec Xal) XbE))))) (YE (YB (Yc (Yb Xa (Ya (Ye (Ya (Ye (Ya XcQ XT) Xk) Xam) Xal) XbE))) (Yc (Yb Xa (Ye (Ya Xef Xf) XE)))) (YD XgE (Yc (Yd (Yb Xa (Ye Xb9 XD)) XdD))))))) (YX (YM (YJ (YG (Yc (Yb Xa (Ya (Ye (Ye Xi Xy) XA) Xf))) (YH XeZ (Yc (Yb Xa (Ye (Ye (Ye (Ya (Ye (Ya (Ya (Ye (Ye (Ya (Ya XgW Xe5) Xe2) Xb5) XdV) XP) Xq) (.mulL 34 Xb)) XgZ) XbO) XM) Xac))))) (YI (YK (Yc (Yb Xa (Ye (Ye (Ya (Ye (Ya (Ye (Ye (Ya (Ya XcN XF) (.mulL 3 Xz)) XT) X2) Xdi) XgY) XH) (.mulL 6 Xy)) Xg0))) (Yc (Yb Xa (Ye (Ye (Ya (Ye (Ya (Ye (Ye (Ya (.mulL 13 Xe) (.mulL 20 Xz)) (.mulL 6 Xd)) Xe3) Xe8) (.mulL 52 Xb)) Xg5) (.mulL 16 Xy)) Xdk)))) (YL XgQ (Yc (Yb Xa (Ye (Ya (Ye Xy XA) Xf) XI)))))) (YR (YQ (YO XgR (Yc (Yb Xa (Ya Xi XaJ)))) (YS (Yc (Yd (Yb Xa (.neg XD)) (Yb Xa (Ye Xu XD)))) XfX)) (YW (YT (Yc (Yd (Yb Xa (Ye Xb9 XQ)) (Yb Xa (Ya (Ye Xs Xm) XQ)))) (Yc (Yd (Yb Xa (Ye (Ya Xs Xe) XY)) (Yb Xa XbH)))) (YV (Yc (Yd (Yb Xa (Ya XcP XT)) (Yb Xa (Ye (Ye Xs Xe) XT)))) (Yc (Yd (Yb Xa (.neg XI)) (Yb Xa (Ye Xu XI)))))))) (Y4 (Y1 (YU (YY (Yc (Yd (Yb Xa (Ye (Ya (Ye Xs Xy) Xf) XI)) (Yb Xa (Ya (Ye (.neg Xy) Xf) XI)))) (Yc (Yd (Yb Xa Xca) (Yb Xa (Ye Xj Xb))))) (Y0 (Yc (Yd (Yb Xa (Ye (Ya Xy Xf) XI)) (Yb Xa (Ya (Ye (Ya Xs Xy) Xf) XI)))) (Yc (Yd (Yb Xa (Ya Xc Xg)) (Yb Xa (Ye Xu Xg)))))) (Y2 (YZ (Yc (Yd (Yb Xa (.neg XQ)) (Yb Xa (Ye Xu XQ)))) (Yc (Yd (Yb Xa (Ya XV Xam)) (Yb Xa (Ye Xl Xam))))) (Y3 (Yc (Yd (Yb Xa (Ye (Ye (Ya Xs Xo) Xx) Xb4)) (Yb Xa (Ya XJ Xb4)))) (Yc (Yd (Yb Xa (Ye (Ye (Ya XV Xo) Xx) Xb4)) (Yb Xa (Ya (Ya (Ye Xl Xo) Xx) Xb4))))))) (Y9 (Y8 (Y7 (Yc (Yd (Yb Xa (Ye (Ya Xl (.mulL 5 Xo)) Xx)) (Yb Xa (Ya (Ye XV (.mulL 5 Xo)) Xx)))) (Yc (Yd (Yb Xa (Ya (Ya XC Xe) XY)) (Yb Xa (Ye (Ye Xb8 Xe) XY))))) (Y6 (Yc (Yd (Yb Xa (Ye (Ya (Ya (Ye (Ya Xl XbO) Xan) Xm) XdU) XQ)) (Yb Xa (Ya (Ye (Ye (Ya (Ye XV XbO) Xan) Xm) XdU) XQ)))) (Yc (Yd Xdx (Yd Xch (Yd (Yb Xa (Ya (Ya (Ye (Ye Xdp Xq) Xn) Xb) Xi)) (Yb Xa (Ya Xa (Ya (Ye (Ye Xdp Xq) Xn) Xb))))))))) (Y5 (Yaa (Yc (Yd Xdx (Yd Xch (Yd (Yb Xa (Ya Xg7 XL)) (Yb Xa (Ya Xl Xg7)))))) (Yc (Yd Xdx (Yd Xch (Yd (Yb Xa (Ya Xg7 XC)) (Yb Xa (Ya XL Xg7))))))) (Yab (Yc (Yd XbS (Yd XaZ Xdz))) (Yc (Yd Xfw Xdz)))))))) (YaJ (Yas (Yak (Yah (Yad (Yc (Yb Xa (Ya Xc Xb))) (Yaf (Yc (Yb Xa (Ye (Ya (Ye (Ye (Ya XA Xf) Xy) XE) Xm) XQ))) (Yc (Yb Xa (Ye (Ya (Ye (Ye (Ya XA Xf) Xy) XE) XD) XaJ))))) (Yai (Yag Xex (Yc (Yb Xa (Ye (Ye (Ye (Ya (Ye (Ya (Ya (Ye (Ye (Ya Xb3 (.mulL 3 Xz)) XT) XdV) XP) XY) XgY) Xg4) (.mulL 2 Xy)) (.mulL 3 XM)) XA)))) (Yal Xbe (Yc (Yb Xa (Ye (Ya Xd9 Xn) XB)))))) (Yap (Yan (Yam (Yc (Yb Xa (Ye Xea XB))) (Yc (Yb Xa (Ye Xd6 Xr)))) (Yaj (Yc (Yb Xa (Ya (Ye Xeb Xal) XK))) (Yc (Yd (Yb Xa Xb9) (Yb Xa (.neg XD)))))) (Yao (Yaq (Yc (Yd (Yb Xa (Ya XK XE)) (Yb Xa (Ye (.neg XD) XK)))) (Yc (Yd Xdx (Yd Xch (Yd (Yb Xa (Ya (Ya (Ye (Ya (Ya Xr Xd) Xn) Xb) Xa) Xi)) (Yb Xa (Ya Xa (Ya (Ye (Ya (Ya Xr Xd) Xn) Xb) Xa)))))))) (Yar (Yc (Yd (Yb Xa (Ye (Ye XaU Xa9) Xd)) (Yd (Yb Xa (Ya (Ye (Ye XaU (.mulL 4 Xr)) Xag) Xn)) (Yb Xa (Ye (Ye (Ye (Ye XaU XbC) Xd) XN) Xb))))) XfJ)))) (YaA (Yax (Yau (Yat Xeu (Yc (Yd XaZ Xfx))) (Yav Xcs XW)) (Yaz (Yay Xb0 (Yc (Yb Xa (Ye (Ya Xfg Xal) XK)))) (Yaw XgE (Yc (Yd Xes (Yb Xa Xm)))))) (YaE (YaB (YaC (Yc (Yd XfD (Yb Xa (Ya XD XE)))) (Yc (Yd XX (Yb Xa (Ye (Ye (.mulL (-2) Xz) XF) Xk))))) (YaD (Yc (Yd Xem (Yb Xa (Ya (Ya (Ya (Ye XbC XN) Xk) Xal) XF)))) (Yc (Yd XX (Yd (Yb Xa (Ya (Ya XB XbO) Xay)) (Yb Xa (Ya (Ya (Ya X2 Xk) Xb6) Xay))))))) (YaG (YaF (Yc (Yb Xa (Ya Xn XM))) (Yc (Yd (Yb Xa (Ye (Ye XaU Xa9) Xd)) (Yd (Yb Xa (Ya (Ye (Ye XaU (.mulL 4 Xr)) Xag) Xn)) (Yb Xa (Ye (Ya (Ye (Ye (Ye XaU XbC) XT) XN) Xdh) X2)))))) (YaH (Yc (Yb Xa (Ye (Ye (Ye (Ya (Ye (Ya (Ye (Ye (Ya (Ya XhE Xe5) Xdj) XhC) (.mulL 7 Xg)) Xe8) (.mulL 21 Xb)) (.mulL 1 XH)) (.mulL 14 Xy)) (.mulL 6 XM)) (.mulL 7 XA)))) (Yc (Yb Xa (Ye (Ye (Ya (Ye (Ya (Ya (Ye (Ye (Ya (Ya (.mulL 59 Xe) (.mulL 42 XF)) (.mulL 15 Xz)) (.mulL 20 Xd)) (.mulL 34 Xg)) (.mulL 17 Xk)) Xe9) (.mulL 244 Xb)) (.mulL 42 XH)) (.mulL 52 Xy)) (.mulL 26 XA))))))))) (YaZ (YaP (YaO (YaL (YaK (Yc (Yb Xa (Ye (Ye (Ya XA Xf) Xy) XI))) XbL) (YaN XgQ Xcu)) (YaQ (YaM (Yc (Yb Xa (Ya Xi X4))) (Yc (Yb Xa XQ))) (YaR XgR (Yc (.lt (Ye (Ye (Ye (Ya (Ye (Ye (Ye (Ya (.mulL 25 Xe) (.mulL 50 Xz)) (.mulL 23 Xd)) (.mulL 42 Xg)) Xg3) (.mulL 23 Xq)) (.mulL 100 Xb)) (.mulL 74 Xy)) (.mulL 37 XA)) Xa))))) (YaW (YaS (YaT (Yc (Yd (Yb Xa (Ya Xi Xcd)) (Yb Xa (Ya Xcd XU)))) (Yc (Yd (Yb Xa (Ya Xs Xo)) (Yb Xa (Ya Xo Xa3))))) (YaU (Yc (Yd (Yb Xa (Ya Xl Xdr)) (Yb Xa (Ya Xdr XC)))) (Yc (Yd (Yb Xa (Ya X3 XJ)) (Yb Xa (Ya XJ (.num 36))))))) (YaY (YaV Xf2 (Yc (Yd (Yb Xa (Ya XO Xhj)) (Yb Xa (Ya Xhj Xbl))))) (YaX (Yc (Yd (Yb Xa (Ya Xbl XcS)) (Yb Xa (Ya XcS Xcb)))) (Yc (Yd (Yb Xa (Ya (.num 28) XJ)) (Yb Xa (Ya XJ X3)))))))) (Ya7 (Ya3 (Ya2 (Ya0 XeG (Yc (Yd (Yb Xa (Ya Xj XcX)) (Yb Xa (Ya XcX Xa))))) (Ya1 Xa6 (Yc (Yd (Yb Xa (Ya XC XcS)) (Yb Xa (Ya XcS Xad)))))) (Ya5 (Ya6 (Yc (Yd (Yb Xa (Ya Xa X4)) (Yb Xa (Ya X4 Xi)))) (Yc (Yd (Yb Xa (Ya Xl XcS)) (Yb Xa (Ya XcS XC))))) (Ya8 (Yc (Yd (Yb Xa (Ya Xa XcX)) (Yb Xa (Ya XcX Xc)))) (Yc (Yd (Yb Xa (Ya XU Xg)) (Yb Xa (Ya Xg Xl))))))) (Ybc (Yba (Ya9 (Yc (Yd (Yb Xa (Ya Xa Xcd)) (Yb Xa (Ya Xcd Xc)))) XdI) (Ya4 XeE (Yc (Yd (Yb Xa (Ya Xl XA)) (Yb Xa (Ya XA XaB)))))) (Ybd (Ybb (Yc (Yd (Yb Xa (Ya Xc Xcd)) (Yb Xa (Ya Xcd Xi)))) (Yc (Yd (Yb Xa (Ya (.neg XaB) Xo)) (Yb Xa (Ya Xo Xs))))) (Ybe (Yc (Yd (Yb Xa (Ya Xcb XJ)) (Yb Xa (Ya XJ (.num 28))))) (Yc (Yd (Yb Xa (Ya (.neg Xat) Xo)) (Yb Xa (Ya Xo Xas))))))))))))
  (.d 61 (.d 22 (.d 46 0x19881335081a3c2e07d41e3d60f4d1f12810e641a902c352805a3d12117207070c160e18280c9118b8e 0x8e2005a40ca7684469d038e903d29d85c03288c05f320a281629dc4a15e83c3ad008b8c) (.d 22 (.d 45 (.d 43 0x652310c1e92816ab9088093212912865079900b1290805503832158fb06097050c9048a0e 0xc90010007a4cc16a5f42202d3213344a12d0606441e4b00b133420201038644020331184b48c096158b0f) (.d 46 0x2c9090651230b8c1eada9120c3521b4c90814690e809132146913ada80b1469202da81703530580a9008a350d00052e0cdd048d250603630a0c13 (.d 43 0x78481f0a0d03d5e4224a874490380a640541e4a0b895139c81625480050ac94168de0c0a4122586815230992 0xc8560648506081ea6921112c43a18281c0413203220f1ba05c25889ca280b09624008e44a0648884b016876e0c03240212c86815f230b93))) (.d 73 (.d 45 (.d 44 0xc8584a01690c07a0fb062224220fb230084c84a11299002c3e8248fa48e3e90e1be4202e10386441e259098b10 0x1b2800804168db83d06085886284423123008a6420144a4600588c0249182472304384028405350484620c07440215283c03b118b92) (.d 46 0x2c9090b8c1eada81700052e00913234c9082da80b0d2506146913ada824ada92394692019410e0cdd04835305ada91200a9008a350d0c352186512303630a0c15 0x25c063e43d6b10881983c4b44c04e643ee168198214502c322272bd238c8900194b625a3f20d0384b860fb85c12e020650092c84c3243400e1f2bc248a97)) (.d 50 (.d 43 (.d 46 0x6501866141507a190ac941700a643202c64124c9238ca1a2543e32824650112e0c4a4204a8905d038991 0xca030cc282a0f43215a5211014c84a894c80b1282e3248e32824650112e0c194342e81cc8248990) (.d 45 (.d 21 0x3240a960124c481eb3b611025c4006b9919db12a5801633240e1a90552c123b3b42d0d4c280968880c91087d2012584340640acc93080b93 (.d 42 0x86711863070c2af8024937501e807091faa49d08839d12d807090e821e5322a49d12aaf800b161b503aaf8123aa49c16840d90a0c2880ac3139108df7100957c10d0c60c19037dc1591f8d080bf04150e17 (.d 23 0x7f0304847050c207202488e761e8b0971f8b0970e819cb320281b2d9e26b12bed640b114c50390d0a0ae0721239e64509859af0a1e26b088620b00903910d1ae9a0b8228e1500e7d2108e08191e26a168e17 (.d 52 (.d 48 0x1c321220b9340604b82484507a0c40ac030540811107c43a049322e405a0a30a16c02c3e5038034c44b92381940a6c1128134422a9008974340f81a00cc46245010b18 (.d 75 0x6722580324b848a9021676092463a1e891547e24541925db86024550e80fecc83cf12f2ec702c578f03848ac3059d9238183c28067322969fc4a20d101848a82b20d1008b3b434477d09bc7b42220d1010d19 (.d 75 0x35321002592e082ab020c4e02486f841e846511f84650190497618046510e80b7b32027d80ba10b60b0f59b03823290c0c4e123826ac25826ad2292211128d89a16872d80ac6fb900862710d0b1270996b87088765d010e19 0x20b8029707e4082a0491861e87e8fc3f0646ec300fd0e80b9906b4bc820161e70383f8605448e0844b043228e589429406104158a9008548686e426a82110a9010a99))) 0x185504822fc3058b50e26b60924a501e898147e117c1901704c83f5c1a00db4445b7c0b10b3c0e05d52da6b648e1f2d0a1eeb44a078b1006154024d6d0d176102b1488153e994227bac168d17)))) (.d 46 (.d 21 0xc90292c0248c481e99db1203520a80d73219db0f92c00b012d110cc90392c12399da1703530a00c91083e90089610d00c815a66d080097100c13 (.d 42 0x86711863070c2af8024937501e807091faa49d12039d12d807090e821e5322a49d0faaf800b0c2880ad61b503aaf8123aa49c17040d90a03139108df7100957c10d0c60c19037dc15bc429080bf04150e17 (.d 23 0x7b28561087861adb0248de903d1e1c47eb7268908439020f0e21d05214c8b72687dadb00b0f382076b6c48eb7260b81031100b592225a1a02e3d94804d6d90d07c12140d950545d0c056421c190d97 0x11a856140d31379009220e01e820647ede19120a4202e08190e82144c8de400b1ddf40ede4123b78605cde190f88404280a070c86de4040e81108b484026f210d04084441c24150da64b239f80acd18))) (.d 75 0x320ac4b61ea2e21103e896012990275038e10160c842629a87c1910318782d070c1e61e0b80fb228b8e (.d 75 (.d 21 0xccb8106824901907ae6430880b04c83e4703a1a482c393b09982b43e070903041a48e85961683cf0960f3d01027dc1e083500820d43414500aa16585c0f3d228d14 (.d 52 (.d 54 (.d 57 0x1fc061730c06907a2e51f97242216f048b943a01532017c0e3e80b0bd42607306098c0a5c81683d06c0f00a81f87282b020b90645c8170b14 (.d 57 0x7e1c85cc301a41e8b947e5c90883c4122e50e8054c80dd038fa02c2f50981cc182e10297205a0f41b03c02a8a9020b90645c8170b13 (.d 57 (.d 23 0x7c00b882a86010409219883d20a91f94d8844bf241241521d00f132013081c92e02c041201184f0182a712c10448e53602d0b701b0432054767072020a21404d02010486882a06453602e054f228c99 0x7c00b8b1943002d024886507a58c91f9b7c422912904963243a027132022040e72d80b005a4023fc70184c189602d1239b7c05a23f01b077d02a624c1c802d442b0dd02005a43458c8191b7c05c1307228d19) (.d 51 (.d 55 0x2e06c1f88602c02486603d1f847e5208442881b8fc21d0104c80b08045a00b0452130ec4187f48142c12394802d0ba8661d80540b110bdf2040584343f00c8a40170b97 (.d 23 0x1170f8c090c05b61e98111f900d0897fa1c98110e80af32069625a1fc0b07a41b30d506042c1b8ef61691200b817e0ade91013021021810190ef6170697228c15 0x2a30f88a90c02c21e91511f85a508947e1c91510e808b3204a2259af40b086c1b269506040c1b83021684480b83d60aa1b10122a10211501903021704a3228c15)) 0x3f0cc4a4302a03d2511fa50844300724a21d0113205881cc802c3f213181060f48152805a250360c00a860809a24084a0324a0170a94)))) (.d 87 0x15e2b80cc302bc248b287a0651fa754220c81a07d43a0641b008cc830f039a902c38509921c3e191030af48e6de1683240815f0d0190646de170b15 (.d 53 (.d 40 (.d 56 0x4c0ac7a181f87a250e1bd0881c3512c3a168301e2580e6422c0e96058b10f83e060bc7e940b41f011e2041e0645384c1f228995 (.d 57 0x1912e07fae1e990550890acc1aa15990e80c8106100730180b3332016570390acc0b109cb0f80d7b1190cf20aa9c22168ad71008ad7104900721c841a10d083401429c22170e14 (.d 57 0x19008e921c851c1e9209088ba41a97490e82b30600413202da158b900b09410f8ba10311440aa0101680141b000d102010170c11 (.d 57 (.d 60 (.d 51 (.d 23 0x1f780561d78448a09c049049c81e91f748fc38f58662217218322a90e920180f0900c07203c9264142e1282bb60058d7b802ea09c24701d781c09fc815c566843e9a47209282710d110b80c801ec4b8885c204071e01a8e98 (.d 48 0xd28007103d4248341e9891f8e6198c50c1890e9081e2901c817320c40bbd40b0e103bd5239a6181ea2b9a70fba5049a7121eb0d18819311020800aca18 0x148905064c849161e8a8fca4081618150e940f0f07206643903b2058dc4aca470a0b9915c38606609450899868cc9e66501e0ac898)) 0x190ccc927990491507a94844640acc83c1907202990c103990162543e6491c94168c857324023286894170992) (.d 60 0x21e308a16a170604 Za)) (.d 55 0x41b0e1b8d311d04041a890e890619028d03080a88168c1c070cb817080e (.d 78 0x308a27216a170604 (.d 47 (.d 76 (.d 65 (.d 48 0x379122800e54002b12a210941aa809644a43a9ba081f820b440bc2502c9404e27c261bc0c099c2422a0d46d02094804e3c34e3828009320a95 (.d 101 (.d 102 (.d 103 0x4a064717039200c20806f97004a43a3a662438b80ac12888474c8ce67d06631f217811305804a47e3a644e2dc30414869400314c80b360d022709948686948605071720200950c0c97 0x292e1cf03909a0ca73c8918000ae6d22525785e4c4059859088572590ae442358818c012801926413c0ce13112cc010d30002816607a711808263228b95) (.d 104 0x234103914c440567099466140e284821790160c3220e10180a1a20504964d040791 0x105000f00e4a70924101622c0ac14990098ae12868409039e21984a4a029a0218c1e84a885284489422529d238a78692842212a592e5040a95)) 0x69039cac1c82d5311cac0ad705020b910980d81e8059320e49122278178b900b0fc128016b0c88582700612e02d41c02f912822a328fc10d1f80141cad2c970d040c16)) (.d 65 (.d 23 0x141c1141cacc249b8208150e92d001662b9f912115012580b0151f9a9128741e8741b1a00ac0d322cd23a41061670d159089100b8a15 0x10c1c12b072ab4249a408210d0e8df40055a2baaa4487dd0128a02c10d1f99e44a1141e82306c4080ac0d4c8ab523a7041855b0d0924221980b8b15) 0x30221ca20a17b2cb060606)) 0x8d021b41c89531129120b504019322510084b119b40ae401783c1e99d032602608d091290f8941c1b52c84b0c88d0d11814128170a15) (.d 51 (.d 60 0x217a1e3010603 (.d 60 0x3cc064cdd81c879844215d81b03cc43a00792e03cc47e507100b8ec02bdba81e08c78665678172b3c422820904015d896256d090d10c7c567912812e4c875dd0d3aee050d34f0101e64300577228d18 0x21ea1e0602)) (.d 60 0x21e217b010603 (.d 60 0xa259160e48944a3fc2f3001e00a9909502b0c0370280b03081512422182010841e9120b86040c0c2210c10d0c00a08dc040d43300b228a95 0x21ea1e0602)))))))))) (.d 23 0x1902e198612c248983d1947e7a844650e9920c01cc84581d2c0b0f61f3202a3d0b52c1425a4732408320c87a170993 0x332e047f0c3bf6248d541e88fd1fa8ef0884e20b88fd0e986b060143321bf503bbf60b207b0f8191031d4c0a887416ab8e1409c5013bf72391f90208350d08fc190835008874170c18)) 0xca1c0c90c15e1247e07a3223f6f10895e0563e86a064360193211481d2c02c642131e90f864818af48e6282d15e2b99081057c3432032314170a96))) 0x6511879e218041a09241950f479e11fb976611000ccb84c2c056068532126a6074ec282c679d84c6f010f8358606041a48e71690b43cf01a04c2c4b0985c0479e081008350d0f3c03202d540271690b82617228d99)) 0xca0c2187af884405320ba073202c4a87d5c168644b0cc1eae0b83322898c))))) (.d 45 (.d 43 0x19101897058c8249501ea510899101250168c8158113225112b200b0c92397103a59098650d0330a19104a51080a12 (.d 44 (.d 52 0x7029824981e8710901a1f088d063e1683323f12a80b210e961619238d232f012903a9030d008d0d2f01af080816 (.d 21 0x320a990493007ade845bc1681a646f44a6405815100142c3248e7681c29008ca1a0cc287a8400a158991 0x780566e0922703d1410e212844b905a02a642e51288c058094400742c1b9238500d06140e092010dd0d03785016c1607a10012158a94)) (.d 74 (.d 52 Zb (.d 21 Zc Zd)) (.d 74 0x2503be8249d81e9902524908a48168213224912be80b0c9113e923832158c9009f50d0970a0330598108096160a12 (.d 74 (.d 52 (.d 23 0x8830181970c2aa82485d21e80832e032d130883011c6e168137321c6f12b4ee0b01e7098659022aa92393ed0e8baf0895f40b832d1f8cd30495550095550d08601a0c7f038c17 (.d 75 0x1610963dbc12429b01e8156614080582e0bea964c1d81680be264307644a87f005801251082d62041ede48e2ac88740585228d892110a16404142c8043dbd0d055903420b940e29c884c00e92e0d97 (.d 75 (.d 48 (.d 30 0x39e07800e7c30395e849045281e8135012c26a002e1508a5950ebc1680df9990d557c4a666e8160358b108409981072bd48e338021d026a1228dcaf0c02cd74041c3ba010e1dd0d067000d0842440e05d0209002d52e0e98 0xada03c3a9a412410a181e812b1c4b0958e02e13813965387a01680d762643312044a655180580c3791083595e041d4d248e300b08740958f228d8640300b4764041c9f8804393f10d060160341fa3040e0610c82400c812e0f97) (.d 21 0x6b081680f3c861795809245ef03d1ccbf0182b5c054de32060079e22602931321f1e8895bf7602c0f3c2045e56123832c88741042c8ae67f21103cf11f906e480810428965e562012f2b10d00a280d09d2440e1c9d209011f92e0e99 0x4e20b814586189c09234843d141f0186270564228600a2a2602ab321f83895ce802c145204627123828a87411348a9f221105151f911780811309662720131390d173e0b4a1840e1e1609012d2e0c99)) 0x370c1e4a990490eef61e80ce9850357482e169ca594957816811ec991255e44ad5020160442e2585a72810953248e474621d0442f2292da48443db04041ed820112a650d08e8c0d0c6c240e44af213005e12e0e97))) (.d 21 0xa40a758248f807a4c103a2c4220792ca2c05a0493222c44a7580b0e2420029111d648e1230a05a4023ad0d02844214a0a81e094050158b14 0x2900ad1cc02490ae03d118940e7d4c8719ea10880db259290205a031c990a409129ec08162efc82b009296d1cc1238fa983404d74440a408048e610d034660f0f17c28036c1285691098d96)) (.d 52 Zb (.d 21 Zc Zd))))))) (.d 46 (.d 43 0x322030c8248a80f45c40e02264251129900580cc281902b4a10806491c64412322022501712c84c1943494224097058a92 (.d 44 (.d 53 0xe0518248c0f4406aa207290401990fc4a50164d080c91c843a0e212f0106830785c1a010d0d2e890bc061a4616160896 (.d 21 0x320a8c8248c01e8ed0380a1600d321bd128c80b0330a2b1080c9239bc17029008650d379120151000a158a11 0x780566e0922703d1410e0c281c0e85802a642e51288c0581bc288c2101b9238500d50905c092010dd0d38489016c1604a20012158a94)) (.d 74 (.d 53 Ze (.d 21 Zf Zg)) (.d 74 0x642b3e8248ec0f40940e04264249129f405825c28792103e9238c81289205c192011f50d2488900cc1619222096160a92 (.d 74 (.d 53 (.d 23 0x7b7850dade09208ff03d126b01a8805481c084d4c87a14a25492280b00848918026c4b86d6f24724d610e8c1a20b8cc7402e372b2011b5bd0d2a9f48900fb6c16372b2090113d100e94 (.d 75 0x4e2591982483481e88881a96ab0382451081513225c9129b580b02230a00c91191992391110e804f2281e30208a70114b8170ac90088cd0d3a811206660b82230484272c8c17 (.d 75 (.d 30 0x39e07800e7c30395e849045281e867000d4842440e06b162101bf3321aaaf894ccdd02c005aa5c026a0258e57a91c670043a04d42450813302059ae8086e5785c1c3ba010e1dd0d2875e89026a002e05d02090a8452c8e98 0xada03c3a9a412410a181e860160351fa3040e061bc88406bb1321989022532a8c02c006409700958e258ea692471805843a04ac79141acaf0205a3b2021b0c805c1c9f8804393f10d270f42240958e02e0610c824270272c8f97) 0x4e258b282481e01e85481a8da30381ad1080c13217291291a80b011f0a0029118b29238a910e804f2282fb020347010c981704990085950d23c11203f60b81530484a72c8c17))) (.d 21 0xc91111f82489a01e8ca10381911080b93215211291f80b0258251cf90811f923828b0a02590115201703e90088fd0d2a411203520a8191028c13 0x324286404902a1eabc8700bc0e0066404b128320587089412a10321238e180070c04578355c21720d05664434c1a24032160a93)) (.d 53 Ze (.d 21 Zf Zg))))))) (.d 75 0x33019901683304009322b8171900b03322832258650792912be1088eb038c9098330110c1e8a0f (.d 75 (.d 87 0x33018c8248c81683304009321f0171900b0642b8c9238330792912b19088650d0eb038c909833010da1e8a11 (.d 54 (.d 44 0x7d80cc8169f608014c8ae0b8c80b0660f3ec044a895f108aae0732426320b0861e898e (.d 21 0x3e8151770921900b4064160072642ce05c5780585dd2381920f20644a9a88442ee2b85de1a14240e28a84c5601e8b90 (.d 42 0xfa4081f42486405a032160074c859c1715e02c0fb0c07d0541f52387d44c1f40ac1941e40d12a6a4220fa2b83ec34285038e14262b01e8b14 (.d 52 (.d 40 (.d 60 (.d 55 0x4410a0b481ba82e302c60a021b120c543a384990110151c3450d181e078f (.d 51 (.d 56 (.d 53 0x1e25989060c11fb001691014009320690f9900b01f228c10c179010c01c0b9049813195a1e1d90e8882b88c1ab01020890d2510888c1b0a81e8a17 0x2602b49a0c2e4248d68fc9405a1183500d3200887c9602c242182350104a0e045412482632341e04a8745c8ae5ca47481020b9868de4221a4330fc1e8a97) (.d 53 (.d 65 (.d 23 0x53f206c900c8209ba7647e009892e0c82805003689321ba7644c0706510053f202c374ed0c26f02404271190091c1a02e9bc081e1ba7643add3b102064144344462d038b0c986604dc01e8f14 0x5a9d239d5502085a9c248ff811f9026416807412e206641400c01320ff811310264171eb400b00c932287fc10c2cfd9011308100832480ba5eb61e201e50e80c9225881321a9ff0102130810d0efc1038dd2a1b01c301e8e19) (.d 65 (.d 23 0x1a0f005630d424c6295c00490c35091f940ffe05c52b8048e03bac2640e7180208005e29710d46f02c01a0f24500d0792c821a3696c675c741239f93a13061a850c132f028740341e0961a28fc351a28fd0f852b808680543086c0c452a500399641e9098 (.d 78 0x70962b8380951f8120b43102e0a8280053202e8256505c1901601d228c89653e09c08c36135068540f02e43a054570121a8640c80ac340ca190bd010a97 0x1e258940700690f85e4041880b8440500093203047e08c1b06402c01f228c84b29f02725044816a1e07643a0882b82306a190190224340c90c89a41a0b9048b17)) (.d 57 0x1970523870290e3f243a16874a82445d05001e664178c1cbb390b82e182c03624500112c8d578440724461d2a5015ec1e0f098742198ae098c35000819045d86800143203604b09081e8c98 (.d 57 0x81ca02d405080b880b1202142440f110e8857206a4868219878d (.d 57 (.d 78 0x308a16a272170604 (.d 23 0x6a012386a0024904a11f99f281c88ec01403e312d8eca027082510c363d00b067cb22874590681bc9322c2a1288316121104a1319375e1e30bd90e867ca259039c1a8570c1b07c610d11a990f903b12829bf00b8e18 0x1e258940703212c8024c8110140640649f0272504481900b007c8a2690685e4040c90c83047e16a1e07643a0882b82306a08c1b0224340690f82e4a21880b8b17)) 0x40ae0a102ca02420984907261a5098689))))) 0xf4361a1070b3a1248d51f86420900b4b83c50d405d3234202e3d902c094860601010e720111240e12898c6001e1008159008aeb3a91c4a10216761a3c54223208704a01e8b98)) 0xc81b321278c82495e19981039291280932128171900b321008c9048c81b8642b8c9238650d251088c80aca81e8a12)) (.d 60 0x308a16a1e2170604 Za)) (.d 23 0x3205d2d23a58491947e039907a17258160cc30648107b129920c1943a960a0f508990151944c4581c4c1e8992 0x66093e9239f41246447e0c836017320cf0b91302c19218097029db81067c4a5de0c0640b8c8874fa0501920233d089a90546444c392071061e8a96)) 0x52df0d82d87024870bc23f0079e4c81472683c423ec0b192c8a1c08b3d48a0fbca8242d8712380115a5c0042b4401c2f00a822cf501101c2434407094221167a12c16c390d01125a0722cf402b0c6c8804448b41e8f96)))) (.d 21 0x324a037784900c92d88340b412c40a07d2080125321a920b8d1602c1068151bbd2381f483c92f44ab3c2110c4e2b86ef8686c140e313a1319201e8c93 (.d 42 0x6444c321020e10921f5040094c8534171c202c0c90c04b400385238e102b0c81b14d44aa69088708ae1c30d14c40e44d098640542f41e8b14 (.d 57 0x1480c8c2487a08014c84a0b8c80b0ca002348e32056281b050392544a94844462b88e1a2640e3284c541e8992 (.d 57 0x281c9184919410029909417190160f4004691c640ac50362544a94844462b88e1a3040e3284c541e8991 (.d 57 (.d 60 (.d 56 0x21816aad0921990c198408035320cc44ca280b1324126f9002ad48e10d1f90202b08c1b1ab07267912bc242255a2b956c3410d299a440e6ac1e0890704441e8b17 (.d 51 (.d 48 (.d 23 0x451298008a430735542481845c46429bc0b810a4cc8008a110930ec02c5f4b2181cd5548e00451131538102b271a41b001594b85f4b31285ca38662a7022b8e6aac34be96512114ccc0e3fc59280011447e0a5141e8f17 0x2c9001da0921280b8084c82512899002c4a0180c8072769238c802b1281b12844a10a198ed0ae3b50d2504483b1038340780501e8b13) (.d 23 0x1e9123e82487f0c1760adf11f815322e40b9f9022ed28be80b0f41c2721cbe923adc180fd13153038321e8f5129f50d1f129aed282721e2ed279f42b8a18 (.d 78 0xf056290c8c8490dc4a0a8fc03322984e1406450964640b0c838028723291d5a18078170e40e36890330d02a5313c1a190f0322b8996 0x27834290c8c8490dc4a0a8fc03322984e1406450964640b0c838028723291c0e18078170e40e0f057b9120661a054a6190f0322b8996))) 0xc8393209202990941719016324006491c640ac64332544a94844642b8ca1a3040e320f0541e8990)) (.d 60 0x21e217216b088604 Za)) (.d 53 (.d 56 (.d 55 0x1f6031906e4b054fb04006643205a3205897062242e3ec04258949508992531840e320d42a1e8990 (.d 76 (.d 60 (.d 48 0x1a25b0204288782e054c1132304c014c8600b4c80b0c21806c8a90831ac18232022544a94844c1298b8391806a600e0541e8995 (.d 59 0x321d992044b092190f0651328430258ae03990c816a58160cc30648312d238f6256f4224b8686529916070c82b328fc7e1e8995 (.d 59 0xc876648112c24866060c87832899421812c5701cc8640b52c0b06618324189691c33010f6256f4224b8686529916070c82b328fc7e1e8997 (.d 59 0x1a43ef4811902494e06180787a898341c19057024c8680b5900b0f61850c18c891ca70108c3b4e42264868c129972072502b608fca81e8997 (.d 105 (.d 65 (.d 40 (.d 106 0x2898902103010d440b430c060c2882205421d903c24223809034878e (.d 78 0x39ef0908040d4ac190100424c800352e080406429692829a702bc6ac140402432a0590421a309c560c1e041c442a69c1c98d5c341f1d0694244b21da8208d13 (.d 103 (.d 58 0x20e0e871035320e0200d4c822b13804b2e0e20323094a022b19c5d20b227015e120501c486521b0408ae2457b8782e984d5541c984a1a029c1a710964538208b96 (.d 58 0x20e0e8710353a460200d4c822b13804b2e0e20323094a022b19c5d20b227015e120501c486521b0408ae2457b8782e984d5541c984a1a029c1a71096411c208b96 (.d 58 0x7981c2f4353a460200d4c864713804b2e05e8323094a064719c5d20b2aa815e120500bd8650ff04191e2436d8782e984d3461c984a1a029c1a2f496420e1d0b96 (.d 107 (.d 108 0x103616350f090d098a1c0c1928169c0b080adc14070c93040a1d101e2908921c8f0d192c92208813 0x569842544c158490113203212c0549e142182810211884c158ae3820723c0ac329145407a1586b0510403280825070942113200b02b868944ba02a500a0360a98) 0x819c5238a2610d6184841c0a60102c20a030d078a)))) 0xf3d13041a40401d132045d0ce874d0883cf0701e7902041a4a0157c16953102c300c0ac2a348a20d01402a3096079f0c01b58761b0b038aa54260cb21c841a43438e92e80194b81f6c1e8d17))) 0xf0312902190248b81c895131290f9901400932250169900b04b0c1cb061912395c0a8941c0601e3790884a1d8cf010c0348a81e8a15) (.d 65 0x141c1440864248b872291303860322b80cc85e169902c150c1d41865238dc3e38208287895088cc3415298e4041e0ac547e2a1e8917 0x220a1cb063010604)) 0xcc0c64248cc004a180c8ae03321902c33061948e4b12a5422330d190d22f038c82b2a1e8910))))) (.d 60 0x640ad484083901c819402291130cb098017321c485a0640b05243032d0603906e391010cbc4aca70880cc400c929a0f8780641a8a40701381e8b15 Za)) 0x13a002510220e1250748e2522613104098056064c82502d4b00b04a860bb4183984c20e2b9bc895bc42241e1a129299ac81c2506a250381f81e8a96)) (.d 51 (.d 60 (.d 78 0x216b08a172270604 (.d 23 0x1aa192107d6d44021828802481799f0660049a12e099624410335ff41c186bf202e2e10380ac66bfec323dadf81e0cc1f841a0193d7118b840e0721828801b1aef8c4b2cd7fd11200344c4c80c14410d3141ba09c182881238cd7fd0640878e90f9117 0x4170c04182041c06191078283421c925944488138419078c)) (.d 60 0x216b08a1e2170604 Za)) (.d 23 0x11d119c464b261501c86b04329ff9040d6007001d5320faa02b3f200b03f20960fc92298724189d44170cd202e38bd129c5e448020921180d40e2d42198d600641101008d15 (.d 47 (.d 78 0x41724b220e430c8a0810708138417860c405c2834419078c 0x41724b220e430c8a0810708138417860c141a8890419078c) 0x1f9008c030103f02483fa2585010c8be5040a001c0099320be40ad3d80b14fd0283fb22aeda1794001700fd1084040b940112a8011203f12381f90d18910386ee198a0019017c1e8c18)))) 0x6492801914325c9c24886f8ae7a610400d14c829921a9f6602c0c881501924b65c9d2394c9438823c0ac80a86c3ec12ca8004223ec01c8b93c344cdd0f9b6740e6ab90983220642e981e8d17)))))))) 0xca0c3205a029915c17190160cc8a1983c9512be2110c8962e81c861e898c)))))))) (.d 41 (.d 22 (.d 43 0x9019a0e40521828901042b141e18305038789 (.d 46 0x4b0529a8382544800a646a0148368202505c1901604b058f68186441e12a1f064158a8d 0x4a172510709508803322bc148370404b128640b0f7030c907832158a0b)) (.d 22 (.d 43 0x901860c341c80a430512020856283c5038789 0x6c181291fa4c41c0950c0024c8ba01484a43a1cd04006c8c1900b094408129130cf40c2b907864422142158b10) (.d 43 0x9019a0e0c1480a4901042b141e18305038789 (.d 46 (.d 75 0xc8961282e3d70703e8281b41012a24005322880a40cc8a190160950f83e82c4940c1f60f064158a8f (.d 75 0x2490391582e5ffc1c0b912c09928115a2400f4c8fb40a417322809a2017202c45687c5c90582e60219ec0c22183c168158b91 0xc8961282e3d70700c8281b41012a24005322880a40cc8a190160950f83e82c4940c1f60f064158a8f)) (.d 75 0x322589512b43070330506d0412908805323e814833228c80b0941703305925030fb07864158a0f (.d 75 (.d 21 0x32426251129f0c1c096258084104a1088044c889814825c8a3200b09405c0c80a825c0439703089c1e0c8158b10 (.d 72 0xc9098650c12912b9707032258110425108809323e8148c80ac33229900b19102128170c824033011b3030fb07864158a13 (.d 57 0x3280c2544a8de0e032258368204a42200a64578148199143202c1282e0330584b0e44940c2be0f064158a90 (.d 57 0x961c89512b43070322586d0412908805323e814833228c80b094170330583301157030fb07864158a10 (.d 57 0x64898194301923f0f512aa483825896320391e908806991900520c8158c90e84b9149602c322040f41703282ca940e25a0f0fb018a94 (.d 45 (.d 48 0x7d28173129bd072e41cab5041721800b322e42425814ae40ac3f10173091730d2e416ae5010a5030790783c158a12 0x8fc05284410883b64301db113108844a44d907134007227c30180ec4c883402400644b892180ac76c47e1147228451896a0f00b0ed8408422018106843441a1282182404446903076c4a65bd9098d18) (.d 44 0x7d80c951290e0e32426f884405322b82e1905864058c8169f6023ec0c1983c5d03898e 0x6a500b94302e48fc5c913246e0e05c8961310b0029322fa8290b902b2e494c1732280362017202c5c88102e50602e60204fc0c1a983c37f038b94))))))) 0x330609512a17070322580904129088053225814833228c80b09417033058c10309707832158a0f)))))) (.d 52 (.d 22 (.d 46 0x328248cc4a03664191281190b84b02c8ca100681e95e0a5194480662312b038a8c 0x194122560701b321190b84b02c0d03d2bc14a328448cc4a32250033118a8b) (.d 22 (.d 40 (.d 44 (.d 84 0x42a06160921890d0909190891080902980b101e830c8506201485050c14080f 0x42a06160921890d0909190891080902980b101e830c8506201485051014080f) (.d 45 0xa12e0ade814056f50d00fcb322ae270883cb5111525712a003f0815bd00b2c100148069310093981e805f1119525616893992809399048e10 (.d 46 0x14591300a2d0c1e0a817014590e80911322cb710800d912100855119e0a912014591f8f5e00b038630602cf616094010483863230475907878e1280eac90f8ab01070e13 0x3a92e01cbfa2205fe3434018319910d795088e3d2029001c0c402ff180586ec3e1687da4e1f031b241417f8c0a06ec3e17031b22500341a41e0636483018d91048f91))) (.d 45 (.d 43 0x11281034204e9048074c88e50880244040d1281807a4d80b0dec181361589141440c1694a052137230b0f 0x110780d323dd089ad12a09002300b1ad0808d06003119ac16811282001488d23086158a0e) (.d 56 (.d 46 0x2a5c8247609130760a1808540505718900ae310e81732645dd64220420908b78f05370d02e55e802c0da582c18910388ce21a07ee05a571889c76081c0beea0e2711418221c94023392d8d96 (.d 44 0x5d0392e0c2543e02991f1088642c0407a4a0b8c80b1282d32052328283323098d (.d 43 0x1f50600650c01f52312a520136d0e809d322de10886330900c91301a81e92a41700c91f9b3c0b12a51389530d12a41693881482b61601911083212804aa1595c9048c16 0x6644c00cd0c0562c8c43fd20116543a020d3237ee42200892d80064b803301e90ff05c01991fa6ef02c43fd13873fc2421ff0d10ff05a5570149520400158b06011e4a0163e158d16))) (.d 46 0x14c40678e1f03a30c03a287406ecc8ea562404d92110278301d144c3b6a0941640b075d82c1d147e298a0e20810537048405014a0ea542e0e89230c93 0x322090c641c1f48740353214b2110fa07012a81c6400b041a1f46b05c1060b43e91f8066230644a014591828b060b90)))) (.d 46 (.d 53 (.d 23 (.d 86 0x3a70acca9987c6259008b33a26036dcc84b000d4599d1f8305a201b2f412c2ce8749d730391b72041a4c85c4b000582ccf0c004903d5a1902e06409086933120d93 0x227541c940df0f8d43640218ed51301556cc8358181a863b547e060b1100d97241283f050e8e1a8c0e2fe41020a42b85c358180b031dac3000e9d2e21e5d02e00a7921099660ac290af120f14) (.d 75 0x3c11321de10f8d7c10082d51070137f2301461320ae681a8c11112003c11f85ae305160910e968c1038dcc10106e600b825a5228c110171f0e00b001e10c019b911825a42580281210abe9098e16 (.d 75 (.d 86 0x1a66c564a48443e2d06880403e4d0702e98e590251ecc8240400d4991111201b0304b2404043a5434781c624130106c0c0170360648a4c8880b87e0e00b0099d6230177d40c03e219080a43d100f94 (.d 30 0x73c0f3555f0f8e1dd008452907027132c81bf3320ce001a9b95f12026a02599c010ea1091039348f0109a800b826a1229b95e17168800b0039f0d8039f0c0358b10802d52e08133000e57a2b02e81048e17 0xada03ccc4810f8e4fc40210a1907030de4b206bb1320c02c06a6c3211202563896601610e9fa3040e47e87010958e02e0958f229b0c805c556e80b0056d4360c37910803204b81acaf000ea690ac0c219048f16)) 0x3c11321de10f8d7c10082d51070137f2301461320ae681a8c11112003c11f80f9b05160910e968c1038dcc10106e600b825a5228c110171f0e00b001e10c019b911825a42580281210abe9098e16))) (.d 43 0x194064b0f99412641480cc84b123e4202f038207a4a171902c65098c8566501090e (.d 77 (.d 44 (.d 75 0x37a1f0fa06a4c8820426160fa21c09602c8fc0a400d32131a2455c4205dc1348001e83224526305c2a90ac190258b90 (.d 75 (.d 86 0x1bd0f86406a031040418583210e0960ac898148034c84dd1226e4204b0268d407a4dc17028856191098b0f (.d 23 0xc901869040ea163181480932129122500ba5026a481e928170861582900815100c9011290f8a0f (.d 21 0xbbc281f40352e61040a030b07d04380bb856276814801e9909fb4480e30174b402681f412c73e07a07d24527ec170cf10ac17182a24320208ad0f8c93 0x330a10701aa059040ff61620e10e00642b2aa814800532217512057a0bb02026841c259ff41e841d22a17417105a158b8c0acf110100950f8c13))) 0x570585c0d46f43e1202c1710e12c058f805201a6432d123ac8408a09a1884b0f41e862914cb05c1142b133060a91)) (.d 75 0xf0258d743e0b10091c05201d320d74483a90029e4200701e83c48a35c170f002c11615805c46088160b0f (.d 75 (.d 88 Zh (.d 88 (.d 21 0x39d054ae243e0c820114e907009c9918f244831d207558108039d82c3840b0c7902e09610102589646d64180322420e10258c90 0x1ce8562d690f85784020c790700584c8073b22a6e4448063d03873a06a555908056bc160d162c26e405c2b5c0ac0fa40410692c840dc18057921051409639d10e0d14) (.d 50 (.d 86 0xb1105928111fa3ca10fb158100a82d82b066601a01cd1321f4d10e96fe11212810192b38108094090c0267a1e802c52216fe0170336a2c085f815805890106749098c56121002c4258ec58160e16 (.d 42 (.d 21 0xe9a2688e8152d850f97c10081121a01653202250eab611208e81921610804750c0d580a818a1e8a0322ab60170cee2c0a0e158a03010a9f0985f1210a022586ac160c16 0x2701a9bd8152ac10f9be10084e10e0159321f800aefa1121bd8192041080ded0c22c90204421e87e122afa0170b922c087c1587e10111390986f92107e02587e0160c16) (.d 21 0x1c9110dcf92ca4f091f912e900926a00a801c82b0a60f070178132039702694c5902b21311202225119a7e108114a931363b01518e99038dcf922b213017078d22c190981a88a550c8d2290e0dcf8258e17 0x144721580e1e9211e4de11f935ff10e0b9341008ad2e02b096533070182c932084549012115200af1add112057cdb0c2131610802c7412d93542c1510b4150388454922b1add017020f8e2c18d6e81a8af9b41902a23110884548259017))) (.d 86 0xc02b12a1f320520299095122f2004a420090f49417004580b8560484c2e16098d (.d 65 (.d 23 0x6d51029a490fa5ecc0b964e10081dbf058ca441a017c132105c112047e414809eb0a16b0c2b0082d2e105c0170ca440b1f29103994890e964e02080930160e12 (.d 30 0x72d4b646f387c41b41e91e6a0109ac06a40860784d610e01416641021c366da38910ed02683340291021c303cf715809ad229b68c2e15c34041d6b81c09ac2584d6017600e0820e5090872bc160d97 0xbf12e1ad7187cbb4d07a3eac201149e01a949e087007e6cc818e461b5eea3122f44c135131305257904560527922af7510b8b98e4045364e0705278258a4f005d3df008231c881e055ba160e95)) (.d 65 (.d 51 (.d 42 0x280cf0547e1f101a0a8381c42066412198f890f4203e180c2b1094c785c085814158280834a07a2673020894 (.d 21 0xed40a9e691f9041029e390e087d070191108d702580e932081a19bca11209450587090c98e10803202b1349048d7122bca01705dc2c1e501a8d712c8321282c78150e10190c17 0x1c092e0d7b111f9704400ae239e10e04e57707004f311087e5502580754132011d6e19afb4f1120891010581e5890c8f1d61080537b02b09ad690487e55122afb4f01701eeb22c17da781a87e5512c8537b1281146201503cb10191017)) (.d 21 0x3212db10a21f0af040223c183840101a016f264200843a841889041a00aa13c21001900ac18060cc313922a10602e1ffb8b0737c82431392c9f59213028a484189c12d6718208d95 0x4b0056e410f86420106cc1c034990e41120962002704202580cc259229c802e11f8b03e48242592c91321303248412c12d128208b92)) (.d 23 (.d 30 0x188a2216b38743e9471c05d19ab1008319d25b18bda068093c2990528310d9cde9a242941803c62f68874528310c13954056161fe87a737a60b818bda2c0c52582b00e254401c28090821494160f94 0x3a10987f3247e6c7af0fa19ac02e51a31008aa550521fcc91301248cc829b970d9b3bbc4803c4f1007d6243a0fe650c0b31f8ac3f9901e9b3bb85c003a01a875ec056018752d848924845372c0f0f15) (.d 30 0x1fd2110b99fe50f8ac9a00ba849f9009845a90102e81d320e79650db99fe5121cf2c80f0576392d8e79650c1d60142b0b73a01e82b26922b99fe41702b2682c177fe615ab2680269368082087b6612102b26825810522161016 0x2d909a47530f89c800b95c39008c1d414812ad2d8157732114030db86031213eb10e228040f1395a2b116d01e8272122b86021709f581a87f1215960212c804b7100500921027202585286160e16)))))))) (.d 88 Zh (.d 88 0xbd07025a3f254c3e1908046a41480c834013cc80fa87550b12025a266b642004b8600c90586405854285c03205812c158af20c03248419012c31b038b95 (.d 21 0x2182a6f21f2981480c990de4488a2004d9080400f44b48a6f02e12c2c08a0ac31c182584b07e160a8f 0x2181a90c43865d0faac0523240ac0b4c8a8d121fa400ed1080f887a2ad22aa305c2262c07e856235060ab09601e160b11)))))) (.d 86 0x3e8ac8ca1f41a269908047b41c06a642bd0e8af0d06a44895e10511038fa8206a05c2bc16065118a8f (.d 44 0x3e902aa150fa0d02689610090510701653215e10e8af01a14351233590836a5039b59041434170af00b00331183e91087d02b06d6160c12 (.d 30 0x1bee96d0bbdc3e331f84d15cd5008c80e8380b3fcc8221521d088541a03ff786cc793c48b8a2a1007fef0c14c7381c3ff703c63c9c2e088540b019000b0159544203c2a4219c4e2b0e94 0x66132543e7d134550700a643203c32870650d9f2244a4202e81cfb001f02e0c86a190b0642b0990)))))) (.d 23 (.d 72 0x26838330c1bc2e3243a03990641a0c817190907a8448b03a581637c4a64810c909898e (.d 75 0xd31110a4fb0d0283507184b017309610e80c2132184b01a0219122173e80b8028d118e521038320d22b33540b184b1128219128097cb090539c258219101149f4240e675098e14 (.d 75 (.d 78 0x48e311834e9221a002f26c30007dbc9080179351f8d946a82e36aff743a0274c8990030edd100d946a83436a7a202e15d8480f401793531a24b1784e1b28d502c3651aa89426c73928000383a5c0575fe4441a749012028be29049195 (.d 55 (.d 48 0xb3120650d0df0fa590e8073212c1a1f40b87c1e82703a2c271f40b0b218065090321b8c8240c9098a10 0x3d040610d01b0c0f4180351f8b90321d0e80932069020f41a1280b835318f501815072500b0f512861090f50107a1b8c02415d098a15) (.d 86 0x8af070d5f43481590f95f78ac805900384843a0465321c240687bc00b8051cb845ed0397f209c70900b08a886e5df7049abe090357d280d11 (.d 54 (.d 87 0xc45710c344a87c202b19a003943a02990721a178170287a0b0d85027110161906e9282484240990 (.d 57 0x1d1c4402d06d869004b10f9232c2006f04043a03d58990de0801a0021c25c4c78602e0fd660f45b835019778a04e0b7068ae6f040058145001b8b706839331c04125a0da1203ada1280f93 (.d 57 0x11053190f08c34008830c14a4f43e30b441c804114b8f57990e80c2b4c8005ad2d9e8d28689d1c40b884c907a0c84a1b2875609c185a22ba1ae502c011051f83b5186e5d1fd04a1e110902b0d5280f15 (.d 57 (.d 51 (.d 21 0xd0151004301c887c669001a621d0144c88008102981a00c20e31802e1930cc1a02706844b0d0c8a7d00588011f911e032f4072980824801318b94 0x3402b3b2180f10f9488012843a042647610203c0d01441c94017152198b912c5cc8ac80163b11f9c380d3e072fb2093b1318a93) 0xa4848524342521f1ea199908013643a0126426c1a18005c3607a368363b0272100583206e49209290240a90) 0x8209c3d22b8cd4302450f821400ab50e80f4c8cd1020898680150726c02e1ee1b20f0724140b19a47e16c1ba0f404fe1060f48ac669318b14)))) (.d 87 0xa107094869bc43e3405646900378874104c8096233781a2e405cb740e590573780b13f0ddae4124a048251280a91 (.d 57 0xa75318053b0c1846d0f882002b2ed41001b3910e80af932006f9210d48e1a184080b80525101040101824b027082002b8a4b80b00a751f8bc661b904001ca62010482fd61b02629280e15 (.d 57 0x3d31801f0c224d0f8f1c2b3d81002a810e80f13200292115221a26700b9e381c99150387f8270f1c2b90300b003d1f973e1baaa90484f21b00a1280c14 (.d 57 (.d 21 0x310280c442c710f8560ac1410731c43a0813202dc466381a23602e2750d15740e2480a8db0ae6380b13a0901621b978412611280b13 (.d 53 0x4e98c13c305ba1f2582b20a8004e408032641910e84e8fca102e3d2112a303905056960ae54e030b70703d0d4a987245a0907a1b0a94 0x14871290f990566440004990141a9001754422a081d300ad905706c8a5780c69070344b3207220824541b0992)) (.d 21 0x10212e00d6912100a0ed0c1868f10f8141d9318aeb4b0019aac90e80c2b932054a80240c34781a18c6900b82a5410d08e6c90385977a258d00701c85977b22a292600b0141d91f8333381b9297eb01180d9d0603c5940a85ff81281017 (.d 48 0x1e259d84e12c3e9a8000332180170d87a0a0d8920ad8c3907c8a32059361809837394045683137120991 0x16450f945dc0c1cb70c0e5b43a20082b019048407393204014b6396d131143060a05d08905b82b2d8225965e0722d8322ad8202c450d128e5b47e28130721bec04ce1306125c02e2905280d17)))))))))) 0x4b031318bb02b4340258190c06f0ad41204b0311f97e04905cc3b2790e80bb574c80320212117e049068026b030597b42302e00311d2e07f845c0e0079af1006a7c60961a9f1922b27f6102c5f81251285609d4a026b215090cb4cbc185d8158241117))) (.d 72 0x33118970c12c2427c171910e81d320c81a2590219101b69089bd039900b27d129912812107191010c9098a11 (.d 75 0x3afc04442c964850d00cca8fc287ffa7f017241ecd443a049132932001c5844b8483d9a81a0265fae82e1164905029bde72442255e57650383bd06748a840e0180b03bd0670967ffa7f112892519e4a02776e610700672644b6132fd7501164b24209007b8fa5109316 (.d 75 (.d 54 (.d 42 (.d 45 0x375603154f43417208600dfe258a93209593043a05b89902af01b164c034172044c1bfc05c12cd091228207172005406ff91515480b12f9204593044a21389401c99072c9802d2666404553c1202139108d98 0xb9048e90d0c10c06225bc0172990e8093208c1b14c1a298168e909189061801506322b600b3010212912917018a90718131979011d024251088a17) (.d 57 0x3dc4b62c0911110b0f434146613106c4989663310173198843a068513206eecc06633101a169d607211d400b846834240c6610386c49c8acf7a80b0519805463311128c0b04a031159070c0b040a0a3310ca161e09001961108f18 (.d 57 0xf9625b162b54b22c27286835f21310499d04b1d16e05c745b8874049e9320e8b70341e52a8720cf7b05c034d91009170a1211f1040e12674915079580b06be402a1d16e44a0733094007f2d0706725a0606be4432584e412041f8d028f98 (.d 57 (.d 45 (.d 51 (.d 48 0x3be86c392913186e4082c7c258e4a47e76ed0e8149cc810e41987b88680589210b1f02e4d99038036c401c950c0b1f48adfcc0b28974127fcf1285f54a0420a18215d072c1d8168d16 0x1eaa017001c24b8093a8868ca949088592f44b2292047e4524087404cb13207d0920e0dac006c2be3f80c935092f043be20711490430577940c02c97b229d21d0163b4d44120dd1089412751282292020428c26072127501208a481130f98) 0x13036359000790cc418966421d02132058838640681f017411038c084441c8ac80161f104a508940ac06640394a0168a92) (.d 55 0x65130c9020330d06425a541712d0e809320641a251088330911d038651f8330c065229f40b2541692d018a9070c50f9901c8961b864240a16 (.d 87 0xf14d07004569210413000b93585f0d0104c025921e081724a42d0e809efd3207f24c1b121e081a05448100921e0912852dc3090e2a9c2b80681d1f80340f0c0104c1229e23540b00681d130085dd118863ae1b9c6dc128a6b0bc24092ac1011018 (.d 78 0x308a172272168604 (.d 50 0x1f0175164080d886833e2599902e29443a0249904301b00c2010ec41c664844a501914a23f14a43000c90833f22a2501633205a36980c1b1091800394544a21b01200f9038b98 (.d 49 (.d 56 0x904a671020be10d09922b84c41c3e1d0e80653200051017d41a000900a4d507024f091c98270e751f899d0c17d40b131016b9581893250193241c9c150397c0241339130c17 0x84096244902043243410c82b835002e74390e803e4c828301a0d1241c46d11225cc09c23d91f8244c300211228c1c02c11b41c1d3806204ba1b87240723c4d0388640901225130d16) (.d 51 (.d 56 (.d 53 0x1a258890d0882b869128c11f809320110998113231048a907301021781c8c10c08c1b01b229900b2981695f019d90e8c01c251089102408c1a8a17 (.d 21 0x81b8240d40c02a122250113208b0cca844c8b209151072a0810b60722a2180db22990058bc05a3fe031310e8700e1284223823f0da258a95 0x1300ac4606a0310000844a01932069066481131b04121f9072404084981c8904301732292c02c480168c9c061290e84a0706f1088d647e172258b15)) 0x701b2c44480310d017c320611280c0ae0113202a0661de0b8a8c122ac1c04c8721792c82b48a3200b29409c0bc1907c43a0ac2586fc041f11f81809026c1e8b17) 0x2e848c00620ba1a4281713f0cc024c849036249048948949202c6002d321000640dd54422170480d81e8a90))))))) (.d 47 (.d 45 (.d 48 0x25b058cd24b2013510243405e4c5016839843a01b13208f907207301a044648407b20b87be06022d81e824202c2d591291b24a019d906007606c2079040d13 0x399020941010ac81836c0178d55130dcd0e80dd32026e0b84641c803c1a07b1210f350989e01e8d551f93e80b06ab0c0ac9129ec12801f70615190884781b0c15) (.d 55 0x1104161a605ea0b950e9434505a584940b1037242610d9424078d (.d 56 (.d 51 (.d 53 0x308fc5c1c88a1a174b28c0bc55071da1d014c822848461aa52116005a1a87c601c3ba0431426a8058610c0ba0c1186c44120c1130996 0x261b0b81c8b92ca30178a9070c90e8093201e1a9051fa51089f0168250f87c1c3b902189099900b0c10c0b90606619981130a14) 0x512e1d3c81c80d210d1d3c92c86da817855e907079b90e80459320b8b81b879b91f92c810890da01681ee10f843681c34e090200d21280bc5e198d4800b05e910c1d3c9060d4801b01a40240bd21130e17) (.d 53 (.d 50 0x6f060b81c8550d14d2c8241aa30179710e80932189099291f83c1c015070481684a0bb2502138172380b0770c0550908c1b0a8240ec190a16 (.d 78 0x83d10724964417a04e1070105c30c8832405c2820306078c 0x222410724964417a04e1070105c41e861910642820306078c)) (.d 86 0x46ce0b22bd41c834d4868a0aa4b24354a08763801789f5887404fb4c80050a5c1c97d1f8e4be0e0358e48408acc3508acd12015b505c587907ad36482e13bb42b0ee82830115986c1a6a0483c289280e96 0x988c20e1da7d41c96db909641288d44ca23a802f00073d0e8181b6990124df426404baa3f1b83a01c00139c908403d306a403d32240807a60b848b2896d37bfa05c0132e25c02511b0c0ad0178302def406c56b2005622df91281096))))) (.d 51 (.d 78 0x92e0da40f467843402a25003fe1993400b934043a02226418481c93400d125a4043110171891093bdc13800448acb9016268112988084c0040961c103633c0240c95 (.d 50 (.d 55 0x381b805060190d1f10209a198310f8f90e809320481c83108a69010440b81909021070f91f9c00b07d0c1c1098f81919901830240a15 0x611f1398300f4349b2041341b03c87c9b43a02a6431c1c83c8451c4041541703d090288389b47e8c0161370c19684c9b06415037078240a95) (.d 48 (.d 65 0x3112080f424341433102088874c060103413010405c2424804e071f01914402c044b10240891 (.d 65 (.d 21 0x89628688150815485e3808509103210722864322901614108814824078f (.d 49 0x1a5c44348188bc2b8689dcb4482af720e503b10e93b960c004604b6503b0340f15d010348605c54d7c24ef5b84e006ac1c809bc940062648a5c8701601898258a3721041a4040a5e1584800359320e96 (.d 53 0x1607a7901819c85e0641b1c24a6049320e106af43010c802e4302719e072791120a2c8ae100b29a43e740208a2896d81060b12 0x112805581e80210d00190c0f080ac75a17935018829225a2710880393213510e076b0100080b87791280311f84c81c80112d8293228a900b07781709c01a8a09098040240031130c18))) 0x30630121ca208604)) (.d 86 0x234158f6a4bc0fc21a11390c0ebd814f6a42244e21d01113219a48304a4072357e020d301b099083813c40e7b5030625b020417914b7a02c0fc20100312e041712c89c47e1f80482271130c98 0x7482e2e3c978203f0d04c7e182d4740a62408444c7d0e80b42641c0fc1839080e475b50105518360f9b41c3031158907c1829c2a040aa302c405080403112e0680a25131f47e203e1204c7d130d97)))) (.d 45 (.d 48 0x4a198ea85e0c225bf405a5010e8124c8568180a00684f30108602e0691003c4180c32297c02ca691298440e081070344a00681b0b13 0x9606c73a178708969401819043a041323104223201a0d4c040c80b91f86664106070c8ac800b25044aa71038ec41c4b1040b12) (.d 50 (.d 65 (.d 56 0xe198486084341213181b080e1043a4204201a0c8088424802d1020880c9002c320340240891 0x1a2e4d1100224e7c300dc1d550d000bef74b82b598481b3834ba405c39472e10e809018b4c806cf331070b05c2406625ceea50385b1c61404011273c190e0d2e90700224e791080a1f9948a35791d80b0287e6402e19bd2a52800a1f9909639472e11f86e0eaa090017f6ab119317) (.d 65 0x12836064343284d281712a1d014c8320bc5d010ba0c4a05a2e0e494151f0163186694844c0208aa0e2547e1812019090994 0x30630121ca208604)) 0x188480c4344b20825017094874024c8320322b8153200bc7c06c4a2111291f9280b432432622071f00b190814d38661520e060240a94)))))))) (.d 86 0x15e97072d90d335982e6b5343a088a990d6a61a02582236213422981081c15e10998f3816093a86ccd6689508d92818f520e1e4640c72d8120ee482b0d92 (.d 42 (.d 45 0x49d3412142c28600d3ac258ee21a023eff943a0981e99029f65108fbfe434142c2054036c2908f56ad08a529da077c5a405a1a75805c0d3ad22963da816003f386cf8b488947fc89280b2bda0e041ec4b62858489874e282b0f97 (.d 21 0x280a83c860078967202e1410e80899078408140340f015078899284222e2070510110484c07c8a64016033019288945441c0a206140168a95 0x280ac510c00a259c8170a10e80932141020501a0a0150a113251088b903829011190980b229900b01f01929128a907029030a0168a15)) (.d 57 0x11820714a0150a509881d789630982e0eed0e8064990dc540a0eec34014a0b852886486b4228ad600123d0183af91464f02c176436184d1289389401274840996061c2e1c8c96 (.d 57 0x8c10394a01514a131075e25984c170eed0e80c9322d230287761a014a0b8a510ca1ad089f4b001c2e1c875f22993c0b0bb21b184d12927128049d2120f90309f32c8c16 (.d 57 (.d 45 (.d 48 (.d 30 0x1cf03c0073e180039f0d8dcaf0c009a8096102660019c010e80df999143af05a19c003409a800b89a478080d62c4205d02092109103813509145a2002c005aa5c3555f12870ee94009c4cb208a520e0e57a2b0e97 0x15b4078015b50d8d864030025638960d657800601610e80d762644e1e805a180580d0256380b88fd0e02030de4420610c8247e8c103812b1e45155ba02c00640970cc481128727e250030de4b20850c8383a9a42b0f96) (.d 21 0xb9f00a817704300fee301843b989600ed92e04e2043a034513202ee047e03e801a045564bcb3c990885dc04086677818101d440e10ee72291e8602c26f71289548844a26f71280837207234e390702ee044c26f702b0f17 0xfc9296c22fde82e1e377c4b00d54b2e01956b99082ef182b0c30a836511cb908804d5b90840d8f4a27ca492070f1bbf229b2b520594472e05aa2397225276221280979dc0e4688a441c1b4df65926f06c2b1094)) (.d 55 0xa10305a259f0170c90e809320c8168641a25108851000a01b8e10385b229900b03c1b129129681c90f018a9070a12 (.d 87 0x322b9285c03320c86e9508994002f0392c4a65048ac1c322b090b (.d 21 0x310078ae361700cc8141b8502a81088a40029038543e3712814a02d048941c1e2b090f (.d 53 (.d 56 (.d 65 (.d 48 0x282b3d27850963c208a43a281680cc82b0714408141a8543095088a07075038548a640b12c4a3d281187233018b86029130916 0x140e079278644b1e08214874501680a641541c508103c0ac52184a422148fce903866453202c3689479281183916c062898c1c180996) (.d 65 (.d 48 0x218600c8360962589680004cc82f60e191020328614d422190382350484b914e102c536251910984b0e47082b19263298208a93 0x50700a258543a281680cc82b071440829130543095088547e390482c8a640b0dc4a3d09828721e0ac386038208914) (.d 76 (.d 47 (.d 48 0x24028c10208709010e2b99c4124610e90e05a0193219a0981ed0708c06a4601c1b24222310c02309608d2291802c37912a7406044c1c8f040610f0d001440461318b18 (.d 102 (.d 109 (.d 58 0x4a1d0a9070602402c179bd319291f9290ea5016809320310d2e50498d0186425886368df0c25108865229900b0302bb79021a61c8941c310330a17 (.d 58 0x4a1d0a90706024076179bd319291f9290ea5016809320310d29b04943018642583c368df0c25108865229900b0302bb79021a61c8941c310330a17 (.d 58 0x112a43e31088384ac80ad0282631b3c47e367887451401680b52640ccc0ac19988242ed701851144b0bb0074205086095e9088511645288a02c677881d02810210c40390ccc4a00a280e001392e0d97 (.d 103 0x8338848105e298c816861a3412280c21d146d0c30484422b9204087220e10330791 0x13888986499070332c4b0d9e0ce13880e0ba810f9a5702d170640e313882425b30181db03a00964b8313815813890c31a72110665c8a332c058627128060e0391388408035899027100acd96)))) 0x34b827b783857d4368b94a630b8ec7e171d8745bc016807a664007e0ac17338242f500ac5d304b177a44a172986117910885d32452e9802c2e3c830b9490205d3039007e4a017350e02c6e330d97) 0xcc062a838c10380a64320cc3205632259924f25060948443322990162544a320e4c900898f)) (.d 48 0x21860322040641b0968247082b026640fa258bd83832070a6a110650c14c81c3ec8a7081629b1295e0bc8987225a030c9318a93 0x281c142041405a3c824290e87815814c81912c55070a2260a47e94844290c0e2070cc8a640586d128f02f230722d80c1c180995)) 0x12c158c8966493cde1700e641fc1cde8446509a42070cc8a96058df12992500c8729613064208990))) (.d 76 (.d 47 (.d 78 0x26f2e03ca1d0f81ded82405a9141c0508ed3102f1db0496a45017046a450e8044b12da0923a27002d413201e50e1a8badf92c8530e00b80aabd00814c39228715ee0b05d8e8178820062600a0291f8284770c80ef6d0d07c5361e814c38259018 (.d 65 (.d 50 (.d 48 0x1bc1804824007320ba2b8c4190df0e81a1c2242721e20989020962b0630c07c0ba25120df1f9830390c17b2a260f81c87a1e8250d0a15 0x430c095071b10f811321902b983278a10e81c1c0f00ac84191902b109021170185e0b8a11fb4303870181b1089d21c98300982208a15) 0x181801cc812c570950f8258745d870a884e04c0ac4b864258ac258320e00baec89012c7e1160704817823130964b22843d099018a94) (.d 65 (.d 51 0x52e1c862b8e11000e300b8e2929836819b741048e281c0e7c0add2e2b012d3238a1120e291f84081e9bd4271c601c9ae8209ccd0f80a9280c13 0x961999127864259bc1712c0adbc16979048fd0700d320c909b790886522a580b191008641ca40209bd0f8a11) (.d 110 (.d 109 (.d 111 (.d 112 (.d 113 0x6424150710c82401e15c2a4a40544b0383783813815430242040a2370541c0338720a4172dc36815914024b66742f578261c58248107a0ca1a009008a97 (.d 114 0x2012100493205602407092902001701003782001681c22583850c01592d85063707083904da1c822e0b9ab43681450101c322870930a91217af98261ca70493341e82b10d0959008c18 0x321f0c24412022b88720c32c1bd8270a4710e211b892c881720da2058c17a04c241260f450d0794)) 0x321f0c2449648240a4708ae1865837b04e14c021c0237081720da2058c17a04c241260f450d0794) (.d 48 0x1901800532064240962b894378642b06827064370c81c8640b991120d03692c17a58261f50493c1e8330d0a11 0x6487c09321903962422320563237172070cc181905c60180c84b0807a32915900b0ca011949e64824612e8992)) 0x2183700e132206108a0610f8792259ba03685180b921300040107079322abc00b11b00ac7801c83001b0a43011079098c10) (.d 109 (.d 115 (.d 111 (.d 116 0xc0b9b0240062b870171d90e870169f827078398ec1aaa03a048378d3090192c8ec0b22c178cc2600921009118d90d06100830368a15 0x1c8270640b8962b8962b0c9021f43a12d0009637007320c92c88b038181eaa637b850f8c80aca0f) (.d 51 (.d 48 0x301207a22ba448836a09cb0490908180c34239a05e20b8872419870f 0x329418908b201632072300c032398c02d19096100f4640ae521f024c8198306522864172e40e6494465278992) 0x12c0ac962b8962b12d0e8641c0d0270c437991120641a80932258208fa198640b2390732100311038651f8c8370a12)) (.d 50 (.d 51 (.d 48 0x1bc0608911201a070879048960ae3790ea2409c6210210c05e0193204802a1890c0de47e1f00b8ca8663e01c8c40642582b07a07a270368b14 (.d 117 (.d 118 0xd009b772e89101c09240b92203b02c41e89110004890c80bf3236ed1209113112522b849c3a89380ad2552892481c80071011010392522b08ca180c14 0xd2242bc064a0568304990573043a34974c01901264118e6c01d8c11f8c2181a42280838e21ca3207320ac878001a0b8994) (.d 119 0x692e8c01c0463a8c82b8983b8c10e84c1ea982700932369120940acc11f87a0b827228bb2891a1c919038c82b02625882178a14 0x643a8fa1dcc84084821115e2b8c88747a4ba32032019320648607d02c320159911f83205c644482620e0c81c97881c578acd4a00058180a95))) 0xa6199e1120781c120398c82b9790ea3027161020281a80932258208281b0590c1291f9900af1103b21000b0190c82b2e9070a14) 0x2100ab6889056d07006fc7309b82b84d087546209c182832060b0c84720f401a4c809604109a11f80088841d502b1bf207022d000c1c96415243e13b0560c1c0b8c95)) 0x46e3f4b604a09a8371f06ab843e2cd52aa2591e750c82b1f06ab90e87c1aae07022a5ace0b82de1e4c847c1aae112013a360cc84911ba81c81c886506c2cd52ab22ab0ca4502c2bef1e5048011f75cb8290ec9f2c9c51e0c0da0e017142b0eb1f184021f06ab91f9316))))) (.d 51 (.d 48 0x10d0080871020da2bb85f120c8019a3780acd700b818732038d0716b104b85f0faa1103835d22996417835c259e3c1c8d701b20da2b385e180c13 0xd130c84b064082894cd912056021447e049901507070301e02b53824d90f9c2071948a2505cce1cb201601c30220e0d0178995) 0x42c331284c46f08904a01712c015a5040a0309900f10704a2196c485e1bc05cde10f9f620713ec8a9600584db0109f44b1c40720940d84a01c0b94)) 0x1902b6493c32259282e014c82a83929089904c3040e19914c80b12a25324a0320e43301898f)) 0x49c063e82b8508965c90f80a4c80c01ba6c02b5c90e2e4422891001e040e143228b906a2241b09a0720c1060d241c3e82b0b12))))) (.d 47 (.d 21 0x3f12103e01501e93101f91f8ee81701f90e80913222221784140a8b421c80f50c9dd108907f06045e25845f2290500b01281b0ee9128fc12806330408f1030fa12c8c16 (.d 49 0x1b2d819c300552127586221e1a00d0ac5090e80acc831b010c682b31a1c9c1c1c0cd1f90f43e6710989686c16b2829c4106340b03344ca0d038b15 (.d 53 (.d 56 (.d 50 (.d 45 0x1c005c01a0c300ed32421fbf824055e68204def42226f782d0fdfd0d006820c804214c88e2b02f2097a0ac88dd0e40fb409601a0a3f00d050e84a7b0f40fb448a26f7a252d85d28006e58843ed002c2af1659005652e0e98 (.d 48 0x280ac510c02904251088a0190501a80932028178a01680a258e1038a01c0a10e94b0200b22929128a907119099900b00b2c8b8180a15 0xa178510c02904251088a0190501c00932038180a01681e258e1038511f8510e9410201f228780acd9128a907119099900b01f010a15)) (.d 65 (.d 48 0x102ebb402f0a632105381202a84be54160805390d003799029e02b3e3c3914a306000197059287a16144105511294ee9401540603e4e5904e5090c93 (.d 59 0x8fc3b20d0178a418108d98600bba3f15ab0702ee8988340ac0bba1301ab3201770563520720bba0c02ef0c02ee874545c0e46ce2520d128236684417702c11965900c92e0c96 (.d 59 0x8fc3b20d0178a418108d98600bba3f15ab0702ee8988340ac0bba1301ab32017705623287202be0c02ef0c02ee87466540e46ce2520d128236684417702c11965900c92e0c96 (.d 59 0x6c34b8c2f7470201a12095c485aa3f2b50716a8990a8ac16613037320cf05695c2233c3b16b0c16a8751640e4ae25445280c18182c82c33e5901b2e0a97 (.d 45 0x33102134178f3d02076c240826180e05071d1a2b01900b817b320a8c0acc1c1c9a2c1683b70d11c103a25312a135282a79088f3d2c80c92e0c13 (.d 105 (.d 106 0x28985099204109040c0435102f0876182103484390c241860816861a24222058a208792 (.d 78 0x10d644493f104e089970c8585812044cb06413dd2501ebec17840e205c58464101421815922d01c803dc99044cb0d4001025c0e2341e82c2c8680234c4644cb25901414208e93 (.d 103 (.d 58 0x2bb118d7b4481af70ca87109035ec270d7b0646fb9282d8005e1c841d1b744106bd80ae2170720219320d7b0d435ec3380894b808c81e9438c3409062b1af64b22788208d15 (.d 58 0x8381d08ad1207110ca4ec2408ac270e20191849282ea01782c50218910416cc0adf041c8069320e203508ac3380952e014c1e92770d05d22b1f052c8238208c15 (.d 58 0x1e503991d1202f50ca4ec24191c2705e8191849282ea0179335021659041f040adae81c80693205e835191c3380952e014c1e92770d05d22b1f052c841c1d0c15 (.d 107 (.d 120 0x111304dc245d50125f0906bc270040703892817505e22d121964105d40ad750724b43c00844226d128054b81b41e92fc34770348024305a8208b15 0x348a984189c4020c4e20204e201c01fa412c55b041c23a7e07056ea1d0012c970481202b0f424390691435b0168844138844c271002d16e690201fa49141a454a44ca5078062702b1096e84ca9ba02c0b7361801239320e98) 0x819c3090a47109020e05300a2610d6186840b078a)))) 0x3225908fc0ac72419c11f89641a250122a1781770ec9fc40e647225060f0609c481007a4c811f83808fd13323884411fc8a08fe1800c92e10681586b041c23f0160ea6208c96))) 0x8899224264a604338180080e07a41c0203b0193211c0568a072010170090c00512d0c0d20164537912a18819bc422960162332c8a94)))))) (.d 65 0x1860c3480823be8382ab0c04323f01a4c82aa898aa90212b03955a42619e0e02190e8230362994046788941a500102015d1402ccf08440860b8b94 0x220a1cb063010604))) (.d 78 0x41714c41865017082f107220e0306204e107a282092c878c (.d 65 (.d 121 (.d 102 (.d 103 0x4c0e6f8104a3c860484a4480c868952eb442f620cc250e49433832123e426200f4f80b0f441014c82505cdf2c8993 0x67c080c48641903c81e03d0c00ce9408909412e86402f0c407002099064909831c4b063c8a6400585c1038640158c602e3df964311310b93) (.d 120 0xcc8259312584482582404b43201a3c04b434033108bb85e1f40acbb8722581c0324240650089807a9942701a0822f30403e82e4e32c8b14 0xa258a531291120b8240530c80b3205d0d02f10858179280ad241c8a41c0240b85d009163c00b228280b064271983319504129039772c8a16)) (.d 103 0x17c3385e93113350124ec2402f50c80952e12770d0069321334179f040adf041c85e81c023820991d12014c1e991c2718492818910405d22b0bd12c841c3c8c15 0x8b90386e53103330102bc2403730c80652e015f0d00b9320fe017844c0ac8861c86e41c043a0ba7ad1210712e86cc2710692802ab040f0a2b0dc92c8454338c15)) (.d 65 0x4343a115311a408208b0ca11c080353217785e4080ad8a8722201c3be4486792e84347e08c1b08209ca280b05fc10ab509a9bcb22220b8b14 0x312e04c93112af0123882402650c80162591c50d0089321122179f9c0adf441c84c81c08912e9bb112015c1e80172280581b0a90270e1928171820831d108cad2c83ad090c17)))) 0x2724a010101502724b61011311f9543813902b2606422028d320f6f05e5ad00ad6b407208090c876202c5ac818868907a04da1b067144a618d0991d74103f2a1a96b44b219c5120d16))) (.d 21 0x1e39280ae60150ae6131142710f8607a0a84ea825809893216bdd02819320b857310c94271088cc1d0384ea922909080b031981b06871072374c1785dc5030810d0100f1d1081e382b0e15 (.d 53 (.d 45 0x4325c085d89665b4844cb68169910213418a02b9e8405806f93202b0017257407208a80d8afe024042ee4515fc4a065b489443c10705bcc2f286c40c712380857f10d0d94 (.d 55 0x135041901692908a24171910e9f40b005321f50192d098c81b92c240c81a89512897090c1031f501055070970d0a12 (.d 48 (.d 78 0x1912c4a4480c8158941809205c3202c00a643c9028190dc794c4d4c2f0c01c819915fe09c3e83d0951282e8183cc32676021e4150a94 (.d 56 0xc89632056fc1819016014c892830321b866182585e94844c01c86645190704a8946513192041740c7980855070993 0x608444820e020b8a62305e10e5027083d240a380830c878c)) (.d 59 0x641d8c91328418379088c90ea580b00d322a506096258650c032178c91f9141c897228640acf512990169910211503147010fd070a15 (.d 59 0x641d8c91328418379088c90ea580b00d322a506096258650c032178c91f9141c897228640acf5129901699102179031ab010fd070a15 (.d 59 (.d 102 (.d 106 0x681d93e44c4281810a4222e50e90202c0153218f4181022589f430011090080902e51f873072103229d30cc4170190a05a9f1020850d474d0106941c0110d0b17 (.d 50 0x541008edc0acc1912824e0b80212e14810ea4100b00f93230c1060904258a410c0c192f94801914811f95a81c89052288321d8c1908a90102263b032b7b010d9d0705402b0c17 (.d 78 0x16812d853461d921970408f482b011910e80b31321ee3c0ad1759029986100809312e23f3024011911f99af61c8482c19059bc35024170c84b9f031ee3d0119d482711f990d0e14 (.d 103 (.d 65 (.d 122 0x12560b98a80f4acb42710d7c1011762b0dfe082013932111902b3b7902923640201bd2e1bb109056ba1c876f0641dbc352b2d0ce0edf0c8a2407a7b67012b2d4be37630d0d15 (.d 107 (.d 123 0x87b705e2820903287a102c184840ae205109020e4819106a1432280830d0790 0x25426100950442c80841382c871040a146e0604a35096248581ec00b813213f93815804a84a419b8f0ec012a03585030201003604b828180120368301c8251aa4500254430c808419c146020b85df883d29509c04c808497c281810d0f98) 0x43b405e291c82706082c0c81e840b0612102b21ac90288480872298083386191404497c30d0794)) (.d 65 0xd808985f2b1876cee2684e03ad520b88a9111583e4ac43a152f803600e5d93217ef7c0560a97c0963849920100ab552e0adba61203e4ac47e2253883902a5f1228006c08603ddec0d4cee268670009012da097ab104cbd47c04cee26a5f0adba70d1098 0x7911080e482f3cc709c6eb01040f5a2b03b503b00da4c8963e0567a5102984920101114b8b2ee1210ed41c872c0320e580d4798e19c1cb10c82f583d4b1f404798e97cb2ef0d0d95)) (.d 124 (.d 56 0x24c40c22b25f04a13198488681280708f701601c93211ec89437442646603911503e012886047041c1cf6453659089848804250408ba301581292e0cb38f8c6ac04c240480e7a258c97 0x4aeca685bd12f8272482e6faf90d03e30064917d00b00ed4cc842de912842de87047fa21c8753b8f8012bb1f87c6040a0d14b070917d48a167f5031bebe40207c610cb50a002b02a8d2e011e80768465b0137d7c090245f4258f18) 0x1903e12833832259900b00932129128c9098c80acfa178a90703322a51088b9038c903033010a0f))))) 0x4844d3d1300125f00248469e8751e00b00ba645efc1823c12c69f0c0d3c3b34f47e41a0e44792280425023d02b25619800912b4c2045f1c0c9a5808775070b96) (.d 50 (.d 56 0x281c0a0320706094844292999016014c8748303225852180785e148fc5c1c866450f02b368945016942041c40c4780855070995 (.d 78 0x204e4060481441e8a62305e10e441c04170c321820701078c 0x225f240a20f4531182f087220e020ba04e0c321820701078c)) (.d 102 (.d 65 (.d 56 (.d 103 0x103389131108841d880b081c05060225850c142088240322a0330f019016910205090d01050d0813 0x653186033b1908887030321d9900b009321b306064258330c0640ac641c0b81c86522929128c8168c902064178eb010a9070a14) (.d 78 0x204e406020c841c182f082e20f421c86081c04481430c878c 0x204e44be20c841c182f082e20f421c86081c04481430c878c)) (.d 65 0x512f8a44c1c18224227020b202c05323541832258543029298a47e5c1c8cc8a46178f02b140b944086d12adc042d070915 0x220b0621cb010604)) 0x320cc4a0c1290899016014c860830322592c2f1707219914640ad2a253040c478085507098f)))))))) 0x10d0984015041311bd0fae80ac0d32081029bd0e0ba258210cb7908915038de1a8bb22a580b0be1b0fd072c61796d030bb010a14))))))))) 0x2ea7d22073b2c434009b152e1cd60185c781ae10e80f4d3cc81ddd50258f035c0680d32e80b80deda4446e952d0892942640e1af2d522a9f63002c2e87b9061cd601c4a1d504d2809e49c41c0031cf1007541340439d960241115))))))) (.d 44 (.d 30 (.d 86 (.d 45 0x651015e4a0dd10884e07a08132025c468c50383e858dd10837405a5782b37444ae10148b0d (.d 46 0x65101ba22437405c2bc1580fa160102646e842046281c1381e8af20137443e04b88ce10148b8d 0x6510012e236e84220409900fa16118a0715e40209c0f4dd10f9ba02e3840526e80b45782b0b8d)) (.d 43 (.d 84 0x4ba4b8f111c81404b1b100c96e82b1c9168580254e990144252d968960543642ec0e5a2588404f469280eeff83d16896432705940a45a2590d0f8f 0x909990286159108881a081611080d03901e8c2a070ca014910e080d) (.d 46 (.d 88 0x1902c096078c84a0192425f51217d89496c10036640970d97d0b825c30992100cc1e8c80ac258ac258290c7030a91 (.d 88 (.d 75 0x3202585dc0f0fa12803e921313512125b128e4b04009b3202ef0d9eda1702ef0c2b590803202c045c1e8a281582ee2b0a8c1482e7030c12 (.d 75 0x8090707080f02592806b21633091211b5128fa10600ed3203850da1541703850c2c010803e82c03e82582592d85ea1583e90108342b0640149939030c14 0x5f41c0e1c0782d8f28014aa4243714482f578942835060074a640387436578b0b80e1d0c1e31a1005068b00a0d12c043f2d82e1c2b05a60ac1d230a41a03030d93)) (.d 75 0x320962021629a448535128fa4260253214d05ca690803248a1c22c09487a19e159c2052679030b0e (.d 75 (.d 74 Zi (.d 74 0xc80942021629a448535128fa4260253214d05ca690803248a1c22c0320962521e8678560c9011c2052741030b10 (.d 74 0x194023201e0e4162ca890b2c4a2720e0fb0600b990324365942e0c90c2028403e8941c82b0fb010198844b0ac5de04427030a93 Zi))) 0x14418210b1291212a250a426029909417252100a48a1916028258843d0b856640a4b903098f)))) (.d 88 0x63858321282324220651180d4c85710303407a2582c11905c18e1591944a578148b0c (.d 88 (.d 75 0x2f01607d12824890880fb118095320258258af90302501e82582c0d941704b2158d95129130148c0d (.d 75 (.d 77 0x12c4084b01e19109b4c8446406820c2c00d320961584b4365120812d0c2581343e07a3782e1ce158648406f44a7d0293210e0a93 (.d 54 (.d 85 0x12a105829bf0c0dea12822cac269ff610881d281a037a921007613205b942b05b950d8ab4d04072ce15804a901004a82584e641e804a82c0d93817080d41b063ad290537c0f0d93912884981483a510e063ac2a8e18 0x6405504b43032094057826a2c21104b0680c8908035320578560af4362c08203861587e03d17d05c0960d80661604b01e17d44a3840a45790e0b94) (.d 85 (.d 74 Zj (.d 74 0xb0250541587128235088142a81d21007320142b0150d857040530302d2c82c2583c1e82c2c0c2170140f00b0c0c3128cc1481529015098a16 (.d 74 0x5c0ac5441c942111902a8af808044c8320561910d83212d0fc0c19218065229908109405c1d42c0fa251288946403c3225228b060a94 Zj))) 0x1cf815896020c06404a0076c0d803b722ab9021101904840188990251c2b04a3a1b128e0aa44e081812c12c825804b063007a07851606b101704fd02c1ac444a46500a44a390e0d95))) 0x1a00b01912833d21112c418022990919030066230960960880f42582c10882e0aa856422894af0148b8e)) (.d 75 0xc82583248aa69088fa4260253219e40c2521e8708b0534170678562021614d44a708148b0d (.d 75 (.d 74 Zk (.d 74 0x3202503248aa69088fa42602532032404741030320962521e8708b0534170678562021614d44a708148b0f (.d 74 (.d 54 0x14259900f05c1581522be1088c81a009320c82b0c90db21020c90c137010c703122250201e8781b128171730603e1612912990149910e0a16 (.d 22 0xc80b02e1592908805320c901249030c8250101e894170c90609216095128c8148a0d (.d 22 0x142585c1581522be108809320501b137013e703122250201e9900b12817173061061612912990148a10 0x2e0563201e06522a50844c84083201606425808990320ac1921b0c90c0af8090fc0c1f44a151071280b8a2c181d42c251128a93))) Zk))) 0x288302922a52110a42602990b9030504b1087a19160941705c2b108584a894c814898e))))))) (.d 73 (.d 84 0xf440c2320780490391920534b4222320d046416002264012c462321502512808ca1024207a2321242330ca2702934b43823291c2a9218b93 0x1e88180490391920534b4222320d046416002264012c462321502512808ca1024207a2321242330ca2702934b43823291c2a9218b92) (.d 54 (.d 43 (.d 84 0x854303c281c5061205442240d0416042b141440f48248619405288709238790 0x854203c281c5061205442240d0416042b141440f48248619405288709238790) (.d 22 (.d 45 0x38e8402b80f031c2b32342220a0d018e16006a640194460ae0d8321280c803d11905a12c0582b82488ca254160524148702b9238b92 (.d 46 0x22506203c150ad99121621125480920d03e1600a642544e14058301b0fe0b024403f828f424b302e0f41cda870f5238994 0x20b840f082b442230d04160436105a40f4424920840526870523878e)) (.d 22 0x504103c215b42241a0858521902c41e9092814a438523870d 0x290d00f0c2b742270d06160436102c60f4d0420496052e871123878e))) (.d 84 0x3c4b8380040f00456c288a0790281a07434166681b002164c8018491180d03c1648afe1600782444107a9280041c41e1666909b217640c2281f0c82b264864503c2a0f12 0x110a00620b01840e7bc8140310d00c2110184800180d02e81b00226400e44603089c86e160022220744a00080f431909afb2060f7c320b890c7bc2a0b95)))) (.d 86 (.d 46 0x9b1016d7121f3900009f32006d0781352816d617172814adad0816d70f92d42b0d99048668160c0d 0xb4129508994000332014a0041e940524a170f0ac4b1280c401416090c) (.d 45 (.d 88 0x32e01c3320b3311261814943f28189a2c068b01827303868b2c8b862b1d13129d12169d1308822f211d1308058a160c10 (.d 88 (.d 90 0x5684120706640799072b480a45684a0269a220de82c06f416804ac4026985647e712a3f30b5fe1c228fce100c58160c8f (.d 90 (.d 21 0x82a970962a104810b4a6400ce4440002dc0a4748b928004e0e0c0c9b70b41936e160426ce0a864dba590ab720ac84d9c89509b3816ba6d52110433d48430e3c8384034a160f92 (.d 51 0xc812105db447e0bb690c1a0a0438076b12d8ff2a0680335132138540520a8b1280aa1c4120b2c21983912404353c909839120b40ba102c1543802b095410a085f80ac2a871128aa1c05ad8a010885db444c02a39228f17 (.d 43 0x1d2203be04382c900f477c01a006f26442bc05212189405921048264202116a426167416820622c1674015836e0560ce496477c1128ef802d7a32422044c9080c87228d94 (.d 87 0x842b9f84382dc1e8fc068021321fe0522012803c4120781586a4261802d03b8b06000ac030661812c8210ac4211290805afb908820484093228b15 0x2c2b9288703607a25034009321200a4204a00d2090081584084c180b406c581d80ac070cc184b205856109128840b50c4220424202b228a95)))) 0x33058ac1e8133206504abc1486528065110642d0642c097060642b16f1296e16aff088a70800f038a10)) (.d 90 0x97901948841232901e81f9c4605393227f60524bd128025e4b217602d05d848a17602c1fb044a7ec0169fb04220329211fb0420157a160d11 (.d 90 (.d 43 0x6480d81048843d3242602990c8149242b324041916095129282d254224a8402e16098e (.d 21 0x61140e14ec2b02391001709900964440e00291e292808c49644620b42ec01511892288c41600960acbb02255d8016aec084417648419a20e096a160c93 (.d 51 0x460b405b88fc05b90c027a20b12d44a22a8c84c03f132059602929e043801e896c1226198023202004648a178083803d128016e22615c00ac35c88946b9016a3d021109ec42833d005659781a0d97 (.d 87 0x6242b83840ac0b44448f421c1dba1e84e484c0584c88bb0291511281b6005636c4b21b605a0db122839716023d0ac4bc22525e016b6c084412448401083323d01a0c95 0x6242b81800ac0ea4446ba21c11aa1e827884c03e4c85fa0290e492816140561fe4b20ff05a07f922813d1602730ac2c7225163816a6048440aa48403cc331ae81a0c95)))) 0xe1605c8246707a0d60b021322300a42e4a01545a0eb060559142a8b0170562791293c0b49e4221a2100b9110a91)))) (.d 46 (.d 30 0xa1d0737c28915a642031d81e0c770c05140a479b4a245460401d332063b86c0fac422dca5003c5210a25158df0c4a6f842e0b4c160c91 0xdd2da18d12244908005121030d130e4c0f0d201482bd2880801e807b3207270d888509821d2801870c08841a08de2b0843128dfd0e194a17030d1f842b038c15) (.d 85 (.d 75 0x43118c9ad2901bb522800f92e0c9ac2a8060f3202ac104864d70d8da441482ac12805add0985aa30398e72170c9ac1688d862b0c4c712a53390881bb4258e12 (.d 75 (.d 54 (.d 57 0x2992e0a39494805b844c05c36450f63104807a090802dc430020103d147282a8064c9902e1a0721472a1b17d5014854f894023b0426016e03402e1a258452780cb19c05c02dc23f15e0816888421585a1a44a88b721100b701b0e99 (.d 57 0x12d1110364a4012d13020d48a00961b003248400970c018f07a40d82a805dcc820d01c881b43642cc1481134a02009098721c0e083425804b47e729a17020d40442041688660ac309712a91742200961a0d19 (.d 57 (.d 21 0x721b1454a417d0e03cc8a26f049450aa0f20a806cc80f21c8a2c36444148664260db0383c8960be1a1a285c2c8168a28ac3c312af24220a7000b15 0x19130ff4a47810e07ac8a0191f8024b600d0c08287a3fc2a96f82b0173207a8721ff0d9de052009280084263c50487a8963cc1a0bd85c018168838ac2df12b5b4223bd000b19) (.d 65 (.d 21 0x202a13019e43807229a07a0625b405278208f0685817064045816b4422241b090e 0x148046040ae5fa1c05648a0948fc01510012a1833c07a0ac12c0093204a2046ae05206a84cda42081483928486840e0b81fd0110382d04a44ce208443de1b0b96) (.d 65 (.d 21 0x3012cb6d4a400f22600612285ea83801e4a6007a1800181b16da15403acc801e20416db0d875e0a4b074260f041515061c803c8fcc4185c2ace020fac168b6d158856c4aa4c2111506208c98 0x896649485113006451541c14860640ad9055014c850810650d826033a426140d05c1c8a23f2505c3880850168c8561144a9484470208997) 0x220b0621cb010604))))) (.d 30 0x4d070c9290330c0640f0c82a807320c9020970d864148c90988b0394217064168962b0df12a21088a10 0x27da1c02bd2904fb0d812c47e06424202590c16da0780af0aa0252640ee9070c1c86c49743e1902501901098a2c81c31386821382e04b1130c1c15842744a9862111519030c96)) 0x330592c25209648a03290813c1e92c05500dcc812c8244b10d91f8290644a009680c1bb0384b04b40085c096964898168960561dac4abb684447f060b95)) 0x84113000b04b6008411f851ff412491ed0e0561f07a2c6342a80a044c80bcbd11058c6c360e9fd099d218052147fd28000d04b8004210c03a7f0684f81417074fe05a2add62b0c90744acb65d088f15))))))))
  ⟨⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨b1,B⟩,⟨N,b5⟩⟩⟩,⟨⟨⟨I,d0⟩,⟨b0,e4⟩⟩,⟨⟨d5,C⟩,⟨g5,p⟩⟩⟩⟩,⟨⟨⟨⟨a2,E⟩,⟨t,q⟩⟩,⟨⟨L,e5⟩,⟨A,Xh⟩⟩⟩,⟨⟨⟨W,c0⟩,⟨M,c2⟩⟩,⟨⟨h,F⟩,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,⟨g7,g0⟩⟩,⟨⟨G,a6⟩,⟨S,V⟩⟩⟩,⟨⟨⟨a3,g8⟩,⟨d2,b6⟩⟩,⟨⟨r5,h6⟩,⟨q9,c3⟩⟩⟩⟩,⟨⟨⟨⟨n,P⟩,⟨j5,k7⟩⟩,⟨⟨k1,v1⟩,⟨j6,u8⟩⟩⟩,⟨⟨⟨x9,y1⟩,⟨l0,plusadv12⟩⟩,⟨⟨plusadv28,plusadv34⟩,⟨plusaug0,plusaug24⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨plusaug26,⟨plush1,plush2⟩⟩,⟨⟨plusparA,plusprev⟩,⟨base73_14,base73_18⟩⟩⟩,⟨⟨⟨base73_19,base73_21⟩,⟨base73_28,base73_30⟩⟩,⟨⟨base73_31,base73_45⟩,⟨base73_52,base73_54⟩⟩⟩⟩,⟨⟨⟨⟨base73_55,base73_64⟩,⟨b73,bn73⟩⟩,⟨⟨z73,f273⟩,⟨f373,t173⟩⟩⟩,⟨⟨⟨t473,q73⟩,⟨m73,sk73⟩⟩,⟨⟨red73,max73⟩,⟨pr73_keep,pr73_r71haX⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨v073,r73loA⟩,⟨r73hiA,r73loB⟩⟩,⟨⟨r73hiB,r73loE⟩,⟨r73hiE,bad62⟩⟩⟩,⟨⟨⟨extra122,extra123⟩,⟨extra124,extra125⟩⟩,⟨⟨extra126,extra127⟩,⟨extra128,extra129⟩⟩⟩⟩,⟨⟨⟨⟨extra130,extra131⟩,⟨extra132,extra133⟩⟩,⟨⟨extra134,extra135⟩,⟨extra136,extra137⟩⟩⟩,⟨⟨⟨extra138,extra139⟩,⟨extra140,extra141⟩⟩,⟨⟨extra142,extra143⟩,⟨extra144,extra145⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 18000000 in
theorem r73haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤25*k-50*s+23*a+42*d+4*o-23*(a%2)+100*i+74*yy+37*v:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 have det73:=det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree73haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r26;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - prev67;omega
 ·clear * - r31;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - eu;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - r26;omega
 ·clear * - r23 r6;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - red;omega
 ·clear * - r3;omega
 ·clear * - r3;omega
 ·clear * - ;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx ty tz;omega
 ·clear * - tu tv tw;omega
 ·clear * - r47;omega
 ·clear * - r8 r12;omega
 ·clear * - r18 r25;omega
 ·clear * - hh;omega
 ·clear * - r23 r7 r44 r18;omega
 ·exact r72haXBase r pr det73
 ·exact r71haX r pr det73
 ·clear * - op;omega
 ·omega
 ·clear * - na nb nc nd ne nf;omega
 ·omega
 ·clear * - na nb nc nd ne nf;omega
 ·omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHaX73
