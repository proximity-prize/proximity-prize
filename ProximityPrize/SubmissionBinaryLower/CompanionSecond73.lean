import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.CompanionHaXBase72
import ProximityPrize.SubmissionBinaryLower.CompanionHaXAlt71

import ProximityPrize.SubmissionBinaryLower.CompanionHaX72
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.CompanionCharge70
set_option linter.all false
set_option Elab.async false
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
 exact IntSum73.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (.branch 62 (.branch 31 (.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))) (.leaf (.le (.num 0) (.var 11)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.var 3)))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6)))) (.branch 10 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 17))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17))))) (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15)))) (.branch 18 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))))) (.branch 21 (.branch 20 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17)))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 3) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 15))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.sub (.add (.neg (.var 3)) (.var 5)) (.var 7)) (.mulL 2 (.var 10))) (.mulL 2 (.var 15))) (.var 17)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 9)) (.var 10))) (.le (.num 0) (.sub (.sub (.neg (.var 2)) (.var 12)) (.var 15))))))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19)))))) (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 20))))))) (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 22))))) (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 22)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 20))) (.le (.num 0) (.var 20))))))))) (.branch 46 (.branch 38 (.branch 34 (.branch 32 (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15)))) (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))))) (.branch 36 (.branch 35 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.var 1)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 3 (.var 6))) (.mulL 13 (.var 7))) (.var 8)) (.mulL 6 (.var 9))) (.mulL 3 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 13 (.var 0)) (.mulL 20 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 4 (.var 6))) (.mulL 52 (.var 7))) (.mulL 8 (.var 8))) (.mulL 16 (.var 9))) (.mulL 8 (.var 13)))))) (.branch 37 (.leaf (.le (.num 0) (.sub (.num 2) (.var 23)))) (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 23))))))) (.branch 42 (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.sub (.num 2) (.var 26)))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 27))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 20))) (.le (.num 0) (.add (.neg (.num 2)) (.var 20))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))))) (.branch 44 (.branch 43 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 26))) (.le (.num 0) (.sub (.add (.neg (.num 4)) (.var 19)) (.var 26))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.sub (.var 0) (.mulL 2 (.var 6))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 3)))) (.le (.num 0) (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 2)) (.var 23))))))))) (.branch 54 (.branch 50 (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.neg (.num 4)) (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 15)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 4))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))))) (.branch 52 (.branch 51 (.leaf (.alt (.le (.num 0) (.neg (.var 26))) (.le (.num 0) (.add (.neg (.num 2)) (.var 26))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 8)) (.mulL 4 (.var 10)))) (.le (.num 0) (.add (.num 4) (.mulL 4 (.var 10))))))) (.branch 53 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 4)) (.var 10)) (.var 12)) (.mulL 2 (.var 22)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.mulL 2 (.var 22)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 8)) (.var 10)) (.var 12)) (.mulL 2 (.var 22)))) (.le (.num 0) (.sub (.sub (.add (.num 4) (.var 10)) (.var 12)) (.mulL 2 (.var 22))))))))) (.branch 58 (.branch 56 (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.sub (.num 4) (.mulL 5 (.var 10))) (.var 12))) (.le (.num 0) (.sub (.add (.neg (.num 8)) (.mulL 5 (.var 10))) (.var 12))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 8) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 12)) (.var 0)) (.mulL 2 (.var 6))))))) (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)))))))))) (.branch 60 (.branch 59 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.sub (.sub (.var 17) (.var 3)) (.var 16)) (.var 7)) (.mulL 2 (.var 5))) (.num 6))) (.le (.num 0) (.sub (.num 4) (.sub (.add (.sub (.sub (.var 17) (.var 3)) (.var 16)) (.var 7)) (.mulL 2 (.var 5))))))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.sub (.sub (.var 17) (.var 3)) (.var 16)) (.var 7)) (.mulL 2 (.var 5))) (.num 8))) (.le (.num 0) (.sub (.num 6) (.sub (.add (.sub (.sub (.var 17) (.var 3)) (.var 16)) (.var 7)) (.mulL 2 (.var 5)))))))))) (.branch 61 (.leaf (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))))))))))) (.branch 93 (.branch 77 (.branch 69 (.branch 65 (.branch 63 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 64 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 22)) (.var 19)) (.var 26)))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 22)) (.var 20)) (.var 27)))))) (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1)))))) (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.var 13))))) (.branch 68 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 16)) (.var 18))))))) (.branch 73 (.branch 71 (.branch 70 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 18)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 17))))) (.branch 72 (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 21)))) (.leaf (.alt (.le (.num 0) (.neg (.var 19))) (.le (.num 0) (.neg (.var 20))))))) (.branch 75 (.branch 74 (.leaf (.alt (.le (.num 0) (.sub (.var 21) (.var 22))) (.le (.num 0) (.add (.neg (.var 20)) (.var 21))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.sub (.sub (.var 17) (.var 3)) (.var 16)) (.var 7)) (.num 0)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.sub (.sub (.var 17) (.var 3)) (.var 16)) (.var 7)) (.num 0))))))))) (.branch 76 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 18)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 18)) (.mulL 4 (.var 17))) (.mulL 4 (.var 7))) (.var 16))) (.le (.num 0) (.add (.add (.add (.add (.neg (.var 18)) (.mulL 2 (.var 17))) (.var 3)) (.mulL 2 (.var 7))) (.var 7)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))))))) (.branch 85 (.branch 81 (.branch 79 (.branch 78 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.num 0))) (.le (.num 0) (.sub (.var 10) (.num 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9)))))) (.branch 80 (.leaf (.le (.num 0) (.sub (.var 7) (.var 8)))) (.leaf (.le (.num 0) (.var 8))))) (.branch 83 (.branch 82 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 15))) (.var 21))))) (.branch 84 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 22)))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.var 19))))))) (.branch 89 (.branch 87 (.branch 86 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.sub (.var 20) (.var 22))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.add (.mulL (-2) (.var 2)) (.var 1)) (.var 5)))))) (.branch 88 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 1)) (.mulL 2 (.var 7)))) (.le (.num 0) (.sub (.sub (.sub (.add (.mulL 2 (.var 17)) (.mulL 2 (.var 7))) (.var 5)) (.mulL 2 (.var 15))) (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.alt (.le (.num 0) (.sub (.sub (.var 18) (.mulL 4 (.var 9))) (.mulL 4 (.var 2)))) (.le (.num 0) (.sub (.sub (.sub (.mulL 2 (.var 4)) (.var 5)) (.mulL 4 (.var 12))) (.mulL 4 (.var 2))))))))) (.branch 91 (.branch 90 (.leaf (.le (.num 0) (.sub (.var 16) (.var 11)))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.var 18)) (.mulL 3 (.var 7))) (.var 3))) (.alt (.le (.num 0) (.sub (.add (.add (.neg (.var 18)) (.mulL 4 (.var 17))) (.mulL 4 (.var 7))) (.var 16))) (.le (.num 0) (.add (.sub (.add (.add (.add (.neg (.var 18)) (.mulL 2 (.var 17))) (.mulL 2 (.var 3))) (.mulL 2 (.var 7))) (.mulL 3 (.var 5))) (.mulL 2 (.var 4)))))))) (.branch 92 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 5 (.var 0)) (.mulL 2 (.var 1))) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.mulL 7 (.var 4))) (.mulL 4 (.var 6))) (.mulL 21 (.var 7))) (.mulL 1 (.var 8))) (.mulL 14 (.var 9))) (.mulL 6 (.var 11))) (.mulL 7 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 59 (.var 0)) (.mulL 42 (.var 1))) (.mulL 15 (.var 2))) (.mulL 20 (.var 3))) (.mulL 34 (.var 4))) (.mulL 17 (.var 5))) (.mulL 5 (.var 6))) (.mulL 244 (.var 7))) (.mulL 42 (.var 8))) (.mulL 52 (.var 9))) (.mulL 26 (.var 13)))))))))) (.branch 109 (.branch 101 (.branch 97 (.branch 95 (.branch 94 (.leaf (.le (.num 0) (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 23)))) (.leaf (.le (.num 0) (.var 23)))) (.branch 96 (.leaf (.le (.num 0) (.sub (.num 2) (.var 23)))) (.leaf (.le (.num 0) (.var 24))))) (.branch 99 (.branch 98 (.leaf (.le (.num 0) (.sub (.num 2) (.var 24)))) (.leaf (.le (.num 0) (.var 26)))) (.branch 100 (.leaf (.le (.num 0) (.sub (.num 2) (.var 26)))) (.leaf (.lt (.add (.add (.add (.sub (.add (.add (.add (.sub (.mulL 25 (.var 0)) (.mulL 50 (.var 2))) (.mulL 23 (.var 3))) (.mulL 42 (.var 4))) (.mulL 4 (.var 5))) (.mulL 23 (.var 6))) (.mulL 100 (.var 7))) (.mulL 74 (.var 9))) (.mulL 37 (.var 13))) (.num 0)))))) (.branch 105 (.branch 103 (.branch 102 (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.sub (.var 0) (.mulL 2 (.var 5))))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 5))) (.num 3))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.neg (.num 3))))))) (.branch 104 (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.sub (.sub (.var 15) (.var 9)) (.var 23)))) (.le (.num 0) (.sub (.sub (.sub (.var 15) (.var 9)) (.var 23)) (.num 8))))) (.leaf (.alt (.le (.num 0) (.sub (.num 32) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 36))))))) (.branch 107 (.branch 106 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 3)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.neg (.num 2)))))) (.leaf (.alt (.le (.num 0) (.sub (.num 16) (.sub (.var 19) (.var 26)))) (.le (.num 0) (.sub (.sub (.var 19) (.var 26)) (.num 20)))))) (.branch 108 (.leaf (.alt (.le (.num 0) (.sub (.num 20) (.sub (.add (.var 19) (.var 21)) (.var 24)))) (.le (.num 0) (.sub (.sub (.add (.var 19) (.var 21)) (.var 24)) (.num 24))))) (.leaf (.alt (.le (.num 0) (.sub (.num 28) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 32))))))))) (.branch 117 (.branch 113 (.branch 111 (.branch 110 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 3) (.var 6)))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.sub (.var 0) (.mulL 4 (.var 4))))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 4 (.var 4))) (.num 0)))))) (.branch 112 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 13))) (.le (.num 0) (.sub (.var 13) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 8) (.sub (.add (.var 19) (.var 21)) (.var 24)))) (.le (.num 0) (.sub (.sub (.add (.var 19) (.var 21)) (.var 24)) (.num 12))))))) (.branch 115 (.branch 114 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 24))) (.le (.num 0) (.sub (.var 24) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.sub (.add (.var 19) (.var 21)) (.var 24)))) (.le (.num 0) (.sub (.sub (.add (.var 19) (.var 21)) (.var 24)) (.num 8)))))) (.branch 116 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 0) (.mulL 4 (.var 4))))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 4 (.var 4))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 3) (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 4)))))))) (.branch 121 (.branch 119 (.branch 118 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 0) (.mulL 2 (.var 5))))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 5))) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 11))) (.le (.num 0) (.sub (.var 11) (.num 1)))))) (.branch 120 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.var 0) (.var 12)))) (.le (.num 0) (.sub (.add (.var 0) (.var 12)) (.num 1))))) (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.var 13))) (.le (.num 0) (.sub (.var 13) (.num 5))))))) (.branch 123 (.branch 122 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.sub (.var 0) (.mulL 2 (.var 5))))) (.le (.num 0) (.sub (.sub (.var 0) (.mulL 2 (.var 5))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 5)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.neg (.num 4))))))) (.branch 124 (.leaf (.alt (.le (.num 0) (.sub (.num 24) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 28))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 7)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.neg (.num 6)))))))))))))
  (.step 61 (.step 22 (.step 46 (.sum 23 14 0x66204cd42068f0b81f5078f583d347c4a0439906a40b0d4a0168f44845c81c1c30583860a032446) (.sum 23 12 0x238801690329da111a740e3a40f4a761700ca23017cc828a058a7712857a0f0eb402)) (.step 22 (.step 45 (.step 43 (.sum 20 14 0x1948c4307a4a05aae422024c84a44a1941e6402c4a4201540e0c8563ec1825c1432412) (.sum 22 15 0x324004001e93305a97d0880b4c84cd1284b4181910792c02c4cd0808040e1910080cc4612d23025856)) (.step 46 (.sum 24 19 0xb242419448c2e307ab6a44830d486d3242051a43a0244c851a44eb6a02c51a480b6a05c0d4c1602a40228d4340014b83374123494180d8c28) (.step 43 (.sum 19 18 0x1e1207c28340f5790892a1d1240e0299015079282e2544e7205895200142b2505a3783029048961a0548c) (.sum 23 19 0x321581921418207a9a48444b10e860a070104c80c883c6e81709622728a02c2589002391281922212c05a1db8300c90084b21a057c8c)))) (.step 73 (.step 45 (.step 44 (.sum 22 16 0x321612805a4301e83ec188890883ec8c0213212844a6400b0fa0923e9238fa4386f9080b840e19107896426) (.sum 23 18 0x6ca0020105a36e0f418216218a1108c48c0229908051291801623009246091c8c10e100a1014d4121188301d100854a0f00ec46)) (.step 46 (.sum 24 21 0xb24242e307ab6a05c0014b80244c8d32420b6a02c34941851a44eb6a092b6a48e51a4806504383374120d4c16b6a44802a40228d43430d48619448c0d8c28) (.sum 21 23 0x97018f90f5ac4220660f12d13013990fb85a066085140b0c889caf48e322400652d8968fc8340e12e183ee1704b808194024b2130c90d00387caf092))) (.step 50 (.step 43 (.step 46 (.sum 19 17 0x1940619850541e8642b2505c02990c80b190493248e32868950f8ca09194044b831290812a241740e) (.sum 19 16 0x3280c330a0a83d0c85694844053212a253202c4a0b8c9238ca09194044b830650d0ba0732092)) (.step 45 (.step 21 (.sum 23 19 0xc902a5804931207aced8440971001ae64676c4a960058cc90386a4154b048eced0b43530a025a220324421f48049610d01902b324c20) (.step 42 (.sum 28 23 0x219c4618c1c30abe00924dd407a01c247ea9274220e744b601c243a08794c8a92744aabe002c586d40eabe048ea92705a103642830a202b0c4e44237dc40255f043431830640df705647e34202fc1054) (.step 23 (.sum 28 23 0x1fc0c1211c143081c8092239d87a2c25c7e2c25c3a0672cc80a06cb6789ac4afb5902c453140e434282b81c848e7991426166bc28789ac221882c0240e44346ba682e08a3854039f4842382064789a85a) (.step 52 (.step 48 (.sum 22 24 0x70c84882e4d01812e0921141e83102b00c150204441f10e8124c8b9016828c285b00b0f940e00d3112e48e065029b044a04d108aa40225d0d03e06803311891404) (.step 75 (.sum 26 25 0x19c89600c92e122a40859d824918e87a24551f8915064976e18091543a03fb320f3c4bcbb1c0b15e3c0e122b0c167648e060f0a019cc8a5a7f128834406122a0ac8344022ced0d11df426f1ed088834404) (.step 75 (.sum 28 25 0xd4c8400964b820aac0831380921be107a119447e1194064125d860119443a02decc809f602e842d82c3d66c0e08ca430313848e09ab09609ab48a488444a362685a1cb602b1bee402189c4342c49c265ae1c221d97404) (.sum 21 25 0x82e00a5c1f9020a81246187a1fa3f0fc191bb0c03f43a02e641ad2f20805879c0e0fe181512382112c10c8a396250a5018410562a4021521a1b909aa08442a404)))) (.sum 26 23 0x61541208bf0c162d4389ad824929407a26051f845f06405c1320fd7068036d1116df02c42cf0381754b69ad92387cb4287bad1281e2c40185500935b4345d840ac522054fa65089eeb05a))))) (.step 46 (.step 21 (.sum 24 19 0x3240a4b009231207a676c480d482a035cc8676c3e4b002c04b44433240e4b048e67685c0d4c280324420fa40225843403205699b420025c40) (.step 42 (.sum 28 23 0x219c4618c1c30abe00924dd407a01c247ea9274480e744b601c243a08794c8a92743eabe002c30a202b586d40eabe048ea92705c10364280c4e44237dc40255f043431830640df7056f10a4202fc1054) (.step 23 (.sum 27 23 0x1eca158421e186b6c09237a40f478711fadc9a24210e4083c388741485322dc9a1f6b6c02c3ce081dadb123adc982e040c4402d6488968680b8f6520135b64341f0485036541517430159087064) (.sum 26 24 0x46a1585034c4de4024883807a08191fb78644829080b820643a085132379002c777d03b79048ede1817378643e21010a0281c321b790103a04422d21009bc8434102111070905436992c8e7e02b)))) (.step 75 (.sum 23 14 0xc82b12d87a8b88440fa25804a6409d40e384058321098a6a1f06440c61e0b41c30798782e03ec8a) (.step 75 (.step 21 (.sum 26 20 0x332e041a09240641eb990c2202c1320f91c0e86920b0e4ec2660ad0f81c240c106923a16585a0f3c2583cf40409f707820d40208350d051402a85961703cf48a) (.step 52 (.step 54 (.step 57 (.sum 22 20 0x7f0185cc301a41e8b947e5c90885bc122e50e8054c805f038fa02c2f50981cc182630297205a0f41b03c02a07e1ca0ac082e41917205c) (.step 57 (.sum 22 19 0x1f8721730c06907a2e51f9724220f1048b943a0153203740e3e80b0bd426073060b840a5c81683d06c0f00aa2a4082e41917205c) (.step 57 (.step 23 (.sum 25 25 0x1f002e20aa1804102486620f482a47e5362112fc904905487403c4c804c20724b80b0104804613c060a9c4b04112394d80b42dc06c10c8151d9c1c808288501340804121a20a81914d80b8153c8a) (.sum 26 25 0x1f002e2c650c00b409221941e963247e6df108a44a41258c90e809c4c80881039cb602c0169008ff1c0613062580b448e6df01688fc06c1df40a989307200b510ac3740801690d16320646df01704c1c8a)) (.step 51 (.step 55 (.sum 23 23 0xb81b07e2180b00921980f47e11f9482110a206e3f08740413202c20116802c11484c3b1061fd2050b048e5200b42ea1987601502c442f7c8101610d0fc03229005c) (.step 23 (.sum 24 21 0x45c3e30243016d87a60447e4034225fe87260443a02bcc81a589687f02c1e906cc3541810b06e3bd85a44802e05f82b7a4404c084086040643bd85c1a5c8a) (.sum 24 21 0xa8c3e22a4300b087a45447e16942251f87245443a022cc81288966bd02c21b06c9a541810306e0c085a11202e0f582a86c4048a84084540640c085c128c8a))) (.sum 21 20 0xfc331290c0a80f49447e942110c01c928874044c8162073200b0fc84c604183d2054a0168940d83002a18202689021280c92805c))))) (.step 87 (.sum 22 21 0x578ae0330c0af0922ca1e81947e9d5088320681f50e81906c023320c3c0e6a40b0e14264870f86440c2bd239b785a0c902057c34064191b785c) (.step 53 (.step 40 (.step 56 (.sum 19 21 0x1302b1e8607e1e894386f422070d44b0e85a0c07896039908b03a58162c43e0f8182f1fa502d07c0478810781914e1307c8a) (.step 57 (.sum 28 20 0x644b81feb87a641542242b306a856643a0320418401cc0602cccc80595c0e42b302c4272c3e035ec46433c82aa70885a2b5c4022b5c412401c872106843420d0050a70885c) (.step 57 (.sum 24 17 0x64023a487214707a4824222e906a5d243a0acc180104c80b68562e402c25043e2e840c45102a80405a00506c00344080405c) (.step 57 (.step 60 (.step 51 (.step 23 (.sum 29 24 0x7de015875e11228270124127207a47dd23f0e3d6198885c860c8aa43a480603c240301c80f2499050b84a0aed801635ee00ba827091c075e07027f2057159a10fa691c824a09c434442e032007b12e221708101c7806a) (.step 48 (.sum 20 24 0x34a001c40f50920d07a6247e39866314306243a42078a407205cc83102ef502c3840ef548e698607a8ae69c3ee941269c487ac3462064c44082002b) (.sum 17 24 0x5224141932124587a2a3f290205860543a503c3c1c81990e40ec8163712b291c282e64570e18198251422661a332799940782b))) (.sum 19 18 0x64333249e64124541ea52111902b320f0641c80a643040e64058950f992472505a3215cc9008ca1a2505c)) (.step 60 (.sum 12 4 0x878c2285a85c) (.sum 12 2 0x87887a))) (.step 55 (.sum 16 14 0x106c386e34c47410106a243a2418640a340c202a205a30701c32e05c) (.step 78 (.sum 12 4 0xc2289c85a85c) (.step 47 (.step 76 (.step 65 (.step 48 (.sum 21 21 0xde448a00395000ac4a8842506aa02591290ea6e8207e082d102f0940b2501389f0986f0302670908a8351b4082520138f0d38e0a0024c8) (.step 101 (.step 102 (.step 103 (.sum 25 23 0x128191c5c0e480308201be5c01290e8e99890e2e02b04a2211d323399f4198c7c85e044c1601291f8e99138b70c10521a5000c53202cd834089c26521a1a5218141c5c808025430) (.sum 23 21 0xa4b873c0e4268329cf22460002b9b489495e1793101661642215c9642b9108d62063004a00649904f03384c44b300434c000a05981e9c4602098c8a)) (.step 104 (.sum 15 17 0x8d040e453110159c2651985038a12085e405830c88384060286881412593410) (.sum 21 21 0x414003c03929c249040588b02b052640262b84a1a10240e78866129280a68086307a12a214a112250894a748e29e1a4a10884a964b9410))) (.sum 24 22 0x1a40e72b0720b54c472b02b5c14082e442603607a0164c839244889e05e2e402c3f04a005ac3221609c0184b80b50700be44a08a8ca3f04347e005072b4b25c3410))) (.step 65 (.step 23 (.sum 20 21 0x507045072b30926e0820543a4b400598ae7e448454049602c0547e6a44a1d07a1d06c6802b034c8b348e9041859c34564224402e) (.sum 22 21 0x430704ac1caad0926902084343a37d001568aeaa9121f7404a280b04347e6791284507a08c1b10202b035322ad48e9c106156c342490886602e)) (.sum 12 6 0xc0887288285ecb2c18))) (.sum 20 21 0x234086d072254c44a4482d410064c89440212c466d02b9005e0f07a6740c98098234244a43e250706d4b212c3223434460504a05c)) (.step 51 (.step 60 (.sum 12 3 0x85e878c04) (.step 60 (.sum 26 24 0xf301933760721e6110857606c0f310e801e4b80f311f941c402e3b00af6ea078231e19959e05cacf108a082410057625895b42434431f159e44a04b9321d77434ebb81434d3c0407990c015dc8a) (.sum 12 2 0x87a878))) (.step 60 (.sum 12 3 0x87885ec04) (.step 60 (.sum 21 21 0x289645839225128ff0bcc007802a642540ac300dc0a02c0c205449088608042107a4482e181030308843043430028237010350cc02c8a) (.sum 12 2 0x87a878))))))))))) (.step 23 (.sum 19 19 0x640b866184b092260f4651f9ea111943a648300732116074b02c3d87cc80a8f42d4b0509691cc9020c8321e85c) (.sum 24 24 0xccb811fc30efd89235507a23f47ea3bc2213882e23f43a61ac18050cc86fd40eefd82c81ec3e06440c75302a21d05aae3850271404efdc8e47e40820d43423f06420d40221d05c))) (.sum 21 22 0x3287032430578491f81e8c88fdbc422578158fa1a8190d8064c8452074b00b19084c7a43e192062bd2398a0b4578ae6420415f0d0c80c8c505c)))) (.sum 27 25 0x194461e78860106824906543d1e7847ee5d984400332e130b01581a14c849a981d3b0a0b19e76131bc043e0d618181069239c5a42d0f3c068130b12c2617011e78204020d4343cf00c80b55009c5a42e0985c8a))) (.sum 19 12 0x32830861ebe211014c82e81cc80b12a1f5705a1912c3307ab82e0cc8a)))))) (.step 45 (.step 43 (.sum 20 18 0x6440625c16320925407a94422644049405a32056044c89444ac802c3248e5c40e96426194340cc286441294420) (.step 44 (.step 52 (.sum 16 22 0x1c0a6092607a1c4240687c223418f85a0cc8fc4aa02c843a5858648e348cbc04a40ea40c34023434bc06bc20) (.step 21 (.sum 19 17 0xc82a64124c01eb7a116f05a06991bd129901605440050b0c9239da070a40232868330a1ea1002856) (.sum 21 20 0x1e0159b82489c0f45043884a112e41680a990b944a230160251001d0b06e48e1403418503824804374340de1405b0581e84004856))) (.step 74 (.step 52 (.sum 31 21 0x3044b89b514124967841e8d31284a0675e0684336a84433af10e9743882d02bb74c85d0e2895507a00b0846f2224da8a48e09b0d91818786158c3c320126d454340e5bf850698950194089a1001677858) (.step 21 (.sum 29 19 0x2592e3986c124d39c07a2c6d04a408390883b980ad020e05a07872644083912b986c0585e94444e61b24716369018ee60804e61b4341bbae140675e0a935608401c44058) (.sum 30 21 0x5179c06be9a8249316187a145e62514cc0438a660108828210565330016813744c85330112a540a02c1e341112fa6a48e299801a0f99002b282110097d354341b9630a021bfc1e003c92e01bfd058))) (.step 74 (.sum 20 18 0x940efa0927607a64094924229205a084c89244afa02c32444fa48e0c856324027d43425c280cc166042025858) (.step 74 (.step 52 (.step 23 (.sum 24 23 0x220c06065c30aaa09217487a020cb80cb44c220c0471b85a04dcc871bc4ad3b82c079c26196408aaa48e4fb43a2ebc2257d02e0cb47e334c1255540255543421806831fc0e) (.step 75 (.sum 27 23 0x584258f6f0490a6c07a055985020160b82faa59307605a02f8990c1d912a1fc01600494420b588107b79238ab221d016148a3624844285901050b2010f6f43415640d082e5038a72213003a4b8) (.step 75 (.step 48 (.step 30 (.sum 29 24 0xe781e0039f0c0e57a124114a07a04d404b09a800b8542296543af05a037e6643555f12999ba0580d62c4210266041caf5238ce0087409a848a372bc300b35d01070ee804387743419c003421091038174082400b54b8) (.sum 31 23 0x2b680f0ea690490428607a04ac712c256380b84e04e594e1e805a035d8990cc4811299546016030de4420d65781075349238c02c21d02563c8a361900c02d1d9010727e2010e4fc434180580d07e8c10381843209003204b8)) (.step 21 (.sum 29 25 0x1ac205a03cf2185e56024917bc0f4732fc060ad7015378c81801e788980a4c4c87c7a2256fdd80b03cf0811795848e0cb221d0410b22b99fc8440f3c47e41b92020410a2597958804bcac434028a034274910387274824047e4b8) (.sum 25 25 0x13882e0516186270248d210f4507c06189c15908a18028a8980aacc87e0e2573a00b051481189c48e0a2a1d044d22a7c884414547e445e02044c25989c804c4e4345cf82d286103878582404b4b8))) (.sum 29 23 0xdc30792a641243bbd87a033a6140d5d20b85a72965255e05a047b2644957912b5408058110b896169ca04254c92391d18874110bc8a4b692110f6c10107b608044a9943423a303431b0903912bc84c01784b8)))) (.step 21 (.sum 22 20 0x29029d60923e01e93040e8b10881e4b28b0168124c88b1129d602c3890800a44475923848c28169008eb4340a11085282a07825014056) (.sum 27 22 0xa402b473009242b80f44625039f5321c67a8422036c964a4081680c7264290244a7b02058bbf20ac024a5b473048e3ea60d0135d11029020123984340d1983c3c5f0a00db04a15a4426))) (.step 52 (.sum 31 21 0x3044b89b514124967841e8d31284a0675e0684336a84433af10e9743882d02bb74c85d0e2895507a00b0846f2224da8a48e09b0d91818786158c3c320126d454340e5bf850698950194089a1001677858) (.step 21 (.sum 29 19 0x2592e3986c124d39c07a2c6d04a408390883b980ad020e05a07872644083912b986c0585e94444e61b24716369018ee60804e61b4341bbae140675e0a935608401c44058) (.sum 30 21 0x5179c06be9a8249316187a145e62514cc0438a660108828210565330016813744c85330112a540a02c1e341112fa6a48e299801a0f99002b282110097d354341b9630a021bfc1e003c92e01bfd058)))))))) (.step 46 (.step 43 (.sum 21 18 0xc880c320922a03d171038089909444a640160330a0640ad2842019247191048c88089405c4b2130650d25089025c16) (.step 44 (.step 53 (.sum 17 22 0x38146092303d101aa881ca41006643f129405934203247210e83884bc041a0c1e17068043434ba242f01869185858) (.step 21 (.sum 20 17 0xc82a320923007a3b40e02858034c86f44a3202c0cc28ac4203248e6f05c0a40219434de4480544002856) (.sum 21 20 0x1e0159b82489c0f45043830a0703a1600a990b944a2301606f0a2308406e48e140354241702480437434e122405b0581288004856))) (.step 74 (.step 53 (.sum 31 21 0x3044b89b514124967841e833af035061e18560576e990ba1c512aa0f401604d86c8c9359084136a29238396fe141a62509419d78874866d4170c3c320126d45434a044c89069895018846f22201677858) (.step 21 (.sum 24 19 0x6440a67209235407a2ef40e06444203e4c866c44a67202c0edc2892242067248e03e85666c05c15e402339434cd84480ed82a096444025858) (.sum 31 20 0x19c970cf048248878803d1da284382c73c05604d49320a57d22524efe02c10341850843990819e09247026b20561da280d4c94881704d6420119e094348e0388900850f0583c7e222021e2058))) (.step 74 (.sum 21 18 0x190acfa0923b03d025038109909244a7d0160970a1e4840fa48e3204a248170648047d434922240330586488825858) (.step 74 (.step 53 (.step 23 (.sum 29 20 0x1ede1436b7824823fc0f449ac06a201520702135321e852895248a02c0212246009b12e1b5bc91c935843a306882e331d00b8dcac8046d6f434aa7d22403edb058dcac824044f440) (.step 75 (.sum 24 23 0x138964660920d207a22206a5aac0e0914420544c897244a6d602c088c2803244646648e44443a013c8a078c08229c0452e05c2b2402233434ea044819982e088c12109cb2) (.step 75 (.step 30 (.sum 29 24 0xe781e0039f0c0e57a124114a07a19c0035210910381ac588406fccc86aabe25333740b0016a97009a8096395ea4719c010e81350914204cc08166ba021b95e17070ee8043877434a1d7a2409a800b817408242a114b2) (.sum 31 23 0x2b680f0ea690490428607a180580d47e8c1038186f22101aec4c866240894caa300b0019025c025638963a9a491c601610e812b1e4506b2bc08168ec8086c320170727e2010e4fc4349c3d0890256380b8184320909c09cb2)) (.sum 24 23 0x138962ca09207807a15206a368c0e06b4420304c85ca44a46a02c047c2800a4462ca48e2a443a013c8a0bec080d1c0432605c1264021654348f04480fd82e054c12129cb2)))) (.step 21 (.sum 24 19 0x3244447e09226807a32840e06444202e4c854844a47e02c09609473e42047e48e0a2c2809640454805c0fa40223f434a904480d482a06440a) (.sum 21 19 0xc90a1901240a87aaf21c02f0380199012c4a0c8161c22504a840c848e386001c30115e0d57085c834159910d3068900c858))) (.step 53 (.sum 31 21 0x3044b89b514124967841e833af035061e18560576e990ba1c512aa0f401604d86c8c9359084136a29238396fe141a62509419d78874866d4170c3c320126d45434a044c89069895018846f22201677858) (.step 21 (.sum 24 19 0x6440a67209235407a2ef40e06444203e4c866c44a67202c0edc2892242067248e03e85666c05c15e402339434cd84480ed82a096444025858) (.sum 31 20 0x19c970cf048248878803d1da284382c73c05604d49320a57d22524efe02c10341850843990819e09247026b20561da280d4c94881704d6420119e094348e0388900850f0583c7e222021e2058)))))))) (.step 75 (.sum 20 15 0xcc066405a0cc10024c8ae05c6402c0cc8a0c8961941e4a44af84223ac0e324260cc044307a) (.step 75 (.step 87 (.sum 20 17 0xcc06320923205a0cc10024c87c05c6402c190ae3248e0cc1e4a44ac6422194343ac0e324260cc043687a) (.step 54 (.step 44 (.sum 19 14 0x1f6033205a7d82005322b82e3202c1983cfb0112a257c422ab81cc9098c82c2187a) (.step 21 (.sum 23 16 0xfa0545dc2486402d01905801c990b381715e01617748e06483c81912a6a2110bb8ae177868509038a2a1315807a) (.step 42 (.sum 22 20 0x3e90207d0921901680c85801d3216705c5780b03ec301f41507d48e1f51307d02b0650790344a9a90883e8ae0fb0d0a140e385098ac07a) (.step 52 (.step 40 (.step 60 (.step 55 (.sum 15 15 0x1104282d206ea0b8c0b1828086c483150e8e126404405470d14346078) (.step 51 (.step 56 (.step 53 (.sum 20 23 0x7896624183047ec005a44050024c81a43e6402c07c8a304305e404300702e412604c6568787643a220ae2306ac040822434944222306c2a07a) (.sum 21 23 0x980ad26830b909235a3f250168460d4034c80221f2580b0908608d404128381150492098c8d07812a1d1722b97291d204082e61a379088690cc3f07a)) (.step 53 (.step 65 (.step 23 (.sum 30 20 0x14fc81b240320826e9d91f802624b8320a01400da24c86e9d91301c1944014fc80b0dd3b4309bc090109c46402470680ba6f020786e9d90eb74ec408190510d1118b40e2c326198137007a) (.sum 28 25 0x16a748e755408216a70923fe047e409905a01d04b8819905003004c83fe044c409905c7ad002c0324c8a1ff0430b3f64044c204020c9202e97ad878807943a0324896204c86a7fc04084c204343bf040e374a86c070c07a)) (.step 65 (.step 23 (.sum 33 24 0x683c0158c3509318a570012430d4247e503ff81714ae012380eeb099039c6008200178a5c4351bc0b00683c9140341e4b20868da5b19d71d048e7e4e84c186a14304cbc0a1d00d07825868a3f0d468a3f43e14ae021a0150c21b03114a9400e65907a) (.step 78 (.sum 21 23 0x1c258ae0e02547e0482d0c40b82a0a0014c80ba09594170640580748a322594f8270230d84d41a1503c0b90e81515c0486a1903202b0d0328642f404) (.sum 22 23 0x78962501c01a43e1790106202e110140024c80c11f82306c1900b007c8a3212ca7c09c9411205a8781d90e8220ae08c1a8640640890d0324322690682e412))) (.step 57 (.sum 25 24 0x65c148e1c0a438fc90e85a1d2a0911741400799905e3072ece42e0b860b00d89140044b2355e1101c911874a94057b0783c261d08662b82630d400206411761a00050c80d812c24207a) (.step 57 (.sum 15 13 0x207280b5014202e202c4808509103c443a215c81a921a0866) (.step 57 (.step 78 (.sum 12 4 0xc2285a89c85c) (.step 23 (.sum 28 24 0x1a8048e1a80092412847e67ca07223b00500f8c4b63b2809c2094430d8f402c19f2c8a1d1641a06f24c8b0a84a20c5848441284c64dd7878c2f643a19f289640e706a15c306c1f1843446a643e40ec4a0a6fc02e) (.sum 22 23 0x78962501c0c84b2009320440501901927c09c9411206402c01f2289a41a179010324320c11f85a8781d90e8220ae08c1a82306c0890d01a43e0b92886202e))) (.sum 13 9 0x102b82840b280908261241c9869426)))))) (.sum 23 24 0x3d0d86841c2ce84923547e19082402d2e0f14350174c8d080b8f640b02521818040439c8044490384a2631800784020564022bacea4712840859d868f15088c821c12807a))) (.sum 20 18 0x3206cc849e32092578666040e4a44a024c84a05c6402cc8402324123206e190ae3248e19434944223202b2a07a))) (.step 60 (.sum 12 4 0xc2285a87885c) (.sum 12 2 0x87887a))) (.step 23 (.sum 19 18 0xc8174b48e96124651f80e641e85c96058330c192041ec4a64830650ea58283d422640546513116071307a) (.sum 21 22 0x19824fa48e7d0491911f8320d805cc833c2e44c0b06486025c0a76e0419f129778301902e3221d3e814064808cf4226a415191130e481c4187a))) (.sum 31 22 0x14b7c360b61c0921c2f08fc01e7932051c9a0f108fb02c64b2287022cf52283ef2a090b61c48e00456970010ad10070bc02a08b3d404407090d101c25088459e84b05b0e4340449681c8b3d00ac31b22011122d07a))))) (.step 21 (.sum 25 19 0xc9280dde1240324b620d02d04b10281f48200494c86a482e34580b041a0546ef48e07d20f24bd12acf08443138ae1bbe1a1b05038c4e84c64807a) (.step 42 (.sum 22 20 0x191130c84083842487d4100253214d05c7080b03243012d000e148e3840ac3206c53512a9a4221c22b870c3453103913426190150bd07a) (.step 57 (.sum 19 18 0x5203230921e82005321282e3202c328008d238c8158a06c140e49512a5211118ae2386899038ca131507a) (.step 57 (.sum 19 17 0xa07246124650400a642505c640583d0011a471902b140d89512a5211118ae23868c1038ca131507a) (.step 57 (.step 60 (.step 56 (.sum 22 23 0x8605aab4248664306610200d4c83311328a02c4c9049be400ab52384347e4080ac2306c6ac1c99e44af09089568ae55b0d0434a6691039ab0782241c11107a) (.step 51 (.step 48 (.step 23 (.sum 30 23 0x1144a6002290c1cd55092061171190a6f02e0429332002284424c3b00b17d2c86073555238011444c54e040ac9c6906c005652e17d2cc4a1728e198a9c08ae39aab0d2fa5944845333038ff164a0004511f8294507a) (.sum 22 19 0xb24007682484a02e021320944a26400b1280603201c9da48e3200ac4a06c4a1128428663b42b8ed434941120ec40e0d01e01407a)) (.step 23 (.sum 20 24 0x7a448fa0921fc305d82b7c47e054c8b902e7e408bb4a2fa02c3d0709c872fa48eb70603f44c54c0e0c87a3d44a7d4347c4a6bb4a09c878bb49e7d0ae) (.step 78 (.sum 19 22 0x3c158a43232124371282a3f00cc8a61385019142591902c320e00a1c8ca47568601e05c39038da240cc340a94c4f068643c0c8ae) (.sum 19 22 0x9e0d0a43232124371282a3f00cc8a61385019142591902c320e00a1c8ca47038601e05c390383c15ee4481986815298643c0c8ae)))) (.sum 19 16 0x320e4c82480a642505c64058c900192471902b190cc9512a5211190ae32868c1038c83c1507a))) (.step 60 (.sum 12 4 0x87885c85ac22) (.sum 12 2 0x87887a))) (.step 53 (.step 56 (.step 55 (.sum 19 16 0x7d80c641b92c153ec1001990c8168c81625c18890b8fb0109625254226494c61038c8350a87a) (.step 76 (.step 60 (.step 48 (.sum 19 21 0x6896c0810a21e0b8153044c8c13005321802d3202c308601b22a420c6b0608c8089512a5211304a62e0e4601a980381507a) (.step 59 (.sum 19 21 0xc876648112c248643c1944ca10c0962b80e643205a96058330c1920c4b48e3d895bd0892e1a194a64581c320acca3f1f87a) (.step 59 (.sum 19 23 0x321d992044b09219818321e0ca26508604b15c07321902d4b02c19860c90625a470cc043d895bd0892e1a194a64581c320acca3f1f87a) (.step 59 (.sum 19 23 0x690fbd2046409253818601e1ea260d0706415c09321a02d6402c3d86143063224729c04230ed39089921a304a65c81c940ad823f2a07a) (.step 105 (.step 65 (.step 40 (.step 106 (.sum 15 14 0xa26240840c0435102d0c301830a208815087640f09088e0240d2) (.step 78 (.sum 26 19 0xe7bc242010352b06404010932000d4b82010190a5a4a0a69c0af1ab05010090ca816410868c271583078107110a9a707263570d07c741a50912c876a082) (.step 103 (.step 58 (.sum 23 22 0x8383a1c40d4c838080353208ac4e012cb83880c8c252808ac6717482c89c05784814071219486c1022b8915ee1e0ba6135550726128680a7069c425914e082) (.step 58 (.sum 23 22 0x8383a1c40d4e918080353208ac4e012cb83880c8c252808ac6717482c89c05784814071219486c1022b8915ee1e0ba6135550726128680a7069c4259047082) (.step 58 (.sum 23 22 0x1e6070bd0d4e9180803532191c4e012cb817a0c8c2528191c6717482caaa0578481402f61943fc10647890db61e0ba6134d18726128680a7068bd259083874) (.step 107 (.step 108 (.sum 16 19 0x40d858d43c24342628703064a05a702c202b70501c324c1028744078a42248723c3464b24882) (.sum 21 24 0x15a6109513056124044c80c84b01527850860a0408462130562b8e081c8f02b0ca451501e8561ac144100ca020941c250844c802c0ae1a2512e80a940280d8)) (.sum 15 10 0x2067148e289843586121070298040b08280c34))))) (.sum 26 23 0x3cf44c10690100744c8117433a1d34220f3c1c079e408106928055f05a54c40b0c0302b0a8d2288340500a8c2581e7c3006d61d86c2c0e2a9509832c87210690d0e3a4ba00652e07db07a)))) (.sum 20 21 0x3c0c4a408640922e0722544c4a43e64050024c89405a6402c12c3072c186448e5702a2507018078de4221287633c04300d22a07a)) (.step 65 (.sum 18 23 0x50705102190922e1c8a44c0e180c8ae03321785a640b0543075061948e370f8e0820a1e25422330d054a639010782b151f8a87a) (.sum 12 4 0x882872c18c04))) (.sum 18 16 0x330319092330012860322b80cc8640b0cc18652392c4a95088cc3464348bc0e320aca87a)))))) (.step 60 (.sum 22 21 0x1902b521020e4072065008a444c32c26005cc87121681902c1490c0cb4180e41b8e440432f12b29c22033100324a683e1e01906a2901c04e07a) (.sum 12 2 0x87887a))) (.sum 21 22 0x4e800944088384941d238948984c41026015819320940b52c02c12a182ed060e6130838ae6f2256f1089078684a4a66b2070941a8940e07e07a))) (.step 51 (.step 60 (.step 78 (.sum 12 4 0x85ac2285c89c) (.step 23 (.sum 34 23 0x6a864841f5b5100860a2009205e67c198012684b8265891040cd7fd07061afc80b8b840e02b19affb0c8f6b7e0783307e1068064f5c462e10381c860a2006c6bbe312cb35ff444800d13132030510434c506e827060a2048e335ff419021e3a43e) (.sum 15 12 0x105c30106081070186441e0a0d08724965112204e1064))) (.step 60 (.sum 12 4 0x85ac2287885c) (.sum 12 2 0x87887a))) (.step 23 (.sum 26 21 0x4744671192c98540721ac10ca7fe41035801c00754c83ea80acfc802c0fc82583f248a61c906275105c33480b8e2f44a71791200824846035038b508663580190440402) (.step 47 (.step 78 (.sum 15 12 0x105c92c88390c32282041c204e105e18310170a0d1064) (.sum 15 12 0x105c92c88390c32282041c204e105e1830506a2241064)) (.sum 24 24 0x7e402300c040fc0920fe8961404322f94102800700264c82f902b4f602c53f40a0fec8abb685e50005c03f44210102e50044aa004480fc48e07e43462440e1bb86628006405f07a))))) (.sum 26 23 0x1924a006450c972709221be2b9e984100345320a6486a7d980b032205406492d972748e53250e208f02b202a1b0fb04b2a001088fb00722e4f0d133743e6d9d039aae4260c88190ba607a))))))))) (.sum 19 12 0x32830c81680a645705c6405833228660f2544af884432258ba072187a))))))))) (.step 41 (.step 22 (.step 43 (.sum 15 9 0x24066839014860a240410ac507860c140e) (.step 46 (.sum 21 13 0x12c14a6a0e09512002991a80520da080941706405812c163da061910784a87c19056) (.sum 20 11 0x1285c9441c2542200cc8af0520dc1012c4a1902c3dc0c3241e0c856))) (.step 22 (.step 43 (.sum 15 9 0x24061830d0720290c1448082158a0f140e) (.sum 22 16 0x1b0604a47e93107025430009322e80521290e87341001b2306402c2510204a44c33d030ae41e19108850856)) (.step 43 (.sum 15 9 0x240668383052029240410ac507860c140e) (.step 46 (.step 75 (.sum 21 15 0x322584a0b8f5c1c0fa0a06d0404a890014c8a2029033228640582543e0fa0b1250307d83c19056) (.step 75 (.sum 23 17 0x9240e4560b97ff0702e44b0264a045689003d323ed02905cc8a0268805c80b115a1f1724160b980867b0308860f05a056) (.sum 21 15 0x322584a0b8f5c1c0320a06d0404a890014c8a2029033228640582543e0fa0b1250307d83c19056))) (.step 75 (.sum 20 15 0xc8962544ad0c1c0cc141b4104a422014c8fa0520cc8a3202c2505c0cc164940c3ec1e19056) (.step 75 (.step 21 (.sum 22 16 0xc90989444a7c3070258960210412842201132226052097228c802c2501703202a097010e5c0c22707832056) (.step 72 (.sum 20 19 0x32426194304a44ae5c1c0c8960441094422024c8fa0523202b0cc8a6402c644084a05c320900cc046cc0c3ec1e19056) (.step 57 (.sum 21 16 0xca0309512a378380c8960da08129088029915e052066450c80b04a0b80cc1612c39125030af83c19056) (.step 57 (.sum 20 16 0x258722544ad0c1c0c8961b4104a422014c8fa0520cc8a3202c2505c0cc160cc0455c0c3ec1e19056) (.step 57 (.sum 21 20 0x192260650c0648fc3d44aa920e096258c80e47a42201a64640148320563243a12e452580b0c88103d05c0ca0b2a50389683c3ec06) (.step 45 (.step 48 (.sum 20 18 0x1f4a05cc4a6f41cb9072ad4105c86002cc8b909096052b902b0fc405cc245cc34b905ab94042940c1e41e0f056) (.sum 26 24 0x23f014a1104220ed90c076c44c422112913641c4d001c89f0c0603b13220d009001912e248602b1db11f8451c8a114625a83c02c3b6102108806041a10d10684a0860901111a40c1db12996f6426)) (.step 44 (.sum 19 14 0x1f6032544a43838c909be211014c8ae0b86416190163205a7d808fb030660f1740e) (.sum 23 20 0x1a9402e50c0b923f17244c91b8381722584c42c00a4c8bea0a42e40acb925305cc8a00d8805c80b1722040b94180b980813f0306a60f0dfc0e)))))))) (.sum 20 15 0xcc182544a85c1c0c896024104a422014c8960520cc8a3202c2505c0cc163040c25c1e0c856))))))) (.step 52 (.step 22 (.step 46 (.sum 21 12 0xca092331280d990644a04642e12c0b2328401a07a578294651201988c4ac0e) (.sum 21 11 0x650489581c06cc84642e12c0b0340f4af0528ca11233128c89400cc46)) (.step 22 (.step 40 (.step 44 (.step 84 (.sum 16 15 0x10a8185824862434242464224420240a602c407a0c321418805214143050) (.sum 16 15 0x10a8185824862434242464224420240a602c407a0c321418805214144050)) (.step 45 (.sum 28 16 0x284b82b7a05015bd43403f2cc8ab89c220f2d4445495c4a800fc2056f402cb04005201a4c4024e607a017c446549585a24e64a024e6412) (.step 46 (.sum 28 19 0x51644c028b430782a05c051643a02444c8b2dc42003644840215446782a448051647e3d7802c0e18c180b3d85825004120e18c8c11d641e1e384a03ab243e2ac041c) (.sum 31 17 0xea4b8072fe88817f8d0d0060c664435e542238f480a400703100bfc60161bb0f85a1f69387c0c6c90505fe30281bb0f85c0c6c89400d06907818d920c06364412)))) (.step 45 (.step 43 (.sum 22 15 0x44a040d0813a41201d322394220091010344a0601e93602c37b0604d8562450510305a5281484dc8c) (.sum 20 14 0x441e034c8f74226b44a824008c02c6b4202341800c466b05a044a0800522348c21856)) (.step 56 (.step 46 (.sum 27 22 0xa972091d8244c1d8286021501415c62402b8c43a05cc99177590881082422de3c14dc340b957a00b036960b062440e23388681fb81695c62271d820702fba8389c4506088725008ce4b6) (.step 44 (.sum 19 13 0x1740e4b830950f80a647c422190b0101e9282e3202c4a0b4c8148ca0a0cc8c) (.step 43 (.sum 24 22 0x7d41801943007d48c4a94804db43a0274c8b7842218cc2403244c06a07a4a905c03247e6cf02c4a944e254c344a905a4e20520ad8580644420c84a012a856572412) (.sum 26 22 0x199130033430158b2310ff48045950e80834c8dfb90880224b600192e00cc07a43fc17006647e9bbc0b10ff44e1cff09087fc3443fc16955c0525481000562c18047928058f856)))) (.step 46 (.sum 25 19 0x531019e387c0e8c300e8a1d01bb323a95890136484409e0c0745130eda82505902c1d760b07451f8a62838820414dc12101405283a950b83a248c) (.sum 23 16 0xc88243190707d21d00d4c852c8443e81c04aa0719002c10687d1ac1704182d0fa47e01988c191280516460a2c18))))) (.step 46 (.step 53 (.step 23 (.step 86 (.sum 27 19 0xe9c2b32a661f18964022cce8980db73212c0035166747e0c168806cbd04b0b3a1d275cc0e46dc81069321712c00160b33c3001240f568640b81902421a4cc48) (.sum 30 20 0x89d50725037c3e350d900863b544c0555b320d60606a18ed51f8182c440365c904a0fc143a386a3038bf90408290ae170d60602c0c76b0c003a74b8879740b8029e484265982b0a42bc48)) (.step 75 (.sum 28 22 0xf044c877843e35f04020b5441c04dfc8c05184c82b9a06a304444800f047e16b8c14582443a5a3040e37304041b9802e096948a304405c7c3802c0078430066e446096909600a04842afa426) (.step 75 (.step 86 (.sum 31 20 0x699b159292110f8b41a20100f9341c0ba639640947b32090100352644444806c0c12c901010e950d1e0718904c041b03005c0d819229322202e1f83802c0267588c05df50300f886420290f440) (.step 30 (.sum 28 23 0x1cf03cd557c3e3877402114a41c09c4cb206fccc8338006a6e57c4809a8096670043a842440e4d23c0426a002e09a848a6e5785c5a2002c00e7c3600e7c300d62c4200b54b8204cc00395e8ac0ba0412) (.sum 30 22 0x2b680f3312043e393f1008428641c0c3792c81aec4c8300b01a9b0c84480958e259805843a7e8c10391fa1c04256380b82563c8a6c32017155ba02c015b50d830de44200c812e06b2bc003a9a42b03086412))) (.sum 28 22 0xf044c877843e35f04020b5441c04dfc8c05184c82b9a06a304444800f047e03e6c14582443a5a3040e37304041b9802e096948a304405c7c3802c0078430066e446096909600a04842afa426)))) (.step 43 (.sum 18 14 0x650192c3e650499052033212c48f9080bc0e081e9285c640b19426321599404) (.step 77 (.step 44 (.step 75 (.sum 23 16 0xde87c3e81a9322081098583e88702580b23f0290034c84c68915710817704d20007a0c891498c170aa42b064096) (.step 75 (.step 86 (.sum 22 15 0x6f43e1901a80c410106160c84382582b22605200d321374489b90812c09a3501e93705c0a215864426) (.step 23 (.sum 20 15 0x324061a4103a858c6052024c84a4489402e9409a9207a4a05c218560a40205440324044a43e) (.step 21 (.sum 25 19 0x2ef0a07d00d4b98410280c2c1f410e02ee1589da052007a6427ed12038c05d2d009a07d04b1cf81e81f49149fb05c33c42b05c60a890c80822b43e) (.sum 24 19 0xcc2841c06a8164103fd8588384380190acaaa0520014c885d44815e82ec0809a1070967fd07a10748a85d05c4168562e302b3c440402543e)))) (.sum 21 17 0x15c16170351bd0f8480b05c4384b0163e014806990cb448eb2102282686212c3d07a18a4532c170450ac4cc18))) (.step 75 (.sum 22 15 0x3c09635d0f82c402470148074c835d120ea400a790801c07a0f1228d705c3c00b04585601711822058) (.step 75 (.step 88 (.sum 20 13 0x5a0b04643e044025e052024c846448ae4008c4200807a4605c1605600c4615858) (.step 88 (.step 21 (.sum 25 16 0xe74152b890f832080453a41c02726463c9120c7481d5604200e760b0e102c31e40b82584040962591b590600c8908384096) (.sum 26 20 0x73a158b5a43e15e100831e41c01613201cec8a9b9112018f40e1ce81a955642015af0583458b09b90170ad702b03e901041a4b2103706015e4841450258e74438)) (.step 50 (.step 86 (.sum 28 22 0x2c44164a0447e8f2843ec560402a0b60ac199806807344c87d3443a5bf84484a04064ace04202502430099e87a00b14885bf805c0cda8b0217e056016240419d2426315848400b10963b16058) (.step 42 (.step 21 (.sum 24 22 0x3a689a23a054b6143e5f04020448680594c808943aad844823a06485842011d43035602a06287a280c8aad805c33b8b0283856280c042a7c2617c4842808961ab058) (.sum 24 22 0x9c06a6f6054ab043e6f84021384380564c87e002bbe84486f606481042037b4308b240811087a1f848abe805c2e48b021f0561f840444e4261be4841f80961f8058)) (.step 21 (.sum 28 23 0x72444373e4b293c247e44ba40249a802a00720ac2983c1c05e04c80e5c09a531640ac84c448088944669f8420452a4c4d8ec05463a640e373e48ac84c05c1e348b0642606a2295432348a438373e096) (.sum 32 23 0x511c8560387a4847937847e4d7fc4382e4d04022b4b80ac2594cc1c060b24c8211524048454802bc6b7444815f36c3084c584200b1d04b64d50b05442d0540e2115248ac6b7405c083e38b0635ba06a2be6d0640a88c44221152096)))) (.step 86 (.sum 19 13 0x300ac4a87cc81480a6425448bc80129080243d2505c011602e15812130b858) (.step 65 (.step 23 (.sum 28 18 0x1b5440a69243e97b302e5938402076fc16329106805f04c8417044811f9052027ac285ac30ac020b4b8417005c329102c7ca440e652243a5938082024c058) (.step 30 (.sum 27 23 0x1cb52d91bce1f106d07a479a80426b01a902181e1358438050599040870d9b68e2443b409a0cd00a440870c0f3dc56026b48a6da30b8570d01075ae07026b096135805d80382083942421caf058) (.sum 29 21 0x2fc4b86b5c61f2ed341e8fab0804527806a527821c01f9b320639186d7ba8c48bd1304d44c4c1495e41158149e48abdd442e2e6390114d9381c149e096293c0174f7c0208c722078156e858))) (.step 65 (.step 51 (.step 42 (.sum 17 20 0xa033c151f87c40682a0e07108199048663e243d080f86030ac42531e170216050560a020d281e899cc08) (.step 21 (.sum 24 23 0x3b502a79a47e41040a78e43821f41c06444235c09603a4c8206866f284482514161c24326384200c80ac4d241235c48af2805c1770b079406a35c4b20c84a0b1e054384064) (.sum 32 23 0x7024b835ec447e5c11002b88e784381395dc1c013cc4421f95409601d504c80475b866bed3c44822440416079624323c75842014dec0ac26b5a4121f95448abed3c05c07bac8b05f69e06a1f9544b214dec4a0451880540f2c4064))) (.step 21 (.sum 27 21 0xc84b6c42887c2bc10088f060e100406805bc99080210ea106224106802a84f084006402b06018330c4e48a84180b87fee2c1cdf2090c4e4b27d6484c0a2921062704b59c6082) (.sum 23 18 0x12c015b9043e1908041b30700d2643904482588009c10809603309648a7200b847e2c0f92090964b244c84c0c92104b04b44a082))) (.step 23 (.step 30 (.sum 31 20 0x6228885ace1d0fa51c7017466ac4020c67496c62f681a024f0a6414a0c436737a6890a50600f18bda21d14a0c4304e550158587fa1e9cde982e062f68b0314960ac0389510070a024208525058) (.sum 30 21 0xe84261fcc91f9b1ebc3e866b00b9468c4022a9541487f3244c04923320a6e5c366ceef1200f13c401f5890e83f994302cc7e2b0fe6407a6ceee17000e806a1d7b0158061d4b6122492114dcb03c)) (.step 30 (.sum 32 22 0x7f48442e67f943e2b26802ea127e4026116a4040ba074c839e59436e67f944873cb203c15d8e4b639e59430758050ac2dce807a0ac9a48ae67f905c0ac9a0b05dff9856ac9a009a4da020821ed984840ac9a09604148858) (.sum 28 22 0xb642691d4c3e272002e570e402307505204ab4b6055dcc84500c36e180c484fac4388a0103c4e568ac45b407a09c848ae18085c27d606a1fc485658084b2012dc40140248409c809614a1858))))))))) (.step 88 (.sum 20 13 0x5a0b04643e044025e052024c846448ae4008c4200807a4605c1605600c4615858) (.step 88 (.sum 23 21 0x2f41c0968fc9530f8642011a90520320d004f3203ea1d542c48096899ad908012e1803241619016150a1700c81604b0562bc8300c92106404b0c6c0e) (.step 21 (.sum 21 15 0x860a9bc87ca60520326437912228801364201003d12d229bc0b84b0b02282b0c70609612c1f858) (.sum 22 17 0x8606a4310e19743eab0148c902b02d322a34487e9003b44203e21e8ab48aa8c170898b01fa1588d4182ac25807858))))))) (.step 86 (.sum 21 15 0xfa2b23287d0689a642011ed0701a990af43a2bc341a9122578414440e3ea081a8170af05819446) (.step 44 (.sum 24 18 0xfa40aa8543e83409a25840241441c0594c857843a2bc06850d448cd6420da940e6d641050d05c2bc02c00cc460fa4421f40ac1b5858) (.step 30 (.sum 29 20 0x6fba5b42ef70f8cc7e13457354023203a0e02cff320885487422150680ffde1b31e4f122e28a8401ffbc30531ce070ffdc0f18f270b8221502c064002c056551080f0a90867138ac) (.sum 19 16 0x1984c950f9f44d1541c02990c80f0ca1c194367c89129080ba073ec007c0b8321a8642c190ac))))))) (.step 23 (.step 72 (.sum 19 14 0x9a0e0cc306f0b8c90e80e64190683205c64241ea1122c0e96058df129920432426) (.step 75 (.sum 28 20 0x34c444293ec340a0d41c612c05cc25843a03084c8612c06808644885cfa02e00a3446394840e0c8348accd502c612c44a08644a025f2c2414e70960864404527d090399d426) (.step 75 (.step 78 (.sum 35 21 0x1238c460d3a4886800bc9b0c001f6f242005e4d47e3651aa0b8dabfdd0e809d3226400c3b74403651aa0d0da9e880b85761203d005e4d4c6892c5e1386ca3540b0d946aa2509b1ce4a0000e0e97015d7f911069d240480a2f8a412) (.step 55 (.step 48 (.sum 20 16 0x2cc481943437c3e9643a01cc84b0687d02e1f07a09c0e8b09c7d02c2c860194240c86e3209032426) (.sum 20 21 0xf4101843406c303d0600d47e2e40c8743a024c81a4083d0684a02e0d4c63d4060541c9402c3d44a184243d4041e86e3009057426)) (.step 86 (.sum 26 17 0x22bc1c357d0d205643e57de2b2016400e1210e81194c870901a1ef002e01472e117b40e5fc8271c2402c22a21b977dc126af8240d5f4a0) (.step 54 (.step 87 (.sum 19 16 0x3115c430d12a1f080ac66800e50e80a641c8685e05c0a1e82c361409c44058641ba4a0921090) (.step 57 (.sum 31 19 0x7471100b41b61a4012c43e48cb0801bc1010e80f56264378200680087097131e180b83f5983d16e0d4065de281382dc1a2b9bc100160514006e2dc1a0e4cc70104968368480eb684a0) (.step 57 (.sum 30 21 0x4414c643c230d00220c305293d0f8c2d1072010452e3d5e643a030ad320016b4b67a34a1a2747102e213241e8321286ca1d5827061688ae86b940b0044147e0ed461b9747f41287844240ac354a0) (.step 57 (.step 51 (.step 21 (.sum 23 20 0x340544010c07221f19a400698874051322002040a6068030838c600b864c3306809c1a112c343229f401620047e44780cbd01ca602092004c6) (.sum 21 19 0xd00acec8603c43e522004a10e810991d84080f0340510725005c548662e44b17322b20058ec47e70e034f81cbec824ec4c6)) (.sum 21 16 0x292121490d09487c7a866642004d90e8049909b068600170d81e8da0d8ec09c840160c81b924824a4090)) (.sum 22 20 0x208270f48ae3350c09143e085002ad43a03d323344082261a00541c9b00b87b86c83c1c90502c6691f85b06e83d013f84183d22b19a4c6))))) (.step 87 (.sum 21 17 0x2841c2521a6f10f8d01591a400de21d0413202588cde068b90172dd0396415cde02c4fc376b904928120944a0) (.step 57 (.sum 28 21 0x29d4c6014ec30611b43e20800acbb504006ce443a02be4c801be4843523868610202e01494404100406092c09c20800ae292e02c029d47e2f1986e410007298804120bf586c098a4a0) (.step 57 (.sum 24 20 0xf4c6007c3089343e3c70acf60400aa043a03c4c800a48454886899c02e78e07264540e1fe09c3c70ae40c02c00f47e5cf86eaaa41213c86c0284a0) (.step 57 (.step 21 (.sum 22 19 0xc40a03110b1c43e1582b05041cc710e8204c80b71198e0688d80b89d43455d0389202a36c2b98e02c4e82405886e5e1049844a0) (.step 53 (.sum 21 20 0x13a6304f0c16e87c960ac82a001390200c9906443a13a3f2840b8f4844a8c0e41415a582b95380c2dc1c0f4352a61c9168241e86c) (.sum 19 18 0x521c4a43e641599100012640506a4005d5108a82074c02b6415c1b2295e031a41c0d12cc81c882091506c))) (.step 21 (.sum 32 23 0x4084b8035a44840283b43061a3c43e050764c62bad2c0066ab243a030ae4c8152a009030d1e068631a402e0a950434239b240e165de8963401c072165dec8a8a49802c0507647e0ccce06e4a5fac04603674180f16502a17fe04a0) (.step 48 (.sum 19 17 0x7896761384b0fa6a0000cc86005c361e828362482b630e41f228c8164d860260dce50115a0c4dc48) (.sum 26 23 0x59143e517703072dc30396d0e88020ac06412101ce4c810052d8e5b44c450c182817422416e0acb6089659781c8b60c8ab6080b114344a396d1f8a04c1c86fb013384c1849700b8a414a0))))))))))) (.sum 34 23 0x12c0c4c62ec0ad0d0096064301bc2b504812c0c47e5f81241730ec9e43a02ed5d3200c8084845f81241a009ac0c165ed08c0b800c474b81fe11703801e6bc401a9f182586a7c648ac9fd840b17e04944a1582752809ac8542432d32f06176056090)))) (.step 72 (.sum 20 17 0xcc4625c304b0909f05c6443a074c8320689640864406da4226f40e6402c9f44a644a04841c6440432426) (.step 75 (.sum 38 22 0xebf01110b259214340332a3f0a1ffe9fc05c907b3510e81244ca4c800716112e120f66a0680997eba0b845924140a6f79c910895795d940e0ef419d22a10380602c0ef419c259ffe9fc44a24946792809ddb9841c019c9912d84cbf5d404592c9082401ee3e9442) (.step 75 (.step 54 (.step 42 (.step 45 (.sum 27 24 0xdd580c553d0d05c8218037f8962a4c82564c10e816e2640abc06c59300d05c811306ff01704b342448a081c5c801501bfe45455202c4be481164c112884e250072641cb2600b4999901154f048084e442) (.sum 20 23 0x2e4123a4343043018896f005ca643a024c82306c53068a605a3a424624186005418c8ad802cc04084a44a45c062a41c604c65e4047409094422)) (.step 57 (.sum 30 24 0xf712d8b02444442c3d0d051984c41b1262598cc405cc66210e81a144c81bbb30198cc40685a7581c8475002e11a0d090319840e1b12722b3dea02c146601518cc444a302c1280c45641c302c102828cc432858782400658442) (.step 57 (.sum 31 24 0x3e5896c58ad52c8b09ca1a0d7c84c41267412c745b8171d16e21d0127a4c83a2dc0d0794aa1c833dec1700d36440245c284847c41038499d24541e5602c1af900a8745b91281ccc25001fcb41c19c968181af910c96139048107e340a) (.step 57 (.step 45 (.step 51 (.step 48 (.sum 26 22 0xefa1b0e4a44c61b9020b1f09639291f9dbb43a05273204390661ee21a01624842c7c0b936640e00db1007254302c7d22b7f302ca25d049ff3c4a17d528108286085741cb07605a) (.sum 31 24 0x7aa805c007092e024ea21a32a52422164bd12c8a4811f9149021d0132c4c81f42483836b001b0af8fe0324d424bc10ef881c452410c15de50300b25ec8a74874058ed3510483744225049d44a08a480810a30981c849d40482292044c)) (.sum 21 18 0x4c0d8d64001e43310625990874084c81620e1901a07c05d0440e3021110722b200587c4129422502b019900e52805a)) (.step 55 (.sum 20 22 0x1944c324080cc34190969505c4b43a024c819068944220cc244740e1947e0cc301948a7d02c9505a4b4062a41c3143e640722586e19090) (.step 87 (.sum 32 24 0x3c5341c0115a484104c002e4d617c34041300964878205c9290b43a027bf4c81fc9306c48782068151204024878244a14b70c2438aa70ae01a0747e00d03c300413048a788d502c01a0744c02177446218eb86e71b704a29ac2f09024ab0404) (.step 78 (.sum 12 4 0xc2285c89c85a) (.step 50 (.sum 23 24 0x7c05d4590203621a0cf8966640b8a510e80926410c06c0308043b1071992112940645288fc5290c0032420cfc8a894058cc8168da60306c4246000e51512886c04803e40e) (.step 49 (.step 56 (.sum 24 23 0x241299c4082f84342648ae131070f8743a0194c80014405f506800240293541c093c2472609c39d47e2674305f502c4c405ae560624c94064c907270540e5f00904ce44c) (.sum 26 22 0x21025891240810c90d04320ae0d400b9d0e43a00f9320a0c06834490711b444897302708f647e09130c008448a30700b046d07074e018812e86e1c901c8f1340e219024048944c)) (.step 51 (.step 56 (.step 53 (.sum 20 23 0x689622434220ae1a44a3047e024c8044266044c8c4122a41cc04085e072304302306c06c8a6402ca605a57c067643a3007094422440902306a) (.step 21 (.sum 21 21 0x206e090350300a848894044c822c332a11322c8245441ca82042d81c8a886036c8a640162f0168ff80c4c43a1c0384a1088e08fc36896) (.sum 22 21 0x4c02b1181a80c400021128064c81a41992044c6c10487e41c901021260722410c05cc8a4b00b12005a3270184a43a1281c1bc4223591f85c896))) (.sum 22 23 0x1c06cb111200c43405f0c81844a0302b8044c80a81987782e2a3048ab0701321c85e4b20ad228c802ca502702f0641f10e82b0961bf0107c47e0602409b07a)) (.sum 21 16 0xba123001882e8690a05c4fc33009321240d892412252252480b1800b4c8400190375510885c1203607a)))))))) (.step 47 (.step 45 (.step 48 (.sum 26 19 0x96c1633492c804d44090d017931405a0e610e806c4c823e41c81cc06811192101ec82e1ef81808b607a09080b0b5644a46c928067641801d81b081e410) (.sum 24 21 0xe64082504042b2060db005e35544c37343a0374c809b82e11907200f0681ec4843cd42627807a35547e4fa02c1aac302b244a7b04a007dc1854642211e06c)) (.step 55 (.sum 15 13 0x44105869817a82e543a50d14169612502c40dc90984365090) (.step 56 (.step 51 (.step 53 (.sum 19 22 0xc23f17072228685d2ca302f1541c76874053208a121186a94845801686a1f18070ee810c509aa016184302e830461b110483044c) (.sum 20 20 0x986c2e0722e4b28c05e2a41c3243a024c80786a4147e944227c05a0943e1f070ee408624266402c304302e418198666044c)) (.sum 28 23 0x144b874f2072034843474f24b21b6a05e157a41c1e6e43a01164c82e2e06e1e6e47e4b20422436805a07b843e10da070d38240803484a02f17866352002c17a443074f2418352006c06900902f4844c)) (.step 53 (.step 50 (.sum 20 22 0x1bc182e07215434534b20906a8c05e5c43a024c8624264a47e0f0700541c1205a1282ec94084e05c8e02c1dc30154242306c2a0903b064) (.step 78 (.sum 15 12 0x20f441c9259105e813841c04170c3220c90170a080c18) (.sum 15 12 0x889041c9259105e813841c0417107a18644190a080c18))) (.step 86 (.sum 29 22 0x11b382c8af50720d3521a282a92c90d52821d8e005e27d621d013ed3200142970725f47e392f8380d63921022b30d422b3448056d417161e41eb4d920b84eed0ac3ba0a0c045661b069a8120f0a24a0) (.sum 33 22 0x26230838769f50725b6e425904a23513288ea00bc001cf43a0606da6404937d099012ea8fc6e0e8070004e7242100f4c1a900f4c890201e982e122ca25b4defe817004cb897009446c302b405e0c0b7bd01b15ac801588b7e44a0)))))) (.step 51 (.step 78 (.sum 25 21 0x24b836903d19e10d00a89400ff8664d002e4d010e80889906120724d00344969010c4405c624424ef704e001122b2e40589a044a62021300102587040d8cf0090) (.step 50 (.step 55 (.sum 20 21 0xe06e01418064347c408268660c43e3e43a024c8120720c4229a4041102e064240841c3e47e7002c1f430704263e064664060c090) (.sum 21 21 0x1847c4e60c03d0d26c8104d06c0f21f26d0e80a990c70720f2114710105505c0f4240a20e26d1fa300584dc3065a1326c190540dc1e090)) (.step 48 (.step 65 (.sum 17 17 0xc448203d090d050cc4082221d3018040d04c0410170909201381c7c0645100b0112c4090) (.step 65 (.step 21 (.sum 15 15 0x2258a1a205420552178e02142440c841c8a190c8a405850422052090) (.step 49 (.sum 29 22 0x697110d20622f0ae1a2772d120abdc83940ec43a4ee5830011812d940ec0d03c574040d218171535f093bd6e13801ab072026f25001899229721c058062609628dc84106901029785612000d64c8) (.step 53 (.sum 22 18 0x581e9e40606721781906c709298124c83841abd0c043200b90c09c6781c9e444828b22b8402ca690f9d008228a25b60418) (.sum 24 24 0x44a015607a0084340064303c202b1d685e4d40620a489689c42200e4c84d44381dac0400202e1de44a00c47e1320720044b60a4c8a2a402c1de05c27006a28242601009000c44c)))) (.sum 12 4 0xc18c04872882))) (.step 86 (.sum 25 24 0x8d0563da92f03f086844e4303af6053da90891388740444c866920c12901c8d5f80834c06c26420e04f1039ed40c1896c08105e452de80b03f080400c4b8105c4b22711f87e012089c44c) (.sum 27 23 0x1d20b8b8f25e080fc34131f860b51d029890211131f43a02d0990703f060e420391d6d40415460d83e6d070c0c456241f060a70a8102a8c0b101420100c44b81a028944c7d1f880f848131f44c))))) (.step 45 (.step 48 (.sum 22 19 0x128663aa17830896fd01694043a0493215a0602801a13cc042180b81a4400f106030c8a5f00b29a44a6110382041c0d12801a06c) (.sum 22 18 0x2581b1ce85e1c225a500606410e8104c8c41088c80683530103202e47e199904181c322b2002c94112a9c40e3b10712c410)) (.step 50 (.step 65 (.step 56 (.sum 17 17 0x38661218210d0484c606c2038410e90810806832022109200b440822032400b0c80d0090) (.sum 38 23 0x68b93444008939f0c0370755434002fbdd2e0ad661206ce0d2e90170e51cb843a024062d3201b3ccc41c2c17090198973ba940e16c71850100449cf0643834ba41c008939e4420287e65228d5e47602c0a1f9900b866f4a94a00287e64258e51cb847e1b83aa824005fdaac46)) (.step 65 (.sum 19 20 0x4a0d8190d0ca134a05c4a87405320c82f174042e83128168b839250547c058c619a5211300822a838951f8604806424) (.sum 12 4 0xc18c04872882))) (.sum 21 20 0x62120310d12c8209405c2521d009320c80c8ae054c802f1f01b1288444a47e4a02d0c90c98881c7c02c6420534e1985483818090))))))))) (.step 86 (.sum 27 18 0x57a5c1cb6434cd660b9ad4d0e8222a6435a9868096088d884d08a604207057842663ce05824ea1b3359a2542364a063d48387919031cb60483b920ac) (.step 42 (.step 45 (.sum 31 23 0x1274d04850b0a18034eb0963b886808fbfe50e82607a640a7d94423eff90d050b081500db0a423d5ab42294a7681df169016869d6017034eb48a58f6a05800fce1b3e2d22251ff224a02caf6838107b12d8a1612261d38a0ac) (.step 21 (.sum 21 21 0xa02a0f21801e259c80b85043a022641e1020500d03c0541e2264a1088b881c144044121301f229900580cc064a225151070288185005a) (.sum 20 21 0xa02b14430028967205c2843a024c85040814068280542844c944222e40e0a4044642602c8a6402c07c064a44a2a41c0a40c2805a))) (.step 57 (.sum 25 22 0x46081c528054294262075e258c260b83bb43a01926437150283bb0d005282e14a21921ad08a2b580048f4060ebe45193c0b05d90d861344a24e250049d21026581870b872) (.step 57 (.sum 24 22 0x23040e5280545284c41d789661305c3bb43a0324c8b48c0a1dd86805282e29443286b4227d2c0070b8721d7c8a64f02c2ec86c61344a49c4a012748483e40c27ccb2) (.step 57 (.step 45 (.step 48 (.step 30 (.sum 29 23 0x73c0f001cf86000e7c36372bc30026a02584099800670043a037e66450ebc16867000d026a002e2691e020358b1081740824842440e04d4245168800b0016a970d557c4a1c3ba50027132c82294838395e8ac) (.sum 31 22 0x56d01e0056d436361900c00958e2583595e001805843a035d8991387a016860160340958e02e23f438080c37910818432091fa3040e04ac7914556e80b0019025c3312044a1c9f89400c3792c8214320e0ea690ac)) (.step 21 (.sum 30 23 0x2e7c02a05dc10c03fb8c0610ee625803b64b8138810e80d144c80bb811f80fa0068115592f2cf264221770102199de0604075103843b9c8a47a180b09bdc4a2552211289bdc4a020dc81c8d38e41c0bb811309bdc0ac) (.sum 33 20 0x3f24a5b08bf7a0b878ddf12c03552cb80655ae6420bbc60ac30c2a0d94472e42201356e4210363d289f292481c3c6efc8a6cad4816511cb816a88e5c8949d8884a025e770391a22910706d37d9649bc1b0ac))) (.step 55 (.sum 20 18 0x2840c168967c05c3243a024c83205a1906894422144002806e3840e16c8a6402c0f06c4a44a5a07243c062a41c) (.step 87 (.sum 18 11 0xc8ae4a1700cc8321ba542265000bc0e4b12994122b070c8ac) (.step 21 (.sum 18 15 0xc401e2b8d85c03320506e140aa042229000a40e150f8dc4a05280b4122507078ac) (.step 53 (.step 56 (.step 65 (.step 48 (.sum 18 22 0xa0acf49e14258f082290e8a05a03320ac1c51020506a150c25422281c1d40e15229902c4b128f4a0461c8cc062e180a44c) (.sum 19 22 0x50381e49e1912c78208521d1405a029905507142040f02b1486129088523f3a40e19914c80b0da251e4a0460e45b018a26307060)) (.step 65 (.step 48 (.sum 21 19 0x86180320d82589625a00013320bd838644080ca18535088640e08d41212e453840b14d8946442612c391c20ac6498ca6082) (.sum 18 20 0x141c02896150e8a05a03320ac1c51020a44c150c25422151f8e4120b229902c37128f4260a1c8782b0e180e082)) (.step 76 (.step 47 (.step 48 (.sum 22 24 0x900a3040821c240438ae6710491843a438168064c86682607b41c2301a9180706c90888c43008c2582348a4600b0de44a9d0181130723c101843c34005101184c6) (.step 102 (.step 109 (.step 58 (.sum 20 23 0x128742a41c180900b05e6f4c64a47e4a43a9405a024c80c434b94126340619096218da37c30944221948a6402c0c0aede4086987225070c40cc) (.step 58 (.sum 20 23 0x128742a41c180901d85e6f4c64a47e4a43a9405a024c80c434a6c1250c06190960f0da37c30944221948a6402c0c0aede4086987225070c40cc) (.step 58 (.sum 27 23 0x44a90f8c4220e12b202b40a098c6cf11f8d9e21d145005a02d499033302b06662090bb5c06144512c2ec01d0814218257a4221445914a2280b19de20740a040843100e4333128028a038004e4b8) (.step 103 (.sum 15 17 0x20ce21204178a63205a1868d048a03087451b430c121108ae481021c883840cc) (.sum 27 22 0x4e2226192641c0ccb12c36783384e20382ea043e695c0b45c19038c4e209096cc06076c0e802592e0c4e05604e2430c69c8441997228ccb016189c4a018380e44e210200d626409c402b))))) (.sum 27 23 0xd2e09ede0e15f50da2e5298c2e3b1f85c761d16f005a01e999001f82b05cce090bd402b174c12c5de91285ca61845e4422174c914ba600b0b8f20c2e52408174c0e401f92805cd4380b1b8cc)) (.sum 19 15 0x33018aa0e3040e02990c8330c8158c8966493c9418252110cc8a6405895128c83932402))) (.step 48 (.sum 21 19 0x86180c88101906c25a091c20ac099903e8962f60e0c81c29a84419430532070fb229c2058a6c4a5782f2261c89680c324c6) (.sum 19 21 0xa0705081050168f2090a43a1e05605320644b1541c28898291fa52110a4303881c3322990161b44a3c0bc8c1c8b60307060))) (.sum 19 16 0x4b05632259924f3785c039907f0737a11194269081c3322a581637c4a64940321ca584c19082)))) (.step 76 (.step 47 (.step 78 (.sum 32 24 0x9bcb80f28743e077b609016a450701423b4c40bc76c125a91405c11a9143a0112c4b68248e89c00b504c80794386a2eb7e4b214c3802e02aaf4020530e48a1c57b82c1763a05e208018980280a47e0a11dc3203bdb4341f14d87a0530e096) (.step 65 (.step 50 (.step 48 (.sum 20 21 0x6f0601209001cc82e8ae3106437c3a068708909c8788262408258ac18c301f02e8944837c7e60c0e4305eca8983e0721e87a09434) (.sum 20 21 0x10c302541c6c43e044c8640ae60c9e2843a070703c02b21064640ac4240845c061782e2847ed0c0e1c0606c4227487260c0260882)) (.sum 21 20 0x6060073204b15c2543e0961d1761c2a21381302b12e190962b0960c83802ebb22404b1f84581c1205e08c4c2592c8a10f426406)) (.step 65 (.step 51 (.sum 24 19 0x14b87218ae38440038c02e38a4a60da066dd041238a07039f02b74b8ac04b4c8e2844838a47e10207a6f509c7180726ba08273343e02a4a0) (.sum 20 17 0x258666449e190966f05c4b02b6f05a5e4123f41c034c832426de4221948a9602c6440219072900826f43e)) (.step 110 (.step 109 (.step 111 (.step 112 (.step 113 (.sum 21 23 0x19090541c432090078570a92901512c0e0de0e04e0550c090810288dc150700ce1c82905cb70da056450092d99d0bd5e098716092041e83286802402) (.step 114 (.sum 24 24 0x804840124c81580901c24a408005c0400de08005a0708960e14300564b61418dc1c20e413687208b82e6ad0da051404070c8a1c24c2a4485ebe6098729c124cd07a0ac434256402) (.sum 15 20 0xc87c309104808ae21c830cb06f609c291c438846e24b2205c8368816305e8130904983d1434))) (.sum 15 20 0xc87c30912592090291c22b861960dec138530087008dc205c8368816305e8130904983d1434)) (.step 48 (.sum 20 17 0x64060014c819090258ae250de190ac1a09c190dc320721902e64448340da4b05e960987d4124f07a0cc34) (.sum 19 18 0x1921f024c8640e589088c8158c8dc5c81c330606417180603212c201e8ca456402c32804652799209184ba))) (.sum 24 16 0x860dc0384c881842281843e1e48966e80da14602e484c0010041c1e4c8aaf002c46c02b1e00720c006c290c0441e426)) (.step 109 (.step 115 (.step 111 (.step 116 (.sum 20 21 0x302e6c090018ae1c05c7643a1c05a7e09c1e0e63b06aa80e8120de34c24064b23b02c8b05e33098024840244636434184020c0da) (.sum 20 15 0x7209c1902e258ae258ac324087d0e84b400258dc01cc8324b222c0e0607aa98dee143e3202b)) (.step 51 (.step 48 (.sum 14 15 0xc0481e88ae91220da8272c12424206030d08e6817882e21c9066) (.sum 19 18 0xca5062422c8058c81c8c0300c8e6300b464258403d1902b9487c09320660c1948a1905cb903992511949e)) (.sum 20 18 0x4b02b258ae258ac4b43a190703409c310de644481906a024c8960823e8661902c8e41cc8400c440e1947e320dc))) (.step 50 (.step 51 (.step 48 (.sum 22 20 0x6f0182244480681c21e4122582b8de43a89027188408430178064c81200a8624303791f87c02e32a198f8072310190960ac1e81e89c0da) (.step 117 (.step 118 (.sum 24 20 0x34026ddcba24407024902e4880ec0b107a24440012243202fcc8dbb4482444c44948ae1270ea24e02b4954a2492072001c4044040e4948ac232860) (.sum 19 20 0x34890af0192815a0c126415cc10e8d25d30064049904639b00763047e308606908a020e388728c81cc82b21e000682e)) (.step 119 (.sum 20 20 0x1a4ba30070118ea320ae260ee3043a1307aa609c024c8da4482502b3047e1e82e09c8a2eca2468724640e320ac098962085e) (.sum 21 21 0x190ea3e87732102120844578ae3221d1e92e8c80c8064c8192181f40b0c80566447e0c81719112098838320725e20715e2b35280016060)))) (.sum 20 20 0x29866784481e070480e6320ae5e43a8c09c584080a06a024c8960820a06c164304a47e6402bc440ec84002c064320acba41c)) (.sum 25 21 0x8402ada22415b41c01bf1cc26e0ae13421d518827060a0c8182c3211c83d006932025810426847e00222107540ac6fc81c08b40030725905490f84ec15830702e))) (.sum 38 22 0x11b8fd2d812826a0dc7c1aae10f8b354aa896479d4320ac7c1aae43a1f06ab81c08a96b382e0b78793211f06ab844804e8d833212446ea07207221941b0b354aac8aac329140b0afbc794120047dd72e0a43b27cb271478303683805c50ac3ac7c610087c1aae47e)))))) (.step 51 (.step 48 (.sum 24 19 0x43402021c408368aee17c483200668de02b35c02e061cc80e341c5ac412e17c3ea8440e0d748a65905e0d709678f07235c06c8368ace17860) (.sum 19 21 0x344c3212c19020a2533644815808511f812640541c1c0c0780ad4e093643e7081c65228941733872c8058070c088383405e)) (.sum 23 20 0x10b0cc4a1311bc22412805c4b00569410280c26403c41c128865b121786f01737843e7d881c4fb22a58016136c0427d12c7101c825036128070))) (.sum 19 15 0x640ad924f0c8964a0b805320aa0e4a42264130c103866453202c4a894c9280c8390cc06))) (.sum 22 18 0x127018fa0ae1422597243e0293203006e9b00ad72438b9108a2440078103850c8a2e41a88906c2681c830418349070fa0ac)))))) (.step 47 (.step 21 (.sum 24 22 0xfc4840f805407a4c407e47e3ba05c07e43a0244c888885e10502a2d087203d43277442241fc18117896117c8a41402c04a06c3ba44a3f04a018cc1023c40c3e84b2) (.step 49 (.sum 22 21 0x6cb60670c0154849d6188878680342b14243a02b320c6c0431a0acc68727070703347e43d0f99c42625a1b05aca0a710418d02c0cd1328340e) (.step 53 (.step 56 (.step 50 (.step 45 (.sum 29 24 0x70017006830c03b4c9087efe0901579a08137bd0889bde0b43f7f43401a08320108532238ac0bc825e82b223743903ed025806828fc034143a129ec3d03ed12289bde894b6174a001b96210fb400b0abc596401594b8) (.step 48 (.sum 20 21 0xa02b144300a41094422280641406a024c80a05e2805a028963840e280702843a52c0802c8a4a44a2a41c464266402c02cb22e060) (.sum 20 21 0x285e144300a410944222806414070024c80e0602805a078963840e1447e1443a5040807c8a1e02b3644a2a41c464266402c07c04))) (.step 65 (.step 48 (.sum 25 19 0x40baed00bc298c8414e0480aa12f950582014e43400de640a780acf8f0e4528c1800065c164a1e858510415444a53ba500550180f93964139424) (.step 59 (.sum 25 22 0x23f0ec83405e29060423661802ee8fc56ac1c0bba2620d02b02ee84c06acc805dc158d481c82ee8300bbc300bba1d15170391b38948344a08d9a1105dc0b04659640324b8) (.step 59 (.sum 25 22 0x23f0ec83405e29060423661802ee8fc56ac1c0bba2620d02b02ee84c06acc805dc1588ca1c80af8300bbc300bba1d19950391b38948344a08d9a1105dc0b04659640324b8) (.step 59 (.sum 21 23 0x1b0d2e30bdd1c08068482571216a8fcad41c5aa2642a2b05984c0dcc833c15a57088cf0ec5ac305aa1d4590392b895114a0306060b20b0cf96406cb8) (.step 45 (.sum 24 19 0xcc4084d05e3cf4081db09020986038141c7468ac06402e05ecc82a302b30707268b05a0edc3447040e894c4a84d4a0a9e4223cf4b20324b8) (.step 105 (.step 106 (.sum 15 18 0xa2614264810424103010d440bc21d860840d210e43090618205a186890888162882) (.step 78 (.sum 29 19 0x43591124fc41382265c3216160481132c1904f749407afb05e103881716119040508605648b407200f72641132c3500040970388d07a0b0b21a008d3119132c9640505082) (.step 103 (.step 58 (.sum 26 21 0xaec4635ed1206bdc32a1c4240d7b09c35ec191bee4a0b6001787210746dd1041af602b885c1c80864c835ec350d7b0ce02252e023207a50e30d02418ac6bd92c89e2082) (.step 58 (.sum 24 21 0x20e07422b4481c443293b09022b09c3880646124a0ba805e0b14086244105b302b7c107201a4c83880d422b0ce0254b805307a49dc341748ac7c14b208e082) (.step 58 (.sum 24 21 0x7940e6474480bd43293b09064709c17a0646124a0ba805e4cd4085964107c102b6ba07201a4c817a0d46470ce0254b805307a49dc341748ac7c14b2107074) (.step 107 (.step 120 (.sum 22 21 0x444c1370917540497c241af09c0101c0e24a05d41788b4486590417502b5d41c92d0f00211089b44a0152e06d07a4bf0d1dc0d20090c16a082) (.sum 29 24 0xd22a61062710083138808138807007e904b156c10708e9f81c15ba874004b25c120480ac3d090e41a450d6c05a21104e211309c400b45b9a40807e92450691529132941e0189c0ac425ba132a6e80b02dcd860048e4c8)) (.sum 15 10 0x20670c24291c424083814c02898435861a102c))))) (.sum 25 22 0xc896423f02b1c9067047e25906894048a85e05dc3b27f103991c894183c1827120401e932047e0e023f44cc8e211047f22823f8600324b841a0561ac10708fc0583a9882)))) (.sum 21 20 0x222648909929810ce060020381e9070080ec064c847015a281c80405c024300144b43034805914de44a862066f108a580588ccb2))))))) (.step 65 (.sum 23 20 0x61830d20208efa0e0aac3010c8fc069320aaa262aa4084ac0e55690986783808643a08c0d8a650119e2250694004080574500b33c21102182e) (.sum 12 4 0x882872c18c04)))) (.step 78 (.sum 15 12 0x105c5310619405c20bc41c88380c18813841e8a0824b2) (.step 65 (.step 121 (.step 102 (.step 103 (.sum 19 19 0x13039be04128f21812129120321a254bad10bd883309439250ce0c848f9098803d3e02c3d10405320941737cb2) (.sum 23 19 0x19f020312190640f20780f430033a502242504ba1900bc3101c0082641924260c712c18f2299001617040e1900563180b8f7e590c44c4)) (.step 120 (.sum 22 20 0x3320964c49611209609012d0c8068f012d0d00cc422ee1787d02b2ee1c8960700c9090194022601ea6509c068208bcc100fa0b938cb2) (.sum 20 22 0x2896294c4a44482e09014c3202cc8174340bc421605e4a02b49072290700902e17402458f002c8a0a02c1909c660cc654104a40e5dcb2))) (.step 103 (.sum 24 21 0x5f0ce17a4c44cd40493b0900bd4320254b849dc3401a4c84cd05e7c102b7c107217a07008e08264744805307a64709c6124a06244101748ac2f44b21070f2) (.sum 24 21 0x22e40e1b94c40ccc040af0900dcc320194b8057c3402e4c83f805e11302b2218721b907010e82e9eb44841c4ba1b309c41a4a00aac103c28ac3724b21150ce))) (.step 65 (.sum 22 20 0x10d0e8454c469020822c328470200d4c85de1790202b62a1c888070ef91219e4ba10d1f82306c2082728a02c17f042ad426a6f2c88882e) (.sum 24 23 0xc4b81324c44abc048e20900994320058964714340224c844885e7e702b7d10721320702244ba6ec44805707a005c8a01606c2a409c3864a05c60820c744232b4b20eb424))))) (.sum 26 22 0x9c928040405409c92d84044c47e550e04e40ac98190880a34c83dbc1796b402b5ad01c82024321d880b16b20621a241e813686c19c5129863426475d040fca86a5ad12c8671448)))) (.step 21 (.sum 28 21 0x78e4a02b980542b984c4509c43e181e82a13aa09602624c85af740a064c82e15cc432509c422330740e13aa48a424202c0c6606c1a1c41c8dd305e177140c204340403c7442078e0ac) (.step 53 (.step 45 (.sum 27 20 0x10c970217625996d21132da05a644084d06280ae7a101601be4c80ac005c95d01c822a0362bf809010bb91457f128196d22510f041c16f30bca1b1031c48e0215fc434) (.step 55 (.sum 20 18 0x4d4106405a4a4228905c6443a7d02c014c87d4064b4263206e4b0903206a2544a25c243040c7d4041541c25c34) (.step 48 (.step 78 (.sum 21 20 0x644b1291203205625060248170c80b002990f240a064371e5313530bc30072066457f8270fa0f42544a0ba060f30c99d80879054) (.step 56 (.sum 19 19 0x32258c815bf06064058053224a0c0c86e198609617a52113007219914641c12a251944c648105d031e6021541c) (.sum 15 12 0x18211120838082e2988c178439409c20f49028e020c32))) (.step 59 (.sum 20 21 0x190763244ca1060de4223243a9602c034c8a941825896194300c85e3247e4507225c8a1902b3d44a6405a644084540c51c043f41c) (.step 59 (.sum 20 21 0x190763244ca1060de4223243a9602c034c8a941825896194300c85e3247e4507225c8a1902b3d44a6405a644085e40c6ac043f41c) (.step 59 (.step 102 (.step 106 (.sum 22 23 0x1a0764f91310a060429088b943a4080b0054c863d0604089627d0c004424020240b947e1cc1c840c8a74c33105c0642816a7c408214351d34041a507004434) (.step 50 (.sum 24 23 0x1504023b702b30644a09382e0084b852043a90402c03e4c8c304182410962904303064be52006452047e56a07224148a20c876306422a4040898ec0cadec0436741c1500ac) (.step 78 (.sum 28 20 0x5a04b614d18764865c1023d20ac046443a02cc4c87b8f02b45d640a6618402024c4b88fcc090046447e66bd872120b064166f0d40905c3212e7c0c7b8f404675209c47e6434) (.step 103 (.step 65 (.step 122 (.sum 26 21 0x49582e62a03d2b2d09c435f04045d8ac37f820804e4c844640acede40a48d900806f4b86ec42415ae8721dbc19076f0d4acb43383b7c3228901e9ed9c04acb52f8dd8c34) (.step 107 (.step 123 (.sum 15 16 0x21edc178a08240ca1e840b0612102b88144240839206441a850c8a020c34) (.sum 31 24 0x9509840254110b202104e0b21c4102851b818128d4258921607b002e04c84fe4e056012a129066e3c3b004a80d6140c080400d812e0a0600480da0c0720946a914009510c320210670518082e177e20f4a5427013202125f0a060434)) (.sum 15 20 0x10ed0178a47209c1820b03207a102c184840ac86b240a212021c8a6020ce1864501125f0c34))) (.step 65 (.sum 33 24 0x36022617cac61db3b89a1380eb5482e22a444560f92b10e854be00d8039764c85fbdf01582a5f0258e126480402ad54b82b6e98480f92b11f8894e20e40a97c48a001b02180f77b03533b89a19c002404b6825eac4132f51f0133b89a97c2b6e9c34) (.sum 27 21 0x1e444203920bcf31c271bac04103d68ac0ed40ec036932258f8159e9440a612480404452e2cbb84843b50721cb00c83960351e63867072c4320bd60f52c7d011e63a5f2cbbc34))) (.step 124 (.step 56 (.sum 25 23 0x9310308ac97c1284c661221a04a01c23dc0580724c847b2250dd10991980e44540f804a21811c107073d914d964226122010941022e8c05604a4b832ce3e31ab01309012039e896) (.sum 30 24 0x12bb29a16f44be09c920b9bebe4340f8c019245f402c03b533210b7a44a10b7a1c11fe88721d4ee3e004aec7e1f1810283452c1c245f522859fd40c6faf90081f18432d42800ac0aa34b8047a01da1196c04df5f0240917d096)) (.sum 20 15 0x640f84a0ce0c8966402c024c84a44a324263202b3e85e2a41c0cc8a944222e40e3240c0cc04)))))) (.sum 23 22 0x121134f44c00497c009211a7a1d47802c02e9917bf0608f04b1a7c3034f0ecd3d1f90683911e48a0109408f40ac9586600244ad308117c7032696021dd41c)) (.step 50 (.step 56 (.sum 19 21 0xa070280c81c18252110a4a66405805321d20c0c896148601e178523f17072199143c0acda251405a50810710311e021541c) (.step 78 (.sum 15 12 0x81390181205107a2988c1784391070105c30c86081c04) (.sum 15 12 0x897c902883d14c460bc21c8838082e813830c86081c04))) (.step 102 (.step 65 (.step 56 (.step 103 (.sum 16 19 0x40ce244c44221076202c2070141808961430508220900c8a80cc3c06405a4408142434041434) (.sum 20 20 0x194c6180cec642221c0c0c8766402c024c86cc18190960cc301902b190702e0721948a4a44a3205a324081905e3ac042a41c)) (.step 78 (.sum 15 12 0x81390180832107060bc20b883d0872182070112050c32) (.sum 15 12 0x813912f8832107060bc20b883d0872182070112050c32))) (.step 65 (.sum 18 21 0x144be29130706089089c082c80b014c8d5060c896150c0a4a6291f9707233229185e3c0ac502e51021b44ab7010b41c) (.sum 12 4 0x882c18872c04))) (.sum 19 15 0xc833128304a4226405805321820c0c8964b0bc5c1c866451902b4a894c10311e021541c))))))))) (.sum 20 20 0x4342610054104c46f43eba02b034c82040a6f4382e89608432de4224540e3786a2ec8a9602c2f86c3f41cb185e5b40c2ec04)))))))))) (.sum 34 21 0xba9f4881cecb10d0026c54b8735806171e06b843a03d34f320777540963c0d701a034cba02e037b69111ba54b4224a50990386bcb548aa7d8c00b0ba1ee418735807128754134a027927107000c73c401d504d010e7658090)))))))) (.step 44 (.step 30 (.step 86 (.step 45 (.sum 22 13 0x19440579283744221381e8204c809711a3140e0fa16374420dd01695e0acdd112b84052) (.step 46 (.sum 23 13 0x194406e8890dd0170af05603e858040991ba108118a0704e07a2bc804dd10f812e23384052) (.sum 23 13 0x1944004b88dba10881026403e85846281c5790082703d37443e6e80b8e10149ba02d15e0ac))) (.step 43 (.step 84 (.sum 31 15 0x12e92e3c447205012c6c40325ba0ac7245a1600953a64051094b65a258150d90bb039689621013d1a4a03bbfe0f45a2590c9c16502916896434) (.sum 16 13 0x2426640a18564422206820584420340e407a30a81c3280524438)) (.step 46 (.step 88 (.sum 21 17 0x640b02581e321280649097d4485f62525b0400d99025c365f42e0970c2648403307a3202b0962b0960a431c0c) (.step 88 (.step 75 (.sum 24 18 0xc809617703c3e84a00fa484c4d448496c4a392c10026cc80bbc367b685c0bbc30ad64200c80b011707a28a0560bb8ac2a30520b9c0c) (.step 75 (.sum 24 20 0x20241c1c203c0964a01ac858cc244846d44a3e841803b4c80e143685505c0e1430b004200fa0b00fa0960964b617a8560fa40420d0ac19005264e40c) (.sum 27 19 0x17d07038701e0b63ca0052a9090dc5120bd5e250a0d41801d29900e1d0d95e2c2e038743078c6840141a2c028344b010fcb60b870ac16982b0748c290680c0c))) (.step 75 (.sum 22 14 0xc825880858a691214d44a3e9098094c85341729a4200c9228708b02521e8678567081499e40c) (.step 75 (.step 74 (.sum 20 16 0x25c063b858de4486f44a64426034c86f05cde4200cc8a258b00c8963187a2285632094960528a40c) (.step 74 (.sum 22 16 0x32025080858a691214d44a3e9098094c85341729a4200c9228708b00c82589487a19e15832404708149d040c) (.step 74 (.sum 21 19 0x65008c807839058b2a242cb1289c8383ec1802e640c90d9650b83243080a100fa250720ac3ec040662112c2b17781109c0c) (.sum 20 16 0x25c063b858de4486f44a64426034c86f05cde4200cc8a258b00c8963187a2285632094960528a40c)))) (.sum 19 15 0x51060842c4a4484a894290980a642505c948402922864580a096210f42e15990292e40c))))) (.step 88 (.sum 22 12 0x18e160c84a08c9088194460353215c40c0d01e8960b0464170638564651295e052) (.step 88 (.step 75 (.sum 24 13 0xbc0581f44a092242203ec460254c80960962be40c09407a0960b036505c12c85636544a44c052) (.step 75 (.step 77 (.sum 21 19 0x4b10212c07864426d32111901a0830b0034c82585612d0d9448204b4309604d0f81e8de0b873856192101bd129f40a4c8438) (.step 54 (.step 85 (.sum 28 24 0x4a84160a6fc3037a84a08b2b09a7fd8422074a0680dea48401d84c816e50ac16e54362ad34101cb3856012a404012a096139907a012a0b0364e05c203506c18eb4a414df03c364e44a21260520e9443818eb0aa) (.sum 23 20 0x19015412d0c0c825015e09a8b084412c1a03224200d4c815e1582bd0d8b02080e18561f80f45f41702583601985812c0785f5128e102915e438)) (.step 85 (.step 74 (.sum 21 14 0x1980c22856ba2110ee1600699064418452060c82504b12c0c07a12c581bc170de89496052) (.step 74 (.sum 20 22 0x2c094150561c4a08d422050aa0748401cc8050ac0543615c1014c0c0b4b20b0960f07a0b0b03085c0503c02c3030c4a33052054a405426) (.step 74 (.sum 21 20 0x1702b15107250844640aa2be02011320c8158644360c84b43f030648601948a64204250170750b03e8944a2251900f0c8948a2c18) (.sum 21 14 0x1980c22856ba2110ee1600699064418452060c82504b12c0c07a12c581bc170de89496052)))) (.sum 27 21 0x73e056258083019012801db03600edc8aae40844064121006226409470ac128e86c4a382a913820604b04b2096012c18c01e81e14581ac405c13f40b06b11129194029128e438)))) (.sum 23 14 0x6802c0644a0cf48444b106008a6424640c01988c2582582203d0960b04220b82aa15908a252bc052))) (.step 75 (.sum 22 13 0x320960c922a9a4223e9098094c86790309487a1c22c14d05c19e15880858535129c2052) (.step 75 (.step 74 (.sum 20 15 0x25c060cc8ade42264426034c8320948a40c0c8963187a258b06f05c228563b8586f44a96052) (.step 74 (.sum 22 15 0xc80940c922a9a4223e9098094c80c9011d040c0c82589487a1c22c14d05c19e15880858535129c2052) (.step 74 (.step 54 (.sum 20 22 0x50966403c170560548af842232068024c8320ac32436c8408324304dc0431c0c488940807a1e06c4a05c5cc180f8584a44a6405264438) (.step 22 (.sum 20 13 0x3202c0b8564a422014c8324049240c320940407a2505c32418248582544a32052) (.step 22 (.sum 20 16 0x5096170560548af8422024c81406c4dc04f9c0c488940807a6402c4a05c5cc18418584a44a64052) (.sum 21 19 0xb8158c80781948a94211321020c805819096022640c82b06486c324302be0243f0307d1285441c4a02e28b060750b09444a)))) (.sum 20 15 0x25c060cc8ade42264426034c8320948a40c0c8963187a258b06f05c228563b8586f44a96052)))) (.sum 19 14 0xa20c0a48a94844290980a642e40c1412c421e864582505c170ac421612a2532052)))))))) (.step 73 (.step 84 (.sum 23 19 0x3d10308c81e01240e464814d2d0888c83411905800899004b1188c8540944a02328409081e88c84908cc3289c0a4d2d0e08ca470aa486) (.sum 23 18 0x7a20601240e464814d2d0888c83411905800899004b1188c8540944a02328409081e88c84908cc3289c0a4d2d0e08ca470aa486)) (.step 54 (.step 43 (.step 84 (.sum 15 16 0x2150c0f0a07141848151089034105810ac505103d20921865014a21c248e) (.sum 15 16 0x215080f0a07141848151089034105810ac505103d20921865014a21c248e)) (.step 22 (.step 45 (.sum 23 18 0xe3a100ae03c0c70acc8d0888283406385801a9900651182b8360c84a03200f44641684b0160ae0922328950581490521c0ae48e) (.step 46 (.sum 19 20 0x8941880f0542b66448588449520248340f858029909513850160c06c3f82c09100fe0a3d092cc0b83d0736a1c3d48e) (.sum 15 14 0x82e103c20ad1088c34105810d8416903d109248210149a1c148e))) (.step 22 (.sum 14 13 0x141040f0856d089068216148640b107a424a05290e148e) (.sum 15 14 0xa43403c30add089c34185810d840b183d34108125814ba1c448e)))) (.step 84 (.sum 30 18 0xf12e0e00103c0115b0a2281e40a0681d0d0599a06c0085932006124460340f05922bf85801e0911041ea4a001071078599a426c85d90308a07c320ac99219140f0a8) (.sum 23 21 0x442801882c061039ef20500c434030844061200060340ba06c0089900391180c22721b8580088881d12800203d0c6426bec8183df0c82e2431ef0a8))))) (.step 86 (.step 46 (.sum 24 13 0x26c405b5c487ce400027cc801b41e04d4a05b585c5ca052b6b4205b5c3e4b50ac36641219a058) (.sum 18 12 0x2d04a5422650000cc805280107a50149285c3c2b12c4a031005058)) (.step 45 (.step 88 (.sum 24 16 0xcb8070cc82ccc4498605250fca06268b01a2c0609cc0e1a2cb22e18ac744c4a74485a744c2208bc84744c20162858) (.step 88 (.step 90 (.sum 25 15 0x15a10481c19901e641cad202915a12809a688837a0b01bd05a012b1009a61591f9c4a8fcc2d7f8708a3f3840316058) (.step 90 (.step 21 (.sum 31 18 0x20aa5c258a8412042d29900339110000b70291d22e4a001383830326dc2d064db858109b382a1936e9642adc82b21367225426ce05ae9b5484410cf5210c38f20e100d2858) (.step 51 (.sum 30 23 0x320484176d11f82eda430682810e01dac4b63fca81a00cd44c84e1501482a2c4a02a8710482cb08660e449010d4f24260e4482d02e840b0550e00ac2550428217e02b0aa1c44a2a87016b6280422176d11300a8e48a) (.step 43 (.sum 27 20 0x74880ef810e0b2403d1df006801bc9910af01484862501648412099080845a909859d05a08188b059d00560db81583392591df044a3be00b5e8c90881132420321c8a) (.step 87 (.sum 22 21 0x210ae7e10e0b707a3f01a0084c87f8148804a00f10481e0561a9098600b40ee2c18002b00c198604b20842b10844a42016bee42208121024c8a) (.sum 21 21 0xb0ae4a21c0d81e8940d0024c8480290812803482402056102130602d01b1607602b01c330612c8161584244a2102d431088109080ac8a))))) (.sum 20 16 0xcc162b07a04cc819412af052194a019444190b4190b025c18190ac5bc4a5b85abfc2229c2003c0e))) (.step 90 (.sum 26 17 0x25e4065221048ca407a07e711814e4c89fd81492f44a009792c85d80b417612285d80b07ec1129fb005a7ec10880ca4847ec108055e858) (.step 90 (.step 43 (.sum 19 14 0x1920360412210f4c90980a6432052490acc901064582544a4a0b4950892a100b858) (.step 21 (.sum 25 19 0x184503853b0ac08e44005c26402591103800a478a4a023125911882d0bb005446248a23105802582b2ec089576005abb021105d921066883825a858) (.step 51 (.sum 27 23 0x1182d016e23f016e43009e882c4b51288aa321300fc4c816580a4a7810e007a25b0489866008c80801192285e020e00f44a005b889857002b0d722251ae405a8f4084427b10a0cf4015965e068) (.step 87 (.sum 25 21 0x1890ae0e102b02d11123d087076e87a13921301613222ec0a45444a06d80158db12c86d816836c48a0e5c5808f42b12f089497805adb021104912100420cc8f4068) (.sum 25 21 0x1890ae06002b03a9111ae887046a87a09e21300f93217e80a43924a058501587f92c83fc1681fe48a04f45809cc2b0b1c89458e05a98121102a92100f30cc6ba068))))) (.sum 21 17 0x38581720919c1e83582c084c88c0290b9280551683ac18156450aa2c05c1589e44a4f02d279088688402e444))))) (.step 46 (.step 30 (.sum 25 17 0x28741cdf0a245699080c7607831dc301450291e6d289151810074cc818ee1b03eb108b729400f148428945637c3129be10b82d3058) (.sum 24 21 0x374b68634489124200144840c344c39303c3480520af4a202007a01ecc81c9c362214260874a0061c302210682378ac210c4a37f43865285c0c347e10ac0e)) (.step 85 (.step 75 (.sum 28 18 0x10c46326b4a406ed48a003e4b8326b0aa0183cc80ab04121935c3636910520ab04a016b742616a8c0e639c85c326b05a23618ac3131c4a94ce42206ed096) (.step 75 (.step 54 (.step 57 (.sum 29 25 0xa64b828e5252016e1130170d9143d8c41201e824200b710c008040f451ca0aa01932640b8681c851ca86c5f54052153e25008ec109805b80d00b868961149e032c6701700b708fc578205a22108561686912a22dc84402dc06c) (.step 57 (.sum 26 25 0x4b44440d929004b44c083522802586c00c9210025c30063c1e90360aa0177320834072206d0d90b3052044d2808024261c8703820d096012d1f9ca685c083501108105a21982b0c25c4aa45d088025868) (.step 57 (.step 21 (.sum 22 21 0x1c86c5152905f4380f32289bc125142a83c82a01b3203c87228b0d91105219909836c0e0f22582f86868a170b205a28a2b0f0c4abc908829c00) (.sum 22 25 0x644c3fd291e04381eb2280647e0092d80343020a1e8ff0aa5be0ac05cc81ea1c87fc36778148024a0021098f14121ea258f30682f61700605a20e2b0b7c4ad6d088ef400)) (.step 65 (.step 21 (.sum 18 14 0x80a84c06790e01c8a681e81896d0149e0823c1a1605c19011605ad1088906c) (.sum 23 22 0x520118102b97e8701592282523f00544004a860cf01e82b04b0024c8128811ab81481aa133690820520e4a121a10382e07f40440e0b4129133882110f786c)) (.step 65 (.step 21 (.sum 25 24 0xc04b2db529003c89801848a17aa0e007929801e86000606c5b685500eb3200788105b6c361d78292c1d0983c105454187200f23f3106170ab38083eb05a2db456215b12a930844541882) (.sum 19 23 0x225992521444c019145507052181902b64154053214204194360980ce9098503417072288fc94170e2021405a321584512a52111c082)) (.sum 12 4 0x882c18872c04)))))) (.step 30 (.sum 20 16 0x1341c324a40cc301903c320aa01cc83240825c36190523242622c0e5085c1905a258ac37c4a88422) (.sum 25 22 0x9f68700af4a413ec3604b11f81909080964305b681e02bc2a80949903ba41c30721b125d0f864094064042628b2070c4e1a084e0b812c44c307056109d12a61884454640c))) (.sum 23 21 0xcc164b09482592280ca4204f07a4b01540373204b20912c43647e0a419128025a0306ec0e12c12d00217025a5922605a25815876b12aeda1111fc18))) (.sum 30 21 0x21044c002c12d8021047e147fd049247b4381587c1e8b18d0aa028113202f2f4441631b0d83a7f4267486014851ff4a0003412e001084300e9fc1a13e0505c1d3f8168ab758ac3241d12b2d97422)))))))))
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
