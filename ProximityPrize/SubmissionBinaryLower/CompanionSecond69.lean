import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.IntSum69
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
set_option linter.all false
set_option Elab.async false
section ProofsCompanionSecond69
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

/-- A separate derivative controls even orders of the second locator. -/
theorem secondWitness69 {D:KerD45Data} {s:KerD45Syzygy D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856):
 ∃ (flat:Bool) (cost:G),cost≠0 ∧
   deg cost≤(max B.num.natDegree B.den.natDegree:ℤ)+B.den.natDegree ∧
   ∀ x:L,let g:=ord x (ext (planeMap (A.secondG B)))
         let z:=ord x (ext (planeMap B.den))
         (g=0∨z=0) ∧ (if flat then (g-z)%2=0 ∧ g%2=0
          else g-(g-z)%2≤ord x cost ∧ g-g%2≤ord x cost):=by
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
 by_cases h:∂ (xx*yy)=0
 ·refine ⟨true,1,one_ne_zero,by simp[spatialDegree];omega,?_⟩
  intro x
  have k:=flat_order (mul_ne_zero xn yn) h x
  rw[ord_mul x xn yn] at k
  have r:=red x
  exact ⟨r,by simp only[ite_true];unfold xx yy at r k;clear * - r k;omega⟩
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
 have q:=product_degree39 xx yy ν (4*U) yn (ext_deriv (nu_low A)) ud xd h
 refine ⟨false,_,h,by unfold U at q;omega,?_⟩
 intro x
 have a:=rational_derivative_lower_order x (mul_ne_zero xn yn) h
 rw[ord_mul x xn yn] at a
 have z:0≤ord x yy:=by unfold yy;rw[extended_polynomial_order];omega
 have r:=red x
 refine ⟨r,?_⟩
 simp only[Bool.false_eq_true,ite_false]
 unfold xx yy at r a z ⊢
 clear * - r a z
 omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionSecond69

section ProofsCompanionPb69
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree69pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (I:0≤ -i+e)
 (w:0≤ H)
 (P:0≤ a)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (D:0≤ -1-d∨0≤ d)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (a0:0≤ -H∨0≤ -1+H)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusbs:0≤ i-b)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparK2:0≤ -k∨0≤ k-2)
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d):
 0≤4*k+1*s+1*a-5*d+9*o-1*z+17*i-1*b+9*H-9*T+9*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 13 (.leaf (.le (.num 0) (.var 14))) (.branch 14 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22))))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.var 14) (.num 1))))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 34 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16)))))))) (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.branch 37 (.leaf (.le (.num 0) (.sub (.var 7) (.var 8)))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 2))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.add (.mulL 4 (.var 0)) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 5 (.var 4))) (.mulL 9 (.var 5))) (.mulL 1 (.var 6))) (.mulL 17 (.var 7))) (.mulL 1 (.var 8))) (.mulL 9 (.var 11))) (.mulL 9 (.var 12))) (.mulL 9 (.var 13))) (.num 0)))))))))
  (.step 22 (.step 30 (.step 31 (.step 28 (.sum 14 6 0x80e0c023019c14305883e) (.step 23 (.step 38 (.step 29 (.sum 23 17 0x15bc2a88e86856f0703ae1306840656e8304c104a2381d05545056e05807b0c81b6042fd43074405c1411000c2214d3404) (.sum 17 18 0xd854b838ba0117071a831103c481d250d8184814506816030c8d8509c16060f5c0f970981c10)) (.sum 18 15 0x142a050703c26090617400091403414080b07416090792430240b824482e1320404)) (.step 29 (.sum 23 16 0x52c8554490d0eda0e0ca4183748254480e88c60705dc2412c8a00a10c80220406a41ea8c8614b00b823224546404) (.step 38 (.sum 17 18 0xd854b838ba0117071a831103c481d250d8184814506816030c8d8509c16060f5c0f970981c10) (.sum 16 15 0xc2a0c1c1418703a84007436145054147416141e2430102e1448404c9404))))) (.step 31 (.step 29 (.step 23 (.sum 23 17 0x15bc2a88e86856f0703ae1306840656e8304c104a2381d05545056e05807b0c81b6042fd43074405c1411000c2214d3404) (.sum 23 16 0x52c8554490d0eda0e0ca4183748254480e88c60705dc2412c8a00a10c80220406a41ea8c8614b00b823224546404)) (.sum 21 16 0x262150e50704c8313203a9921b07303813848224504c0160110c8988511c4160f20f3280f83489002404)) (.step 29 (.step 23 (.sum 23 17 0x15bc2a88e86856f0703ae1306840656e8304c104a2381d05545056e05807b0c81b6042fd43074405c1411000c2214d3404) (.sum 23 16 0x52c8554490d0eda0e0ca4183748254480e88c60705dc2412c8a00a10c80220406a41ea8c8614b00b823224546404)) (.step 34 (.sum 16 14 0xc2a0c1c903a943614506414102c0c288416141e103e384414487404) (.sum 17 16 0x421505070480ce03c901d490d8784824507a0a400b1085144161204400f84884a844))))) (.step 35 (.step 23 (.sum 18 17 0xc2a03070442605062203c05000c40c09140141a09050102c1d058240a490c0902e09120c410) (.step 28 (.sum 23 16 0x23a8556000e05f20e21c03c11d81c0bf0901e2284544140208649690581620421c43047405c8f11000e221258046) (.sum 20 15 0x2d42a388382d41c50418b403c1e40c02c0e1445003c3250c1610c1eb44305a02e0d4481bc10))) (.sum 19 12 0x2780c1104a1c1e00c000f8a0bf0681219124160b83d0f0c21c2303c48))) (.step 29 (.step 23 (.step 39 (.step 17 (.sum 17 17 0xc026a1a150481044d03a06000b03018402450120d240b09850240a921809122f09c3c10) (.sum 19 17 0x24024c8683904808112603a0d8180508032280641a36058370a0120f0440a6c8601912238270ac10)) (.step 35 (.step 17 (.step 37 (.sum 12 2 0xc4284a) (.step 37 (.sum 18 17 0x4c024f0d0542612089383a1308034500d0688c140d028b430280b878460c128804ebd0109410) (.step 37 (.sum 20 17 0x18c024e43410426188224e03a18c200c4500c41a0c40a4e4302002e060460c4481284a0f04eac40431410) (.step 37 (.sum 14 8 0x3098c0c40b9440811904a9010c10) (.step 37 (.sum 21 17 0x314024e21a0cb098620449c03a18a10061140308341840a4e2181940b8ac08c184480942507813b4480862410) (.step 37 (.sum 13 4 0x6065101094c10) (.sum 12 2 0x84684a))))))) (.sum 21 17 0x2b4023421a0a90982b0446803a0ae100411402083410408342181500b806880104421702305013a7080856410)) (.sum 16 14 0x6c340c261406683a2c001450141a6c141408102e48461448484eb404))) (.sum 23 16 0x52c8554490d0eda0e0ca4183748254480e88c60705dc2412c8a00a10c80220406a41ea8c8614b00b823224546404)) (.step 37 (.sum 12 2 0xc4284a) (.step 37 (.step 38 (.step 17 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 16 12 0xa0380c02142608220c207c142c16202e5c40604644041410) (.sum 21 16 0x17e155440e05f8388703a43a1b03d142ca828044327720b02d020be05c5f03e5ba2001d1097c08c87404)) (.sum 18 15 0x2e03849019203a490d83c0c09140241ab5050902c130a1b416090212046081283c10)))) (.step 35 (.step 34 (.sum 18 16 0x50081022800ea043605080445011069341475058440a110c1084410128284c910102410) (.step 30 (.sum 17 17 0x16038720138089e079b03ada1b3908068a0341aa8162b0a2282c341ed4223811860941c10) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410))) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404))) (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 17 12 0x801c05008484c0822061031050882c402e4a202811908082410) (.sum 21 16 0x17e155440e05f8388703a43a1b03d142ca828044327720b02d020be05c5f03e5ba2001d1097c08c87404)) (.sum 18 15 0x2e03849019203a490d83c0c09140241ab5050902c130a1b416090212046081283c10)))) (.step 35 (.step 34 (.sum 18 16 0x50080822880ea243603080445011069441479058440a090c1084410128284c910102410) (.sum 14 6 0x500882230814408112046)) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404)))) (.step 17 (.sum 17 16 0x6010208a0074ec00821b0308048a0241a4e0a3b0584814243012241c13248081410) (.sum 18 16 0x50080822880e9d400890d80c2011140441a51051e41611028243011120e04c910102410))) (.step 37 (.step 17 (.step 28 (.sum 14 5 0x20387050c16310084a) (.step 35 (.step 34 (.sum 17 16 0x6010208a00740c00821b0308048a0241a4e0a3b0584814243038220912248081410) (.step 30 (.sum 16 17 0xb03874027022a83cd83adc3674201c501c1ac02c64288c161c1ee04440461c48184a) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410))) (.sum 19 14 0x401c354001581819140320d1b02c1b85041058320f36430d808c1912188250ac10))) (.step 34 (.sum 18 16 0x50080822880e81400890d80c2011140441a51051e416110282430381104448910102410) (.sum 19 16 0x6c8046c088da10064500c83415050d8160dc282682c09078220536430c308819121a0250ac10))) (.step 37 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 30 (.step 35 (.step 23 (.sum 14 8 0x3098c0c40b9440811904a9010c10) (.sum 21 16 0x2fa1517d0721c0750e4360f2283430501086533c160b2042f80b97c07cc5c40072215f0119510950e404)) (.sum 17 14 0x210707c061c1e120e8986c0c50060d3d05080582428420b03021008c0c48)) (.sum 21 13 0x11703c8b81d45d0d8e98181f45014a0d28105001864ef4160f6040791205209474c10)))) (.sum 19 13 0x54038e1075c30d91a060cc5041834050ca360b0bc1e158908212b860223410)) (.step 37 (.step 17 (.step 38 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 15 9 0x4038184cd050a0b102e288081184252404) (.sum 21 16 0x17e155440e05f8388703a43a1b03d142ca828044327720b02d020be05c5f03e5ba2001d1097c08c87404)) (.sum 19 14 0x2101c1740624074490d812280241a78828240b0261420416048104811812240384a)))) (.step 34 (.sum 17 16 0x6010208a00740c00821b0308048a0241a4e0a3b0584814243038220912248081410) (.step 35 (.step 30 (.sum 17 17 0x16038720138089e079b03ada1b3908068a0341aa8162b0a2282c341ee022381186890184a) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410)) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404)))) (.sum 17 16 0x6010208a0074ec00821b0308048a0241a4e0a3b0584814243012241c13248081410)) (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 15 9 0x4038184cd050a0b102e288081184252404) (.sum 21 16 0x17e155440e05f8388703a43a1b03d142ca828044327720b02d020be05c5f03e5ba2001d1097c08c87404)) (.sum 19 14 0x2101c1740624074490d812280241a78828240b0261420416048104811812240384a)))) (.step 35 (.step 34 (.sum 18 16 0x50080822880e81400890d80c2011140441a51051e416110282430381104448910102410) (.sum 14 6 0x500882230814408112046)) (.sum 21 14 0x25b071c203a232007090d8648a0dc41a488160230c89185118c1614e0f48811842890a0404)))) (.step 37 (.sum 13 4 0x6065101094c10) (.step 28 (.sum 18 15 0x2603841019203a490d83c0c09140241a9d050902c130a19416090202448481283c10) (.sum 21 14 0x25b071c203a232007090d8648a0dc41a488160230c89185118c1614e0f08512244094a0404))))))))))
  ⟨⟨⟨⟨⟨a6,I⟩,⟨w,⟨P,h4⟩⟩⟩,⟨⟨h8,b0⟩,⟨b3,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,h⟩,⟨Q,⟨c4,M⟩⟩⟩,⟨⟨h6,b7⟩,⟨rowX63,⟨b9,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,B⟩,⟨d6,⟨p,j⟩⟩⟩,⟨⟨e4,L⟩,⟨a9,⟨D,a2⟩⟩⟩⟩,⟨⟨⟨a0,plusaug2⟩,⟨plusaug26,⟨plusaug29,plusaug37⟩⟩⟩,⟨⟨plusaug55,⟨plusbs,plusone62⟩⟩,⟨plusparK2,⟨pluspbc8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤4*k+1*s+1*a-5*d+9*o-1*(a%2)+17*i-1*b+9*H-9*T+9*v:=by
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree69pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r3;omega
 ·clear * - r40;omega
 ·clear * - r32;omega
 ·exact Or.inr (r64pb r pr)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionPb69

section ProofsCompanionHaX69
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum69
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree69haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (d8:0≤ -H+e)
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
 (b2:0≤ -g∨0≤ -yy)
 (q:0≤ -l+2*s-o)
 (c5:0≤ -s∨0≤ l-2*s+o)
 (L:0≤ k+3*i+T)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (h5:0≤ -l-o-2*yy-2*R∨0≤ -l-o-2*T-2*g)
 (J:0≤ 2+yy+v-g)
 (g7:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (g3:0≤ 10*k-7*l-s+4*a+9*d-7*o-2*z+39*i-6*b+10*yy+5*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (s2:0≤ rA)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (j3:0≤ rE)
 (a3:0≤ 2-rE)
 (c3:0≤ -rA∨0≤ -2+rA)
 (e3:0≤ -4-k-2*z∨0≤ k+2*z)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (B8:0≤ -4-4*yy+4*g-xr-4*rA+rE∨0≤ 4*yy-4*g+xr+4*rA-rE)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (C8:0≤ 28-k-2*z∨0≤ -32+k+2*z)
 (r7:0≤ 4-k-2*z∨0≤ -8+k+2*z)
 (k1:0≤ -rE∨0≤ -2+rE)
 (u8:0≤ -8-R+T+2*zz∨0≤ 4+R-T-2*zz)
 (w6:0≤ -4*yy+4*g-xr-4*rA+rE∨0≤ -4+4*yy-4*g+xr+4*rA-rE)
 (n9:0≤ 4+yy-g+rA∨0≤ -8-yy+g-rA)
 (l0:0≤ 4-4*yy+4*g-xr-4*rA+rE∨0≤ -8+4*yy-4*g+xr+4*rA-rE)
 (q1:0≤ 8+yy-g+rA∨0≤ -12-yy+g-rA)
 (r6:0≤ 8-4*yy+4*g-xr-4*rA+rE∨0≤ -12+4*yy-4*g+xr+4*rA-rE)
 (z9:0≤ 52-k+2*a∨0≤ -56+k-2*a)
 (z5:0≤ -8+R-T-xr+rE∨0≤ 4-R+T+xr-rE)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug14:0≤ 1+o)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (0)-(d-1*g)∨0≤ (d-1*g)-(1))
 (pluscut4:0≤ (-4)-(4*d-1*R+T)∨0≤ (4*d-1*R+T)-(0))
 (pluscut8:0≤ (0)-(4*d-1*R+T)∨0≤ (4*d-1*R+T)-(4))
 (pluscut9:0≤ (-4)-(xr-1*zz)∨0≤ (xr-1*zz)-(-2))
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusprev:0≤ 2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0≤15*k-4*l-15*s+5*a+11*d-1*o+56*i-7*b+16*yy+6*H+1*T+8*v:=by
 by_contra! bad62
 exact IntSum69.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 8)))) (.branch 3 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 7 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))) (.branch 12 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 16 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15)))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.var 9))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9)))))) (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.sub (.var 1) (.mulL 2 (.var 2))) (.var 5))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19))))))))) (.branch 32 (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 22))))) (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 22)))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 20))) (.le (.num 0) (.var 20)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15))))))))) (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 7 (.var 1))) (.var 2)) (.mulL 4 (.var 3))) (.mulL 9 (.var 4))) (.mulL 7 (.var 5))) (.mulL 2 (.var 6))) (.mulL 39 (.var 7))) (.mulL 6 (.var 8))) (.mulL 10 (.var 9))) (.mulL 5 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.var 1)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 3 (.var 6))) (.mulL 13 (.var 7))) (.var 8)) (.mulL 6 (.var 9))) (.mulL 3 (.var 13))))))))))) (.branch 56 (.branch 46 (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 13 (.var 0)) (.mulL 20 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 4 (.var 6))) (.mulL 52 (.var 7))) (.mulL 8 (.var 8))) (.mulL 16 (.var 9))) (.mulL 8 (.var 13))))) (.leaf (.le (.num 0) (.var 23)))) (.branch 40 (.leaf (.le (.num 0) (.sub (.num 2) (.var 23)))) (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 23)))))) (.branch 43 (.branch 42 (.leaf (.le (.num 0) (.var 26))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 26))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 2)) (.var 23))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.var 0) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.neg (.num 4)) (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 23))))))))) (.branch 51 (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 15)) (.var 23))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 28) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 32)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 4) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 8)) (.var 0)) (.mulL 2 (.var 6))))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 26))) (.le (.num 0) (.add (.neg (.num 2)) (.var 26))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 8)) (.var 10)) (.var 12)) (.mulL 2 (.var 22)))) (.le (.num 0) (.sub (.sub (.add (.num 4) (.var 10)) (.var 12)) (.mulL 2 (.var 22))))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.mulL (-4) (.var 9)) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 4) (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.var 9)) (.var 15)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26)))))))))) (.branch 65 (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 8) (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 12)) (.var 9)) (.var 15)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 8) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 12)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.sub (.num 52) (.var 0)) (.mulL 2 (.var 3)))) (.le (.num 0) (.sub (.add (.neg (.num 56)) (.var 0)) (.mulL 2 (.var 3)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.neg (.num 8)) (.var 10)) (.var 12)) (.var 19)) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.num 4) (.var 10)) (.var 12)) (.var 19)) (.var 26))))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)))))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))))) (.branch 64 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))))) (.branch 70 (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 4) (.mulL 1 (.var 15))))) (.le (.num 0) (.sub (.sub (.var 4) (.mulL 1 (.var 15))) (.num 1)))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.add (.sub (.mulL 4 (.var 4)) (.mulL 1 (.var 10))) (.var 12)))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 4)) (.mulL 1 (.var 10))) (.var 12)) (.num 0))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.mulL 4 (.var 4)) (.mulL 1 (.var 10))) (.var 12)))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 4)) (.mulL 1 (.var 10))) (.var 12)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.var 19) (.mulL 1 (.var 22))))) (.le (.num 0) (.sub (.sub (.var 19) (.mulL 1 (.var 22))) (.neg (.num 2))))))))) (.branch 72 (.branch 71 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 22)) (.var 19)) (.var 26)))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1))))))) (.branch 73 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.branch 74 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.var 13)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 15 (.var 0)) (.mulL 4 (.var 1))) (.mulL 15 (.var 2))) (.mulL 5 (.var 3))) (.mulL 11 (.var 4))) (.mulL 1 (.var 5))) (.mulL 56 (.var 7))) (.mulL 7 (.var 8))) (.mulL 16 (.var 9))) (.mulL 6 (.var 11))) (.mulL 1 (.var 12))) (.mulL 8 (.var 13))) (.num 0))))))))))
  (.step 53 (.step 52 (.step 24 (.step 21 (.sum 26 21 0x15640857b70682f444002a90b08dc45013dd0802374541721038224494046f0c82f443a85300a8aa041257b7058644402033507855049222410a11b842405e81a023706a) (.step 43 (.step 72 (.sum 22 19 0x1f84080310b33e4504b00c02240e1c12533e0563210e8d641214b0b80644403907064442591200528900d92490f4289d909064068) (.step 30 (.sum 23 20 0xf25810415068e8228008c200c08943a1250572191d00563a0874a5f048ae01e05741812b8881051181060e0ae4363e18fc29d200ae0488e8068) (.sum 22 22 0xfb5022b241a2a9141cc0303fd15072c0e1552507fc322a8159a943a7580a87bc12e600f0324460ad0700dc427310d8f84803fd232b209101524855068))) (.step 68 (.step 48 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 31 (.sum 23 19 0x19c5020a222005a44e0548405e9150006250a249417a8646790e96f0150ca85809e8882891182d01f64206006c83c0b42206783417a06a) (.sum 21 20 0xb32046810b1808a0e60303ea2a0fd038349283ec32a021d2ac0a82e824048580a20e44c0fa680c07648008249101091400d07d06a))) (.step 50 (.sum 20 15 0x3c4080a42c504500fc0e0a4944cc120bc425006014c1e1bc7a2d47e2f4802842820864a0424) (.step 31 (.sum 22 19 0x3b74081e50b07b450641150d4414159250c84326410e81a4440a9108d983e1ec1800e48008c2219048c1c52484ac283f4192a9424) (.step 30 (.sum 19 18 0x1ca040641060858651401a0a044941b864441589c151b03c1b86c580f950300141e168fc1d2485c3243424) (.sum 22 21 0x22f40897d0b04f4503980c0c2454211038244941850c8810563090e8f782a079048d403c1a90d91d83e3401802641e301200c248c03d2491f424))))) (.step 31 (.sum 23 20 0x7e481006510122228024c201228a81e12502461901943a0b305436f04813e0004744608d8381371082441f1034800d71114650900643409106a) (.step 30 (.sum 19 21 0x4f408ee858e514230181245410928350c8782b3e43a6305439048401e2641c0886d360f8e2400d0880e9250d090f8341206a) (.sum 20 20 0x664089342c484505f03018454094940c432180563c43a4382a3f4000e03c3041c074366083e3f480190886c4241e0681806a)))))) (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 68 (.step 19 (.sum 29 22 0x5f1c81037e44500c15c18037e515273c404c264240e066c24a01bf30c8df908740c154120117e0c040a2160119285c0ef6444004722304a190783ca88fc2b0c08807152490df901a01bf20d43057404) (.step 48 (.step 31 (.sum 26 19 0x2ff540817f910083244e0499080bc545408a9128b7802611b92505e2c3238c10e86f885808a511019044609d80fb74606011610782aa0881c601a0bc506a) (.sum 16 20 0xdc08542c345044540c4a2c0e14942432643a1c1208580c44303ed060341e247e248010883068406a)) (.step 31 (.sum 22 19 0x2f340812d0b1814502f91506a40e12d2505f4322f90e87b4121251085f03e60418076c1e0e71e9174802f9230194923350a3c0424) (.step 30 (.sum 22 18 0x85d020fa42c56514064c0e0b52504dc320f70489b03c07f1084dc3619a0f98b0601b10783747a3012000f4920c9132e4424) (.step 21 (.sum 17 15 0x250b0c8a0342022070525120542058201f05009c0c02c1e063d0924908994424) (.step 72 (.sum 18 17 0xdc08710b14450230383494360a83c12150b81c44320f9906025078e48014240149215132d424) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 47 (.sum 23 21 0x4714081f00bd0950b098a281924542dc81c0e925064a190be43a3570540290489501e0954363fd07c4c1078c104109a48c00a924abd13276a12012068) (.step 67 (.step 43 (.sum 20 21 0x2a4083805e6942c22830de0264bc0e07494de0563843a3482a2ac005803c2c4362483e0206013c1e31082190863848c2289145404) (.sum 18 20 0xa1022542c29140e4543503824941d0c98056190e8f02a05000b03c170d9183e08180b41e38208648cb1090806a)) (.step 59 (.sum 21 22 0x2a0811a742c6c22808c0c0ac8a87e40e0e24a0ad0c97c05404412402002f40f0088885ec3663c1f2f02084810c23091d82120d81a88c80820076) (.sum 20 19 0x244080641a5442c3045008030064942d02a3a4003041c4503e280602a082208860e0916644cc64241b86a104041b876)))) (.step 65 (.sum 23 20 0x265810037068a46080e745003306009b12828a4a51143a2640b00771108481f42a0600628fcd8020812c44387091064924d0d13144434033404) (.sum 25 23 0x2e990201f485848e4500abc180edd150a4a81c0fa4940ede190ad90e8d02054118412a6901e29a50d81140c010c41e25324039be20856c918fc709104624924710902020d42af404)))))))))) (.step 31 (.sum 27 20 0xb5248100915101a0c228035b4201a0c8a802cd128560a4a0683432048a87451550481ed20005374460b6e8381c6d10834181f182f480133d111d4d90900914340d0606a) (.step 72 (.sum 21 21 0x100408252162a1140548a80744a1424a0550c8408745841206e170b1110648382b03e342400902201b12008492012144c1090200d02a06a) (.step 48 (.sum 23 21 0x68640806c8344810b15622819b45404f8942710385724a0cdc32480874589048622220ea03e7800c07f92002104403609108c850c610909003419b06a) (.step 21 (.sum 17 15 0x250b0c8a0342022070525120542058201f05009c0c02c1e063d0924908994424) (.step 30 (.sum 22 18 0x85d020fa42c56514064c0e0b52504dc320f70489b03c07f1084dc3619a0f98b0601b10783747a3012000f4920c9132e4424) (.sum 19 22 0x1ca040f42c548a0080c0522a084940a864140a85a091b400120782d110aa0e04c361507c0818112400e0880412351090503504404))))))))) (.step 47 (.step 31 (.step 48 (.sum 26 19 0x15c84081c601788d8c1a07190b0c80450102d08071845400571281c64940e310c837641223630581184421c600f8fe00601bdd07857e480041124a730424) (.sum 25 18 0x6308103b243814c21616091404d88400bf4940b7a09020d10858b07c9340601cde0f08b31e84b690007649201b6140ec9132fe68481d9068)) (.step 45 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 30 (.sum 25 18 0x35388104a642216722020350b059c89c03d4200cee2508c12506d38646d303c1d082c01611186d386c2ee83e16702d037907803890000e492) (.sum 24 21 0xb9c40833105e05bc1a0ce42215c44038b42c3314540aa44a0e8494198c3233103c18005805bc1601a446198c3615183ecc405a05541e02448001249215c424))) (.step 67 (.step 72 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 46 (.sum 23 17 0x4864089708593e017123228020420144894419251d92090ecc2e03c888019118ec81f04640248c0b43b22404024948c424) (.step 21 (.sum 21 15 0x355020ae8903742c8c02e0451409484003c4a1ba4a5980a9870b0134460882d1090784e92422424) (.step 30 (.sum 24 18 0x80c40800f4102e642c116450012420078c4a0a849411f43223e03c12685800e44611f43611f03e11605a03c41e04047e02049222c424) (.sum 20 21 0x504081005e204107042c2a05c40450104540e40e08494084323c02a1603c1005811c2e0b4362e03e4441e384800c0861189080424))))) (.step 48 (.sum 19 19 0x119020882f2842c188a04515026250340e0c928230c8920906c160785c440f9c0300641e1e8fc19200884818424) (.step 21 (.sum 22 16 0xa30215f42c3df1402d40e09d250fb82a221048074422700fa2f8603a11e839c7e00520040c924e113327424) (.step 30 (.sum 22 18 0x85d020fa42c56514064c0e0b52504dc320f70489b03c07f1084dc3619a0f98b0601b10783747a3012000f4920c9132e4424) (.sum 23 21 0x4714080748710950b01ca281924542dc81c0e925064a191ab82a0148248880f088a1b18283e5d00c04c1078c124019248c00a924abd13276a120e6068))))) (.step 30 (.sum 21 20 0x8e204054178d88448642c342280551501b8941e4940ee191190484c0780e4441820e0091082686c4903e0a02d1192005410cd0424) (.sum 24 21 0x6a440815b05e07843838642c27845015b454055c4a0ae4940adc3219641212e03c02644412041c01a4420974361d503e19648010e0862f444c85c42403c068))))) (.step 67 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 30 (.step 45 (.sum 27 18 0x2d36a0422784223a3888021690b0e8e227027bc4a10b49282f810c8be001e0bf885800968880bf91181922210be04363a380b4018907824c240024c492) (.step 21 (.sum 23 18 0x3742f1294482d78583b3140e36100fd4940dd875ee00a8272093c885807088cdd90095342d06e8860dd9187e9248a1a141d9424) (.step 43 (.sum 27 21 0x516a408174a0bc4065040f3b2162e94450016c8401cb12508d8e195d280560508054bc200f05c420c149985807b085c0e09108bc221b0ba545257a483c56611f8ba50430acc492) (.step 31 (.step 51 (.sum 23 18 0x3c3a042734105dc85882d0804424a1b5c326d68743220a913c2c0324425d107cdac19b5720f1aa47e4cc10cdad2306aa495d1424) (.step 46 (.sum 29 18 0xab90859d74705c25392100a3ed15007d989413894940a3ee190a3ed0e938288240381446004c2210d6740f96cd68044a1e41e211f8430a3ed23084c89246b3a424) (.step 60 (.sum 23 20 0x14e0bc0f5040b7216053c3411c8145b81708022811e42045080c0812507801501e85817085c29c199ce02d46a41e4500f0381200a7043200424) (.step 60 (.sum 24 19 0x1ce05e5c34104e842c0e74345784502e4420070c4a14c49433f02a526858437c2e1ce066cb005aa6f41eca68782c847e39c086164492af0424) (.step 60 (.sum 26 21 0x12dd4080be912073d42c284d1406e24542f890520b24060f4925037143216790e8f4682a2b990b85c883e140c16870c41e82c81e036b08616792305f14927edd09014406a) (.sum 23 22 0x23520452541a1b48599641705ca101b14540589283630c8a202b01c43a294054a4a160fd01f1c341ea4a0f04d12000604316048ccf88482881a028835525404)))))) (.sum 24 18 0x80c40800f4102e642c116450012420078c4a0a849411f43223e03c12685800e44611f43611f03e11605a03c41e04047e02049222c424))))) (.step 21 (.sum 22 17 0x2a40821d1201d4402010b08f4201192521002a1fd0481d03c4241600ec362550088341e0e82187e49220b0a01d424) (.step 45 (.sum 27 21 0x2b2940807ce8340221120477220063042c11dc89c415d1500942250490414064c92820af0c88ee01e087485807ce82c064511047721b4a4a05a08c483c0c28218124249105706a) (.step 51 (.step 48 (.step 31 (.sum 23 18 0x3c3a042734105dc85882d0804424a1b5c326d68743220a913c2c0324425d107cdac19b5720f1aa47e4cc10cdad2306aa495d1424) (.sum 22 21 0x32840833d041ea42c1fd140244942cf0c87743a33c0a95f03c246160afc362be0fb4106059c1991641e151200670861dd2302a4923f9090f006a)) (.sum 25 21 0xf4b4081ec82f13c50e0faa8583d740e08c24a09610c81c705412141254381e02cd108a8786d2570602580330d19078acc90088948c01ba490bcd1320da8486bd068)) (.step 72 (.step 43 (.sum 23 20 0x14e0bc3e5040df216053c34054814a4114021207070494a400ac5600a88342c14842e08888829c1980602d30041e1d0900538218a4048068492) (.step 46 (.step 31 (.sum 29 18 0xab90859d74705c25392100a3ed15007d989413894940a3ee190a3ed0e938288240381446004c2210d6740f96cd68044a1e41e211f8430a3ed23084c89246b3a424) (.sum 23 17 0x4864089708593e017123228020420144894419251d92090ecc2e03c888019118ec81f04640248c0b43b22404024948c424)) (.step 31 (.step 60 (.sum 23 20 0x14e0bc0f5040b7216053c3411c8145b81708022811e42045080c0812507801501e85817085c29c199ce02d46a41e4500f0381200a7043200424) (.step 60 (.sum 24 19 0x1ce05e5c34104e842c0e74345784502e4420070c4a14c49433f02a526858437c2e1ce066cb005aa6f41eca68782c847e39c086164492af0424) (.step 60 (.sum 26 21 0x12dd4080be912073d42c284d1406e24542f890520b24060f4925037143216790e8f4682a2b990b85c883e140c16870c41e82c81e036b08616792305f14927edd09014406a) (.sum 23 22 0x23520452541a1b48599641705ca101b14540589283630c8a202b01c43a294054a4a160fd01f1c341ea4a0f04d12000604316048ccf88482881a028835525404)))) (.sum 19 20 0x40810f90b0402e20450088a851038224a02432300ac780a8201e07c2e0486c740f9402d1641e389001e242c2120406a)))) (.step 43 (.step 19 (.sum 22 19 0x944084610b0904500511536c026375038124940290c84005621c0a89fc1819f0ba6f41e17d1f87e480418218970903810901406a) (.step 24 (.sum 30 21 0x6c8840825ed01785cd442c4da280c0096845497b4009815de494012d10ca5ed0056284710e801c702a0a7390480e44c180b27f0b80e2644205bf9078457648011bd8218a11c48c1de682400dd4492) (.sum 25 23 0x14041782a8858174c3414e8184f6c09852981c043494a0202b07bd0e8267054013c1223f81e1101030416838013c4211fe1b0ba419835c9000fc88610c2460a742440290d00fa404))) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 23 22 0x238a043eb41a07485847d140c922a16e40e0749283250c95782b0ac43a35705402904a9381e293c3606c0b44c1078c10410ac48c7d612201524a76a120e606a) (.step 65 (.sum 22 22 0x2241783c4100710b027c340510281c42004f1281c4946e01583a43a3800f04f0581c10d84f066f701682341e1a51e94c0820e92314c091029249b8424) (.sum 23 22 0x238a0403a42c23e8a0649150b720703a494192864abc1585621d1ab82a01482549c0f149e1b03605a26083c609201f58410ac48c7d612201524a76a120e606a))))))))))) (.step 51 (.step 31 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.sum 29 19 0x42b3902031608580394450019621002b3b12831609281dabc321d3921d0346104838f60b009ce446039c221078780f876ae0cc085641e068c2400e9c923086c884800e506a)) (.step 72 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 21 (.sum 27 19 0x1ec7902014a2240f8842c08888a04839080587625138a49402f186407810e9ab60152262412272c0b02b3111898520102f1066080410c0781230444212011106a) (.step 45 (.sum 21 20 0x802046a1089c08802242c702270b12501c8640a02a202091d10002385c404441f20e05c0f8380cd5005a5a2400e0218231201c06a) (.step 30 (.sum 24 18 0x80c40800f4102e642c116450012420078c4a0a849411f43223e03c12685800e44611f43611f03e11605a03c41e04047e02049222c424) (.step 48 (.sum 19 18 0x2f2041c42c1c8a00b128424a0bc3240054580f0582c06446048382d0d8581f4e0602e0cc08218e2121706a) (.sum 18 17 0xdc08710b14450230383494360a83c12150b81c44320f9906025078e48014240149215132d424)))))) (.step 21 (.sum 24 19 0xb4a408308c1a03f4480b142c2244501604200c544a1c3494044c325e902a5e9412308c1605a4440df4460ea41c08906611208644842408906a) (.step 48 (.step 43 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.sum 25 20 0x862a040ae10b09d48a01d64940d6619169015908c0541804120a642c04690b81e288819444603e01f38781806b20cc18048000b0430d3824086084835906a)) (.sum 23 20 0xa6c810e410b09e22805ac4a08081c2092504561919005608c0545a9048272171b203e3100c04541987823f0ba4800ac10c3a82420421211506a)) (.sum 21 20 0x1f2040d2179cf870b1c2c0161a0c3140189285a02a2a2000df0b83607c0545281430029078a89001c08617e4629a242f08488b868))))) (.step 43 (.step 72 (.step 24 (.sum 26 20 0x1bd102050805e3ff508838342c0a110d16b345028400c00954200e0d252ad30561ad904802140010c70b80cf4460991108508066262d2004318900569248293424) (.sum 30 21 0x2336e4081be1017831e2422190990b037c24346f84114041d48300c2151288c70494df0801595bfb412193610b8382a44408d911188b9241c06bd51086f8406636149200284a08613b9a24083a9404)) (.step 45 (.sum 26 20 0x80cb020b384220d250b0f2d450264515034949413230c9e5a0561b6504867341604290b8426c44019511803ec42d5c416809d41e220d200991090035524899106a) (.step 24 (.step 21 (.sum 27 20 0x376e0bc29db0681c722405de42c1bb786822591402db21003f044a12ec92844b0159722015251a412108c8004c330602732231bb7066cc8c0b40e60218ec18488072492) (.step 46 (.step 48 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 20 20 0x6e40857c1a1242c9045072030014541249400c32e60561902a0b4125d40030c2e0b4425a0600941e680823a0903a4240106a) (.step 65 (.sum 28 20 0x330d05e11904220d3642c1986c34393805c160645009ba4200b35c4a119c4943938412163c418103742e038e444046a446330d066e23a05a4fa9082046608635400912c0c424) (.sum 19 20 0x4d8101d0b16a2825030028a81d25006194c056320541704906001542e0b8888c1801e0f26480571044e24072120106a)))) (.sum 21 20 0x162041b8179ee870ad42c03a1a0880c018928690562d0151510008a85d4f06007033071078a89000a8863024633c241dc848ab868)) (.step 48 (.step 68 (.sum 23 20 0x51c8100cc179e060d0b842c033868b88171f82284060300fc929f80158e88150304123c985c0c11099203003306612c83cc492001d0441ed090) (.sum 21 20 0x75e041901719e8a02d03011a2a07d250238648105613a090390b8298881f41c096210f8181169001f088150480dd0a23a8482306a)) (.sum 21 20 0x162041b8179ee870ad42c03a1a0880c018928690562d0151510008a85d4f06007033071078a89000a8863024633c241dc848ab868)))) (.step 30 (.sum 18 19 0xc40840178ac1a111402030071282494201586412400f00c181907084364019bc05a092002086342444404) (.step 19 (.sum 28 22 0x2d4905e0ade42c16a4c340e304501e7d830022e4200794c4add4a0260ade4941c60056239d41219a603c195e40c06d8c2e026c44638c241c00734420cd34362d49066a6f405a09f4091239d404) (.sum 22 23 0xbf05e0110e00442c16b0d02340a0691406e03003712ad4026049253160560d90489003c36d030f441c1210d8b5066049200150860292306e09101c1a001404)))))) (.step 45 (.step 72 (.sum 26 20 0x5e6102219842250a110142844e081d15000bc4a1039250103c3219f10487fe40006b90b84ca44401e111844a41c0251109c4405a39e920040e08606b824020706a) (.sum 22 20 0x61d0204a4222451002542c2451386c454011128254940d90c8494120790004fc160270b82f44401511a4105a041078674801b02406c06a)) (.step 21 (.sum 30 20 0x23d00178e9db43808731120692542c11e810d024684501f615080125b44a0d201250e9db056425500a8f428412064b1118022c40223d0019b4b4305a1012221809804928721909074ed868) (.step 31 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 22 20 0x2290200905e5830688b4380850b004c343411401a49422c158c302a2d900075c2e1000f8090665fc1681241e2d82083e886cd909045868) (.step 65 (.sum 23 21 0x13805e3ca87035d0b04e21a0a840a1208a023d0801aa2504c4943ca0ac0900a87220908e42e01088c4e019baa82d03c48035410419e21a752120f2868) (.sum 24 21 0x1cd40811b43808442c2e545003745406849401bc3211b05628382a0b64121a8c2e0d283e32405a04841e16c4804f988207188605b4929a542408d86803706a)))) (.step 30 (.sum 18 19 0x1d408850b0f45009150640e0925054326c158d82a09048803c110d9183e88168a480102181492e5090206a) (.sum 22 20 0xad90226a42c401140bf4540571285840e0d92505fc327f0158b802a1790489203c0610704943651c0f8be48016821804492ff1090bf06a)))))))))) (.step 45 (.step 19 (.step 72 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 66 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 23 17 0x425408550844be1100732162f844e08f894399250922090988581a485c2ed110092232f805a07c83c5f02086904802c492) (.step 65 (.sum 25 16 0x88aa0417510887288802ea42c1ca22704010803e78942ea49426242c0c690b80ce8880aa4461ca02d048107909e104055090) (.sum 23 17 0x7d74084148805710b1052270ff44adf604c5712512002c22fc2e04e88c8281698720f036480432105474210be44801b492)))) (.sum 19 17 0x4bc08a8844cd1007a163344e0a894070387a4a22c121585c3b1101a0e3305a489006021054480a428))) (.step 52 (.step 31 (.sum 18 19 0xc4082b06a042211101044e190801c4a09250443a190481c1805058803e40168841e111f824802c2442068) (.step 24 (.sum 21 20 0xc52044a9100b68599f0301f22a3e80985a9281f432b421d0a5049808000542e29a0e0a5108c307ce94801f24603c2409185095068) (.sum 26 19 0x19ecc084c911005f783004dd12a74202609930385f04944c910e8f7dc1204bb0b85ffc440455118d2241c07440f886b48009b024413c49226481a0bef404))) (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 21 (.sum 22 17 0x34b4080390888244027d0b08244e2050805544a27d251e902a2f90483dc1831416014c2e155118e140220816825492) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 67 (.sum 18 18 0x31020a43841101e42c6913b00264d03824943c0a8fc182f0b9a05ae5078547e3820970864c2405068) (.sum 20 19 0x244080bc1a874223b438304401a42c6b44e064940a02a03c121fc001142e03c426b05a03c1e2308209886278901d868)) (.step 65 (.sum 18 15 0x2340831088c440190b0c44e031286494800a834181e160642e05110644630168f082) (.sum 22 19 0xa2408f8908a804385b91017442cfb9138344944ec0a84041203b060120584170bbee05a221078a4480488209e00900c924940068)))))))) (.sum 12 4 0xc22c4e82685a)) (.step 24 (.step 31 (.sum 25 20 0x85a6040a791004328588bb44e5ac8180f151504329281e2c3266321d10ad04804d88835f41c0eb6210c3a0fb6920b4659480663246045d248a1185090106a) (.step 30 (.sum 22 20 0x9f10216542c2680c0034540911283140e0e12504b4322810e89641224c0f00341c01910849c3625a0fa7405a1ad1f85c4802812309d06a) (.step 19 (.sum 20 21 0x704083742c164508c03014454960260c4940a4324a43a09412394003503c1f41c094421ac361583eee05a424804a48c2c4243606a) (.step 43 (.sum 20 21 0x704083742c164508c030144546a0260c4940a432960564a43a09412394003503c1f41c094421ac361583e5805a424804a48c3606a) (.step 21 (.sum 23 19 0x89020d3a1600fc342f006014908042e0702f4942748745240a842e0903e41c0138842f00f80fa2956405a07c9004e92301f24915906a) (.step 72 (.sum 22 21 0x884405f90b031c341f9139180300331282a4941490e8a302a15904850c2e099070aa03e18d14a5605a1e92005248c14224012492029090b506a) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 67 (.sum 19 20 0x9c8115d0b062273b030308a83009882070549418864a10e92c151340044078450d9441f3405a461040421942461006a) (.sum 18 20 0x89023142c291425030211503494110c8e43a5a0a95400400f1041c210d9a83e8816950821c218e48c51090606a)) (.step 65 (.sum 28 21 0x30242c061ac34065e40a12d0c0e03024942f4e05616e443a02b6c12053242e003c446023ec420c35452bbb205a08c1c1e03a9c7a0f29480273d08216e448c17a70912f4e424231906a) (.sum 21 22 0x1338100cc2c12e2723e0c0688a82582609e07033250348645bc3a2881504504a0c0781cc1c41a1b1e21686b900b80822de462e0244119242786a)))))))))) (.step 21 (.sum 25 19 0x409d02117e83423b42c249a2a13a3038476928249c3249321d3d840a8d898248bf416069a2204291181d8838029c4292602d24992303b492449306a) (.step 68 (.step 43 (.step 72 (.sum 29 22 0x46e485815df434448f228054ba0c03e2881c1828494891e02b022210e8080e054332741210a0e17044491100e528842bbe45223fd02d10b292001694110088848c0d19048035d9248688c0d42a5d404) (.step 19 (.sum 29 22 0x444985813204340065628082c60c0137b8953d22026090ca0703561250032a0ac11e7c3a1675209051b50b8039488c147441c132022937f4e168299911011e7c8c0e4ac48004c1248704f0d44163404) (.step 30 (.sum 25 23 0x92f06806c85801cc3407222802f60c043404c0c540e01b24a0f8815810c87412c02a04620910200f0248838204436220a2940781680c490008648c184848811924898e0d417b404) (.sum 20 23 0x842c0c43401c0a14030980261140e02494980560e43a0a02a014122003c23c0c014441441c10436184520c480060880e48c140912606a04c04)))) (.step 62 (.step 31 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 22 19 0x39fc082310b113454369038504942270c9b343a1c904866c4402f1085783ea00168da07c5302083c0886cd2301bc282bd090a006a) (.step 65 (.sum 21 18 0x788105a42c11a10265038149285043a118150110484b85c04442a002d3b81f0be8fc3e48038441140220a09185006a) (.sum 22 19 0x2aa4083410b0d745452d0382a4941af0c95043a4ec0a8b0c2e2080f9e405a8cc1f02547e499202118822982215048c4110907906a)))) (.step 30 (.sum 21 20 0x7c2043810b06a8a0134542a207031250588648a05615a1d1680a88a07822c3633c1f47c168980f854480028440ad231e88481806a) (.step 72 (.sum 18 17 0x18408890b1045009128840e112508056280a88412170b8f03e60168a07c111f8c480162428424) (.step 50 (.sum 19 20 0x1881021069821604c202d81c09251f02b1043a1e054d1048b81f7e05a1f0f8f31f872401048c1012268191f2121006a) (.step 55 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 67 (.step 48 (.sum 19 20 0xfc8106d0424216334542881c11250ce192043a3c05421001701e174362e07d3018098374207c381045821902460d864) (.sum 21 20 0xb420445d0b1148a89740e0724a1150c8d80ac7043a348151ac0f06b86c6b83e020300681b9620f83547e310410c8218e09186c424)) (.step 59 (.sum 18 19 0x24408910b1045031150a40e09250643258158f02a11000c03c190d9103e261b8607c382082886d90902876) (.sum 21 19 0x1110201c8345442c182280411500c928084325302b0b40a8548002041c2281f0ae1b8500b42a082104430382460c8481b876))) (.step 65 (.sum 21 18 0x788105a42c11a10265038149285043a118150110484b85c04442a002d3b81f0be8fc3e48038441140220a09185006a) (.sum 23 22 0x238a0403a42c23e8a0649150b720703a494192864abc1585621d1ab82a01482549c0f149e1b0e606e06c0b44c01f0c12403eb082158918fac24402a494ed424)))) (.step 19 (.sum 12 4 0x82685685ac24) (.step 52 (.step 48 (.sum 22 20 0x190200f41a53d138208308400985dc0e005250c943a01e0a80b83e4bc1800806e1561f015c7e01d200488880212302f8911821a041404) (.step 59 (.step 51 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 54 (.sum 19 20 0x98810b90b172272e0265081c0925082191043a1e054b80f0ba1b200660b0dc601b1c03e1a47e1c1045a220824615876) (.sum 19 22 0x2620404440928580914028182640e08928350c8d21d1e02a42078430d8ec1f1a066040d8801f0e0410a088349181424442120a404)) (.step 65 (.sum 21 18 0x788105a42c11a10265038149285043a118150110484b85c04442a002d3b81f0be8fc3e48038441140220a09185006a) (.sum 18 22 0x9902024401d0b014500a0c1340e092506c32350e8f02ab80f1743604180d066401f0e480762085088352320091110905404)))) (.sum 20 21 0xa42c144340840ae244e1e030e20261640e024941043a0f02a2e03c3c40c2241c17436280663886e0e480078881048c1e09100876)) (.sum 16 21 0x6408f42c644e383060266c0e1494843a782a7c00403c1c1c2436983e6060306e7480848c389174045076))) (.sum 25 22 0x906810519438476a164d9513864006045b0261dba0705a125046f0543414127d781e11690701468847d7c364f8837517c1686ac9009f148c190048853d248f0a0d0640404)))))))) (.step 46 (.step 50 (.sum 20 18 0x214080e42c8405c114540a49408c322643a504120d444144025405a1807c040882648c104920e428118641506a) (.step 31 (.sum 27 19 0x1080902055d2161f45454309882814992507d1619200c43a057e88448240f8302201031c05a07a083c16502210062460924492051e8505aa619120921200c706a) (.step 72 (.sum 23 17 0x4864089708593e017123228020420144894419251d92090ecc2e03c888019118ec81f04640248c0b43b22404024948c424) (.step 30 (.sum 28 22 0x7d104081de641a040e44809c84400e1842c078405c061cc4a09b64941384c32031843a459403c22ca4361e8b452868c05a0a2e41e0462088031848c1de609103c2492161006409c842421a306a) (.step 52 (.step 57 (.step 48 (.step 19 (.sum 12 4 0x82685685ac24) (.sum 20 20 0x4c1a9d05c8c44e0d83003c4ad8026064944c43a364121840c0403e424028c0601b07c180881209114492144282606803404)) (.step 49 (.sum 20 21 0x40408278629242cac05c1d4542540e084940ec32860563243a2702a6b4120403c024364503eda0600241e3248c0e492864241506a) (.step 67 (.step 55 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 59 (.step 71 (.step 54 (.sum 21 20 0x4f2040d6188d68202044014216081138868a80449410e190780a8d08004e03c13a1b01c0f8860dd2c06c2120f0702082c10c4c08e) (.step 58 (.sum 19 20 0x3c810bd0b0e82e0945404928130c9602b1043a1e054040f0061b1683e900d82d07870411048c0e11cb109038350c874) (.step 56 (.sum 21 19 0x279020408802842c1022710d1511481c0449410e190780a8d08004e03c13a1b01c0f8860dc4241e0e04105821a580e035874) (.sum 18 20 0xa1022542c29140e4543503824941d0c98056190e8f02a05000b03c170d9183e201b8b41e38208648c081c2c424)))) (.step 71 (.sum 18 20 0xd1022842c20171445409250a43238159043a3c0a9003c210d8f03e0e1b9a41e38208788641231608e390900876) (.sum 18 21 0x3440859042842c20171445409250a43238159043a3c0a9003c210d8f03e0e1b9a41e38208788641231608e390900876))) (.sum 18 21 0x2a4080a18854108d0b0f4541d03824941f0cac056410e8f02a1d000103c030d9683e2c1b8b41e38209048cb1090c076)) (.step 65 (.sum 18 18 0x1f021d86223120542c1d1412c1415250e43a360a8cc2e0f00870602b07ac8821c21870911f2487068) (.sum 19 22 0x1ca040442c360b845140c22a0f40e08928310c9382b0a43a2d0542904a681e26c361c0dc1d07842403a08214918e82442a4949424)))) (.step 19 (.sum 12 4 0x82685685ac24) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 20 21 0x2a4086942cde44e22830de0264bc0e074943843a3482a2ac005803c2c4362483e020603806e13c1e31082190863848c2289145404) (.step 65 (.sum 18 18 0x1f021d86223120542c1d1412c1415250e43a360a8cc2e0f00870602b07ac8821c21870911f2487068) (.sum 20 22 0x184081642c9844e178309802630c0e054942643a2282a0441211c006d03c36c362606e08c1e1b48031082110862648c48891024922f404)))))) (.step 69 (.sum 19 22 0x3620418440a285850170422801030048a8c9038224a1543250874780a9181e11c363907cf1078e240140885011404244103902404) (.step 55 (.sum 22 20 0x221020374383110b06045015d1500c4940410c9150561680a85440006c0f00dc361f20f81906015c1b84007c151200410860dc22a0c424) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 19 (.sum 12 4 0x82685685ac24) (.step 59 (.step 71 (.step 60 (.sum 19 20 0x800c46112022201242c108a183018724a1443a3605463000ee1726402100c1821e0183e0e088ed11c20244e2490a068) (.step 60 (.sum 24 21 0x11f40885286242144817c42c0dac3400c4500500301d249401843a44402a3b5c2e00c060c1c8780190820908881b508a38908e14c0912214920e68680a0404) (.step 60 (.sum 18 23 0x14386d04104400d0d1144e200c0b40609250f02a89002b03c570d8183e151483060141b9b0783c1f0e08214218108a5023a3091) (.sum 20 22 0x6641a6043810440304342c05c3a44e1e030024940f02a78412b440c1703e0e86e78078ae07c0e0823e8866008a3e08e0c091364240e876)))) (.step 71 (.sum 19 21 0xc4083c8590913850184202604928410e878150c40034078350d8501f1086e0c83c382083c441048c2c11c28244a20200876) (.sum 19 22 0x6204164103c8590913850184202604928410e878150c40034078350d8501f1086e0c83c382083c441048c2c11c28244a20200876))) (.sum 20 20 0x3ac1a4842c31c34418300c4946043a5a02a594007e40c8a03e63452b00602c06ec307c54082410866048c7c0910540497076))) (.step 65 (.sum 21 19 0x39702084858344543a60706d250348648f43a0a0150930483785c24c44b602d1d50784a8fc744802944109c2211e9185b06a) (.sum 20 21 0x64385e440034342985c2183005c0e0f4944982a34412fd03c7ec360703e7887c01480aa0821d0860608acb8911a4926442443404))))))))) (.step 19 (.sum 12 4 0x82685685ac24) (.sum 24 23 0x9842c15dc3408d40af1444e203030004c4af1402615e40e02649410a43a0eb02a01341230203c40640c0014441814362bb45226f07c0e448007208810a48c2030913c5072))) (.step 67 (.step 71 (.sum 20 21 0x74385042cfc05c244540a49412432270560902a584123303c19c361783e6a4022705a4a07c018862448c1e08e2c4925242415868) (.step 71 (.sum 23 22 0x24720450742c7cc0b80fc0c11322a0584942268647c10e8d68151344124d60784d70d8ebc1f16241e1ca10c899230fe04703f0911349240d90900d83407e404) (.sum 24 22 0x1aa4084d542cafe05c03903022245408049411143216043a0f302a2a903c154c3619e83e3f84021de07c0b708622248c3bc08e0390911de4920c2424061068072404))) (.sum 21 21 0x6540820a1c2850b0a80b81d4501722a0312502e8648a0561d4150a9048ba0782ec361e01f29c168640f81a8861724605524a6684837868))))))) (.step 19 (.sum 12 4 0x82685685ac24) (.step 51 (.step 31 (.sum 29 19 0x4262702049e08583678c0e0c6124a09c050c8f40c87426eec1212726220013d1182e2c07c4e02066580802d0b951078bda69000c2e0883d03246002d92485c588482c0406a) (.step 50 (.sum 20 20 0x464086e42c2bc0e054940a432690562843a2082a41c1200c423483e14066b905a1a41e4b47e224802848c20864694241406a) (.step 30 (.sum 25 20 0x9d420402391203d088058a42c0bc02e07a11381c589428c4140b324a0ce30c8de40783794360c881f02051480380b423a41e08104402292488d40c808106a) (.step 52 (.step 55 (.step 59 (.sum 18 20 0xa1022542c04170c4503503824941d0c94056110e8f02a340f06c36420f8e066201b8b41e39200448cb10902076) (.sum 19 19 0x14102252160205c168a069038224a0e4329e0ac890e8f0152e03e380cc5a1b8b20f1c4802a9196109034340f876)) (.step 72 (.sum 20 21 0x164081f4106242c06c34b844eb80265640e084944043a3c02a2e42e0d4524d06e7c05ae041e1e47e384805a0884048c2e0900f864) (.sum 21 22 0x208800242c15a1a26902a0d0b97844e1ac185a80982781c034940521d05a0a88a07822c362b2291781b8b50f815480042460d6244020d06b404))) (.sum 20 21 0x97c082b43824c106d42c3005c074941bc32320563202a6503c00c4432c361a83e370663205a2541e304803748c128649442431068))))) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 31 (.sum 22 19 0x232c080e50b02e05c0ed1409a45416b038394941350c8de43a15f04857c440ac0f94b05a0cd078e00823792300a4283310904406a) (.step 72 (.sum 20 19 0x40408b242c024341405c604504040e0c494280565a02a1dc2e4f03e040669805a5241e54082080881d890e84240406a) (.step 50 (.sum 21 21 0x92408762160ad150b481c0a4940ae19370158a08744b02a40a090050b8e207d7005a1ba0f2551f88c1045048c01848102191b88482506a) (.step 30 (.sum 25 20 0x9d420402391203d088058a42c0bc02e07a11381c589428c4140b324a0ce30c8de40783794360c881f02051480380b423a41e08104402292488d40c808106a) (.step 67 (.step 60 (.sum 23 20 0x1988106710b0d902e0228301888284a10181124a11043a1fe05420b0b84101f44005a2c483c5b41e0770410760862209180202443103211006a) (.step 60 (.sum 22 19 0x113408345120e642c01d0d07b4141a12506243a4c80a900c2e038199c005a49907b0187816c2087e0861892306b4927881907006a) (.step 60 (.sum 20 21 0xba4080244858c102642c5a85c08830424541dc146b40609494214324243a4082ac503c62c3658c1e7c0783d0821d0864248c84891) (.step 48 (.sum 17 14 0x18341410121624172889c1830a01350180283c607810431024070c89404) (.step 49 (.step 59 (.sum 16 11 0x2862242c0c34240a140e5412c0601066447e306a2076) (.sum 18 22 0x61022142c24170403019150d40e09250343230159043a3c0a8503c0b0d9483e30180341e38209048c10244c42421010a076)) (.step 54 (.sum 17 14 0x183438620a08090b120b9444e0c185009a80d8141e303c0821881209404) (.step 66 (.sum 19 22 0x212043942c0206061150da07034941886420158c21d1682a1e0781f0d8d81f0806c3683c111f8a841190843091804244421202404) (.step 55 (.sum 18 18 0x49021242c08170845019150540e05250343240158782a180f03436220f8606e0d0787082142120424) (.sum 15 12 0x1868902982e444e10610098609106620dc21e083e1c04))))))))) (.step 52 (.step 55 (.sum 22 20 0x5e10218742c0ec170b04501e91505f40e0592503d4324e01581443a2940a85703c0af0d8d183e1e81b82941e26820828086a110900a068) (.sum 22 21 0x384401a50d17a40aa1a1733e44e1ee0c30602606f038074940d20a89903c1330d80403e348198d206e028168ee87c0c42080f0861ee244f7404)) (.sum 20 20 0x24408374385a42c3a05c3045008030064942f0562d02a3103c18c362c83e5f05a3007c2a0822088608091c64241b86810404))))))) (.step 65 (.sum 21 19 0x39702084858344543a60706d250348648f43a0a0150930483785c24c44b602d1d50784a8fc744802944109c2211e9185b06a) (.step 60 (.sum 25 20 0x28920412710b01ca8a85c34060f720703092500e58645a443a286815036104881585d2fc05a54da0f170c1e073c90065c8821ed04416912300d89244bf06a) (.step 60 (.sum 19 18 0x112041a42c0a8a8bd038224a02c3240874780a8ba176c05a8483c821e09a3f1c480491045822102461b06a) (.step 60 (.step 31 (.sum 25 21 0x13f840814c21601d41706128a81b8c4a3c6203094525030986431b43a154a17015511833e07c04805a0bd20f1e301e00ea90006f0820238440c6d23067c84801206a) (.step 52 (.step 72 (.step 50 (.sum 20 20 0xa2408df42c1d450334545440e0a49419c32c40565543a4b02a5f4127303ee105a3741e6d47e464803348c2f864dc42411068) (.step 59 (.sum 22 20 0x171020904404290b0044347d913a4e026529038124943a10e88702a19f0b808066941078cc47e1f9200f688819e240740681f61a875876) (.step 55 (.sum 19 20 0x5c81041041f2161e05c488a0151500e25064940586460158f0150ac2e4207c3c1b8c20f1e480151202c19302120a076) (.sum 20 21 0x164081f4106242c06c34b844eb80265640e084944043a3c02a2e42e0d4524d06e7c05ae041e1e47e384805a0884048c2e0900f864)))) (.step 48 (.sum 21 20 0x320403d04010880ef44e0c4186000986d81c014944ca1d01e0a81707cef0601ee0f03c1e01b8fc074801a44409e244990d022404) (.step 30 (.sum 22 18 0x85d020fa42c56514064c0e0b52504dc320f70489b03c07f1084dc3619a0f98b0601b10783747a3012000f4920c9132e4424) (.sum 17 23 0x31020d82044400a161c17028a020301a2a0b01829281c321a1d1e0aae078bc36083007078d0f0748048410d23231226424)))) (.step 72 (.sum 22 20 0x2450e03b4401750b0394342a1028db05c0151381340e0292504b02a0e70b87206685c1683741e1192001548c0e6240dc42414c1a08706a) (.step 30 (.sum 28 23 0x1725408063e448002741000ef440034442c025d03013b1406034449402f743203b243a0af982a239703c11cbc361da9066856c05a186b078015107c058a48003b248c1ac809102c549200ef424215b06a) (.sum 17 23 0x5102028706c102a161c17028a074543603052507864c0563c155c0f1786cd05a2e0f1a1e0e90070823a4636246c8484068))))) (.sum 12 4 0xc12878882c04)))))))))))) (.step 43 (.step 31 (.sum 32 22 0x241cb408078a9c2c07c57c344a96cc501628103010904c94b14080561471c43a2ab37c120762b42e05597c463b270c1c0a8bcc420e09783e0f8af4522949085a13d81c800905b0881471c48c0aba649223fcb06a2c502404) (.step 72 (.sum 27 21 0x10f642c117a868c5211404ec018011144a15709298a401583050151b7841215cd85c2b91110d8f20e055503e22f48a45280168a0c240046c0880f3d12018a12488bd03513b0404) (.step 30 (.sum 25 22 0x41481030641a00e61a057114017006004dc4a03f24a0ae01580dc05418641225001e09610704a086c01603e26ca2948201680cc9000aa0881df04880a12489b20d4170404) (.sum 22 22 0x33d0b021434421140610300c1252100561900a878412159000b903c011030284445290705cc361de0f84245218120050088184244284921081a8be404)))) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 31 (.sum 21 19 0x52d020068586945022a2a0171285492822c3222a1d145048668003b4441ca0e03c0f8d20b4840821384411523046850f0424) (.step 72 (.sum 21 19 0x5a5020488811442c632280240c0388942740e2124a0a00a92682437c2e11a221ec0f98c0b4a8082120440d22436084812404) (.step 69 (.step 19 (.sum 12 4 0x82685685ac24) (.step 59 (.step 55 (.step 30 (.sum 20 22 0x424081b41a0c42c0c4500103004c4a0640e0649407c32124123003c1843621452b005a1047e06082020881c091184242906a0240408076) (.sum 22 21 0x1fa4086d90b0b445020d1500fc4a121038264941170c9580560210e88202a0f9048084001a80f0354363940f88306e2382083a08802022ab8424)) (.step 30 (.sum 22 21 0x8a408149068344400b10b03444e0400c007c4a0a10380e4940370c81e02a079048ac03c1590d8914522bc1ba8805a098208620910810101e076) (.step 48 (.sum 24 21 0x7a9c0830f4403e742ce7344e1ce0300d944ab64026157c0e15f4943f4c126ae03c090c442d941c35743645306028806e1b00821ce09110442839c404288076) (.step 62 (.step 51 (.step 57 (.sum 18 20 0xa1022542c41140d40e09250743248158643a3c0a814002c0f05c36460f8206020198b07c38208608a201cac424) (.sum 23 23 0x2991000da16080434a2a89c2ee0c25b01305fc0e03692811d0e826c1501941202580043c0f0bba0601944425b83821f0d8a3a2900706011610411c2285dc48947072)) (.sum 23 23 0x2991000da16080434a2a89c2ee0c25b01305fc0e03692811d0e826c1501941202580043c0f0bba0601944425b83821f0d80383014706628e0dc22c208238450bb891)) (.sum 17 20 0x960451100a85814501c181125050545c1296001c0f0b8883c36201f04181f0f9108238440e246c8487404))))) (.sum 22 22 0x55902136c1a201140248300491285f40e08925022c324b815a0a43a12c0a84841234c0f9c54526b81685e08200c2220a08a56c24424424125011c5076))) (.step 57 (.step 51 (.step 30 (.sum 22 22 0x2f90209a41a0410e03c45002b128124940530c8a00560780a82a4122e00f02841c1710d80a03e1fd14ad805a0a8208260880402289a0914a10907f06a) (.sum 22 20 0x221020374383110b060450031250104324541585a02a1510001b03c1010700dc361f20f857066064168540821042203708a15c1ca0c424)) (.step 59 (.step 30 (.sum 20 22 0x424081b41a0c42c0c4500103004c4a0640e0649407c32124123003c1843621452b005a1047e06082020881c091184242906a0240408076) (.step 48 (.sum 21 22 0x209870604404c61606f0d16989c2b83066e2a031250b4054854008a01e0990312e8388a4365a430150208821110488a15c48ac109062808cd876) (.sum 21 21 0x6e438472204c50b06e868324502b818061251680550a4004681e1310325c83846c3666c1f0c818150104820883704515c246c084862404))) (.sum 20 21 0x98c2c1bc3450c502b8300c4940f0560fc3a5a02a854002640c9741c8a03e370665f85a54082410880fc8c2b891b04243140446876))) (.step 30 (.sum 22 22 0x2f90209a41a0410e03c45002b128124940530c8a00560780a82a4122e00f02841c1710d80a03e1fd14ad805a0a8208260880402289a0914a10907f06a) (.sum 21 22 0xdc8706844082a1618d0d25c89c830300c24a2d00a964800b903c7e206619070b986cb783e1902d2a020904110c608a2c24620c244b00e40a404)))))) (.step 65 (.sum 21 20 0x9660401f0b0e18a0284541664a0510c8568745a82a2ce090330b85d88815c4620e0e1f2168b390025882128440ad231c28480306a) (.step 31 (.step 46 (.sum 21 19 0x689020608588a05c22a2a0471286092822c322721d2080a9148242142e042220791183c07c2405a31841139230788480906a) (.step 60 (.sum 21 21 0xe5c0804a16186171128a0264540fe03085250268642643a0c8150b30483d85c2cc440381f2241683f0f08e4801e0410602204c91920424) (.step 60 (.sum 21 20 0x9f6040610b1448a01b45408a25073038669280dc320da1d0140a8db8243f42e14e222881688d0f08a4803b44106c2203691944424) (.step 60 (.sum 25 22 0x2e7681018c4401172160fd817039c8a00318301c222a06f5128f9c80c2e84940e12190e110e859785c13d4440e401f07381690620f03f648005d0440e1123038e8508b8424) (.sum 12 4 0xc12878882c04))))) (.step 72 (.step 62 (.sum 18 17 0x18408890b1045009128840e112508056280a88412170b8f03e60168a07c111f8c480162428424) (.sum 22 19 0x3184089690b0d04500300c06a44a211250280566a104863c2e40c0f8f805a0781f14447e1312003008817e2404642872109018404)) (.step 30 (.sum 24 21 0x2424080c4450015c4a04040e02e49404bc3219005608202a05641225803c01841c12c43600e03e1c145295805a0964801e608204a0881e60913184241c106a) (.sum 22 19 0x964084391005f8300231283940e0c1250ce02a1f904afc03c4510717e4360400f854480816208500889942442e492439090bf404)))))))))))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨x,b1⟩⟩,⟨⟨B,N⟩,⟨d8,⟨b5,I⟩⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨e4,d5⟩⟩,⟨⟨C,g5⟩,⟨p,⟨a2,E⟩⟩⟩⟩⟩,⟨⟨⟨⟨t,b2⟩,⟨q,c5⟩⟩,⟨⟨L,e5⟩,⟨W,⟨c0,M⟩⟩⟩⟩,⟨⟨⟨h,F⟩,⟨c4,⟨d4,h5⟩⟩⟩,⟨⟨J,g7⟩,⟨g0,⟨g3,G⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a6,s2⟩,⟨S,V⟩⟩,⟨⟨j3,a3⟩,⟨c3,⟨e3,n⟩⟩⟩⟩,⟨⟨⟨P,B8⟩,⟨j5,⟨C8,r7⟩⟩⟩,⟨⟨k1,u8⟩,⟨w6,⟨n9,l0⟩⟩⟩⟩⟩,⟨⟨⟨⟨q1,r6⟩,⟨z9,z5⟩⟩,⟨⟨plusadv12,plusaug14⟩,⟨plusaug24,⟨plusaug26,plusaug29⟩⟩⟩⟩,⟨⟨⟨plusboost63,pluscut0⟩,⟨pluscut4,⟨pluscut8,pluscut9⟩⟩⟩,⟨⟨plush1,plusparA⟩,⟨pluspolar62,⟨plusprev,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r69haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤15*k-4*l-15*s+5*a+11*d-1*o+56*i-7*b+16*yy+6*H+1*T+8*v:=by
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree69haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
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
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r47;omega
 ·clear * - r38;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - la;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pa;omega
 ·clear * - pb;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
 ·clear * - prev67;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionHaX69
