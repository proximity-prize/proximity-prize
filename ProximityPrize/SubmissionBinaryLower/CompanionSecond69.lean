import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.IntSum69
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionSecond69
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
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
private theorem cop69 {D:ubN} {s:ubh D}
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
private theorem uAk8 (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0∨ord x (ext (planeMap q))=0:=by
 rw[ucj,ucj]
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
theorem uD2t {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182):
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
 have gn:=(A.uln B bn width).1
 have xn:xx≠0:=(_root_.map_ne_zero ext).mpr (nz69 _ gn)
 have yn:yy≠0:=(_root_.map_ne_zero ext).mpr (nz69 _ B.den_ne)
 have rel:xx+ν*yy=ext (planeMap (C A.gamma*B.num)):=by
  unfold xx yy ν NativeAlphaData.secondG alphaG
  simp only[map_add,map_mul]
  rw[add_comm (_+_),←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have red (x:L):ord x xx=0∨ord x yy=0:=uAk8 x _ _ gn B.den_ne (cop69 A B)
 by_cases h:∂ (xx*yy)=0
 ·refine ⟨true,1,one_ne_zero,by simp[spatialDegree];omega,?_⟩
  intro x
  have k:=flat_order (mul_ne_zero xn yn) h x
  rw[ord_mul x xn yn] at k
  have r:=red x
  exact ⟨r,by simp only[ite_true];unfold xx yy at r k;clear * - r k;omega⟩
 have yd:deg yy=B.den.natDegree:=by
  unfold yy;rw[uec jK _ (nz69 _ B.den_ne),spatialDegree_algebraMap]
 have ud:4*deg yy≤4*U:=by unfold U;omega
 have xd:xx+ν*yy=0∨4*deg (xx+ν*yy)≤4*U:=by
  rw[rel]
  by_cases z:planeMap (C A.gamma*B.num)=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z,spatialDegree_algebraMap]
  have v:natDegree (C A.gamma*B.num)≤(C A.gamma).natDegree+B.num.natDegree:=natDegree_mul_le
  rw[natDegree_C] at v
  unfold U;omega
 have q:=uAki xx yy ν (4*U) yn (ext_deriv (nu_low A)) ud xd h
 refine ⟨false,_,h,by unfold U at q;omega,?_⟩
 intro x
 have a:=ugV x (mul_ne_zero xn yn) h
 rw[ord_mul x xn yn] at a
 have z:0≤ord x yy:=by unfold yy;rw[ucj];omega
 have r:=red x
 refine ⟨r,?_⟩
 simp only[Bool.false_eq_true,ite_false]
 unfold xx yy at r a z ⊢
 clear * - r a z
 omega

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionSecond69

