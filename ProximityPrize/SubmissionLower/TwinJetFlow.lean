import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadStrongFocus
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Polynomial.Div
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadCompress
import Mathlib.Algebra.MvPolynomial.Funext
import ProximityPrize.SubmissionLower.QuadVerticalAlign
import ProximityPrize.SubmissionLower.QuadMotion
import ProximityPrize.SubmissionLower.QuadCompressed
import ProximityPrize.SubmissionLower.BevelSieve
import ProximityPrize.SubmissionLower.PlanePrepared
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.SingleDispatch
import ProximityPrize.SubmissionLower.QuadSheet
import ProximityPrize.SubmissionLower.Structural107
import ProximityPrize.SubmissionLower.QuadClear
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
open MvPolynomial
section
open scoped Classical
variable{k:Type} [Field k]
local notation "Roof" => MvPolynomial (Fin 4) (Polynomial k)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
private theorem grade_across{R S:Type} [CommRing R][CommRing S]{n m:ℕ}(j:Fin n)(i:Fin m)
  (φ:MvPolynomial (Fin n) R →+* MvPolynomial (Fin m) S)
  (hc:∀t,degreeOf i (φ (C t))≤0)
  (hx:∀a,degreeOf i (φ (MvPolynomial.X a))≤ if j=a then 1 else 0)
  (P:MvPolynomial (Fin n) R):degreeOf i (φ P)≤degreeOf j P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun t ht=> ?_)
 rw[monomial_eq,Finsupp.prod,map_mul,map_prod]
 refine(degreeOf_mul_le ..).trans ?_
 rw[Nat.eq_zero_of_le_zero (hc _),zero_add]
 refine(degreeOf_prod_le ..).trans ?_
 refine(Finset.sum_le_sum (g:=fun a=>if j=a then t a else 0) ?_).trans ?_
 · intro a ha
   rw[map_pow]
   apply(degreeOf_pow_le ..).trans
   have h:=hx a
   split_ifs at h ⊢
   · simpa using Nat.mul_le_mul_left (t a) h
   · simp[Nat.eq_zero_of_le_zero h]
 rw[Finset.sum_ite_eq]
 split
 · exact le_degreeOf_of_mem_support _ ht
 · exact Nat.zero_le _



private theorem push_const(i:Fin 6)(hi:i≠0)(p:Polynomial k):
  degreeOf i (push (C p))≤0:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  rw[map_add,map_add]
  exact(degreeOf_add_le ..).trans (max_le hp hq)
 | monomial n r=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,push,eval₂Hom_C,map_mul,map_pow]
  rw[show(Polynomial.eval₂RingHom C (MvPolynomial.X 0):Polynomial k →+* Six k) (Polynomial.C r)=C r by simp,
   show(Polynomial.eval₂RingHom C (MvPolynomial.X 0):Polynomial k →+* Six k) Polynomial.X=MvPolynomial.X 0 by simp]
  exact(degreeOf_C_mul_le ..).trans ((degreeOf_pow_le ..).trans
   (by rw[degreeOf_X_of_ne hi,Nat.mul_zero]))

private def recover:Six k →+* Roof:=
 eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,MvPolynomial.X 0,MvPolynomial.X 1,0,MvPolynomial.X 2,MvPolynomial.X 3]

private theorem undo_push(H:Roof):
  recover (push H)=H:=by
 induction H using MvPolynomial.induction_on with
 | C p=>
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
  | monomial n r=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,push,eval₂Hom_C,map_mul,map_pow]
   simp[recover]
 | add F G hF hG=>rw[map_add,map_add,hF,hG]
 | mul_X F i hF=>
  rw[map_mul,map_mul,hF]
  fin_cases i<;>simp[push,recover,eval₂Hom_X']

theorem push_5(H:Roof):degreeOf 5 (push H)=degreeOf 3 H:=by
 apply le_antisymm
 · exact grade_across 3 5 push (push_const 5 Dp)
    (fun i=>by fin_cases i<;>simp[push,degreeOf_X]) H
 have hr:degreeOf 3 (recover (push H))≤degreeOf 5 (push H):=
  grade_across 5 3 recover (fun x=>by simp[recover])
   (fun i=>by fin_cases i<;>simp[recover,degreeOf_X]) (push H)
 rwa[undo_push] at hr

theorem push_4(H:Roof):degreeOf 4 (push H)≤degreeOf 2 H:=
 grade_across 2 4 push (push_const 4 Dp)
  (fun i=>by fin_cases i<;>simp[push,degreeOf_X]) H

theorem push_d4(H:Roof):pderiv 4 (push H)=push (pderiv 2 H):=by
 induction H using MvPolynomial.induction_on with
 | C p=>rw[pderiv_C,map_zero,leaf_zero (push_const 4 Dp p)]
 | add F G hF hG=>rw[map_add,map_add,map_add,map_add,hF,hG]
 | mul_X F i hF=>
  simp only[pderiv_mul,map_mul,map_add,hF]
  fin_cases i<;>simp[push,pderiv_X,Pi.single_apply]

theorem push_d5(H:Roof):pderiv 5 (push H)=push (pderiv 3 H):=by
 induction H using MvPolynomial.induction_on with
 | C p=>rw[pderiv_C,map_zero,leaf_zero (push_const 5 Dp p)]
 | add F G hF hG=>rw[map_add,map_add,map_add,map_add,hF,hG]
 | mul_X F i hF=>
  simp only[pderiv_mul,map_mul,map_add,hF]
  fin_cases i<;>simp[push,pderiv_X,Pi.single_apply]

private theorem plane_4(β y v z:k)(P:Six k):
  degreeOf 0 (plane β y v z P)≤degreeOf 4 P:=
 grade_image 4 0 _ (fun t=>by simp[plane]) (fun i=>by
  fin_cases i<;>simp[plane,degreeOf_X]) P

private theorem raw_partial_mem{H:Roof}{t:Fin 4 →₀ ℕ}{i:Fin 4}
  (ht:t∈(pderiv i H).support):
  t+Finsupp.single i 1∈H.support:=by
 rw[mem_support_iff,coeff_pderiv] at ht
 exact mem_support_iff.mpr fun he=>ht (by simp[he])

private theorem raw_grade{H:Roof}(hw:weightedTotalDegree Fin.val H≤7):
  degreeOf 3 (pderiv 2 H)≤1∧degreeOf 2 H≤3 ∧
  degreeOf 2 (pderiv 3 H)≤2∧degreeOf 2 (pderiv 3 (pderiv 3 H))≤0:=by
 have ord {t:Fin 4 →₀ ℕ} (ht:t∈H.support):t 1+2*t 2+3*t 3≤7:=by
  have he:Finsupp.weight Fin.val t≤7:=(Finset.le_sup (f:=Finsupp.weight Fin.val) ht).trans hw
  rw[Finsupp.weight_eq_sum] at he
  simp[Fin.sum_univ_succ,smul_eq_mul] at he
  omega
 simp only[degreeOf_eq_sup,Finset.sup_le_iff]
 refine⟨?_,?_,?_,?_⟩
 · intro t ht
   have he:=ord (raw_partial_mem ht)
   simp[Finsupp.add_apply,Finsupp.single_apply] at he
   omega
 · intro t ht
   have he:=ord ht
   omega
 · intro t ht
   have he:=ord (raw_partial_mem ht)
   simp[Finsupp.add_apply,Finsupp.single_apply] at he
   omega
 · intro t ht
   have he:=ord (raw_partial_mem (raw_partial_mem ht))
   simp[Finsupp.add_apply,Finsupp.single_apply] at he
   omega

theorem special_ne(H:Roof)(hh:Prime H)(hd:0<H.totalDegree)(β:k):
  map (Polynomial.evalRingHom β) H≠0:=by
 intro he
 have hf:(C (Polynomial.X-Polynomial.C β):Roof)∣H:=by
  rw[C_dvd_iff_dvd_coeff]
  intro m
  apply Polynomial.dvd_iff_isRoot.mpr
  have hm:=congrArg (fun F:MvPolynomial (Fin 4) k=>F.coeff m) he
  rw[coeff_map,show(0:MvPolynomial (Fin 4) k).coeff m=0 from by simp] at hm
  exact hm
 obtain⟨A,ha⟩:=hf
 rcases hh.irreducible.isUnit_or_isUnit ha with hu | hu
 · exact Polynomial.not_isUnit_X_sub_C β (by simpa using hu.map (constantCoeff (σ:=Fin 4)))
 obtain⟨w,hw⟩:=hu.exists_right_inv
 have hw':w≠0:=fun he=>by simp[he] at hw
 have hv:=totalDegree_mul_of_isDomain hh.ne_zero hw'
 rw[show H*w=C (Polynomial.X-Polynomial.C β) from by rw[ha,mul_assoc,hw,mul_one],
  totalDegree_C] at hv
 omega

private theorem eval_roof(H:Roof)(β y v z a b:k):
  eval ![a,b] (plane β y v z (push H)) =
  eval ![y,v,a,b] (map (Polynomial.evalRingHom β) H):=by
 rw[plane_see]
 induction H using MvPolynomial.induction_on with
 | C p=>
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,map_add,map_add,map_add,hp,hq]
  | monomial n r=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,push,eval₂Hom_C,map_mul,map_pow]
   simp[see]
 | add F G hF hG=>rw[map_add,map_add,map_add,map_add,hF,hG]
 | mul_X F i hF=>
  rw[map_mul,map_mul,map_mul,map_mul,hF]
  fin_cases i<;>simp[push,see]

theorem roof_support[Infinite k](H:Roof)
  (hh:Prime H)(hd:0<H.totalDegree)(hy:H.degreeOf 3=2)
  (hw:weightedTotalDegree Fin.val H≤7)(β:k):
  degreeOf 5 (push H)=2∧degreeOf 5 (pderiv 4 (push H))≤1 ∧
   ∃A:Surface2 k,A≠0∧ ∀y v z:k,eval ![y,v] A≠0 →
    let h:=plane β y v z (push H)
    h≠0∧degreeOf 0 h≤3∧degreeOf 0 (pderiv 1 h)≤2 ∧
     degreeOf 0 (pderiv 1 (pderiv 1 h))≤0∧degreeOf 1 h≤2:=by
 obtain⟨hd₅,hd₄,hp₁,hp₂⟩:=raw_grade hw
 have he:∃x:Fin 4→k,eval x (map (Polynomial.evalRingHom β) H)≠0:=by
  by_contra! hn
  exact special_ne H hh hd β (MvPolynomial.funext fun x=>by rw[hn,map_zero])
 obtain⟨x,hx⟩:=he
 let P:=map (Polynomial.evalRingHom β) H
 let A:Surface2 k:=eval₂Hom C ![MvPolynomial.X 0,MvPolynomial.X 1,C (x 2),C (x 3)] P
 have hA (y v:k):eval ![y,v] A=eval ![y,v,x 2,x 3] P:=by
  unfold A
  induction P using MvPolynomial.induction_on with
  | C r=>simp
  | add F G hF hG=>rw[map_add,map_add,map_add,hF,hG]
  | mul_X F i hF=>
   rw[map_mul,map_mul,map_mul,hF]
   fin_cases i<;>simp
 have hn:A≠0:=by
  intro hn
  have hg:=hA (x 0) (x 1)
  rw[hn,map_zero,show ![x 0,x 1,x 2,x 3]=x from by funext i;fin_cases i<;>rfl] at hg
  exact hx hg.symm
 have h5:=(push_5 H).trans hy
 refine⟨h5,?_,A,hn,?_⟩
 · rwa[push_d4,push_5]
 intro y v z ha
 dsimp only
 rw[←plane5,←plane5,push_d5,push_d5]
 refine⟨?_,(plane_4 ..).trans ((push_4 H).trans hd₄),
  (plane_4 ..).trans ((push_4 _).trans hp₁),
  (plane_4 ..).trans ((push_4 _).trans hp₂),(grade_plane ..).trans h5.le⟩
 intro hu
 have he:=eval_roof H β y v z (x 2) (x 3)
 rw[hu,map_zero] at he
 exact ha ((hA y v).trans he.symm)


end
section
variable{k:Type} [Field k]
section
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => RingHom.comp (algebraMap E Φ) ν
local notation "pc" => Polynomial.C
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400
theorem orbit_push(H:MvPolynomial (Fin 4) (Polynomial k)):
  orbit φ (push H)=pc (φ (map ν H)):=by
 induction H using MvPolynomial.induction_on with
 | C p=>
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only[map_add,hp,hq]
  | monomial n r=>
   rw[←Polynomial.C_mul_X_pow_eq_monomial,push,eval₂Hom_C,map_mul,map_pow]
   simp[orbit]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P j hp=>
  rw[map_mul,map_mul,map_mul,map_mul,map_mul,hp]
  fin_cases j<;>simp[orbit,push]

private def retrieve(z:k):Six k →+* MvPolynomial (Fin 4) (Polynomial k):=
 eval₂Hom (C.comp pc) ![C Polynomial.X,MvPolynomial.X 0,MvPolynomial.X 1,C (pc z),MvPolynomial.X 2,MvPolynomial.X 3]

private theorem retrieve_push(z:k)(K:Six k):push (retrieve z K)=pin z K:=by
 induction K using MvPolynomial.induction_on with
 | C r=>simp[retrieve,push,pin]
 | add P Q hp hq=>rw[map_add,map_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,map_mul,hp]
  fin_cases i<;>simp[retrieve,push,pin]

private theorem pin_read(z:k)(K:Six k):
  orbit φ (pin z K)=pc ((orbit φ K).eval (κ (pc z))):=by
 induction K using MvPolynomial.induction_on with
 | C r=>simp[orbit,pin]
 | add P Q hp hq=>rw[map_add,map_add,map_add,Polynomial.eval_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,map_mul,Polynomial.eval_mul,map_mul,hp]
  fin_cases i<;>simp[orbit,pin]

theorem orbit_pin{H:MvPolynomial (Fin 4) (Polynomial k)}
  (h:∀P,φ (map ν P)=0→H∣P){K:Six k}
  (hK:orbit φ K=0)(z:k):push H∣pin z K:=by
 rw[←retrieve_push]
 apply map_dvd push
 apply h
 have hc:=orbit_push (φ:=φ) (retrieve z K)
 rw[retrieve_push,pin_read,hK,Polynomial.eval_zero] at hc
 exact Polynomial.C_injective hc.symm


end
section
open Aster71.Plane.Quad
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => RingHom.comp (algebraMap E Φ) ν
local notation "pc" => Polynomial.C
variable{η:Derivation ℤ Φ Φ}{F:Subfield Φ}
  {T:Derivation ℤ (Polynomial Φ) (Polynomial Φ)}
  {U V f:Polynomial Φ}{G:B E}{P Q:Form k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
theorem orbit_der(hC:∀x:Φ,T (pc x)=pc (η x))(hX:T Polynomial.X=0)
  (hd:∀p:Polynomial k,η (κ p)=κ p.derivative)
  (hy:η (φ («X» 0))=φ («X» 1))(hv:η (φ («X» 1))=φ («X» 2))
  (ha:η (φ («X» 2))=φ («X» 3))(P:Six k):
  T (orbit φ P)= orbit φ (D P)+pc (η (φ («X» 3)))*orbit φ (pderiv 5 P):=by
 apply psi_der
 · intro a
   rw[orbit,eval₂Hom_C,RingHom.comp_apply,RingHom.comp_apply,hC,hd]
   simp
 intro i
 have hc:η ((algebraMap E Φ) (ν Polynomial.X))=1:=by
  simpa using hd Polynomial.X
 fin_cases i<;>simp[D,orbit,hC,hX,hc,hy,hv,ha,pderiv_X,Pi.single_apply]

theorem orbit_partial(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(P:Six k):
  orbit φ (pderiv 3 P)=Polynomial.derivative (orbit φ P):=by
 apply psi_partial
 · intro a;simp[orbit]
 intro i
 fin_cases i<;>simp[orbit,pderiv_X,Pi.single_apply]

theorem Aligned.flat(ho:Aligned φ G P Q)(hU:QuietRow F η U)
  (hV:QuietRow F η V)(hp:Pencil U V (G.map (frontMap φ)))(hh:f∣G.map (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hf:T f=0)
  (hc:∀R i,(T R).coeff i=η (R.coeff i)):
  wr (orbit φ (baseRow P Q)) (T (orbit φ (baseRow P Q))) (T (T (orbit φ (baseRow P Q))))=0:=by
 obtain⟨a,_,ha⟩:=ho
 have hn {R} (h:f∣R):f∣T R:=by
  obtain⟨r,rfl⟩:=h
  rw[T.leibniz,hf,smul_zero,add_zero,smul_eq_mul]
  exact dvd_mul_right ..
 rw[ha]
 have hu:=hp.scale a
 have ht':=hu.differentiate hU hV (hc _)
 have hs:=dvd_mul_of_dvd_right hh (pc a)
 exact flat_rows hU hV hm ht hu ht' (ht'.differentiate hU hV (hc _)) hs (hn hs) (hn (hn hs))


theorem Aligned.no_regular[Infinite k][CharP k 2130706433]
  (ho:Aligned φ G P Q)(hU:QuietRow F η U)
  (hV:QuietRow F η V)(hp:Pencil U V (G.map (frontMap φ)))(hh:f∣G.map (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hf:T f=0)
  (hc:∀R i,(T R).coeff i=η (R.coeff i))
  (hC:∀x:Φ,T (pc x)=pc (η x))(hX:T Polynomial.X=0)
  (hd:∀p:Polynomial k,η (κ p)=κ p.derivative)
  (hy:η (φ («X» 0))=φ («X» 1))(hv:η (φ («X» 1))=φ («X» 2))
  (ha:η (φ («X» 2))=φ («X» 3))(R:MvPolynomial (Fin 4) (Polynomial k))
  (hr:Prime R)(hdg:0<R.totalDegree)(hweight:weightedTotalDegree Fin.val R≤7)
  (he:R.degreeOf 3=2)
  (hk:∀S,φ (map ν S)=0↔R∣S)(β:k):¬ Regular P Q β:=by
 have hder:=orbit_der hC hX hd hy hv ha
 have hw:=redirect T (η (φ («X» 3))) (orbit_partial (k:=k) φ) hder P Q
  (ho.flat hU hV hp hh hm ht hf hc)
 have h₀:orbit φ (push R)=0:=by
  rw[orbit_push,(hk R).mpr (dvd_refl R),map_zero]
 have ht':=hder (push R)
 rw[h₀,map_zero] at ht'
 have hz:orbit φ (defect P Q (push R))=0:=by
  simp only[defect,cancel,map_sub,map_mul,h₀,zero_mul,sub_zero]
  linear_combination orbit φ (pderiv 5 (push R))*hw+orbit φ (fstDet P Q)*ht'
 intro h
 obtain⟨hw₁,hw₂,A,hA,hyp⟩:=roof_support R hr hdg he hweight β
 obtain⟨y,v,z,hn,hg⟩:=h A hA
 obtain⟨h₁,h₂,h₃,h₄,_⟩:=hyp y v z hn
 exact hg.reject hw₁ hw₂ (orbit_pin (fun S=>(hk S).mp) hz z) h₁ h₂ h₃ h₄

end
end
end Aster71.Plane.QuadTaylor.Rank
end
noncomputable section
namespace Aster71.Plane.Quad
section
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP Φ 2130706433]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h f:Polynomial Φ}{a b w n l k:ℕ}{G:B E}
set_option maxHeartbeats 420000
set_option maxRecDepth 9000
private theorem flow_vertical_v[CharP E 2130706433]{F:Subfield Φ}(hη:Flow φ d₀ δ)
  (hc:∀c,algebraMap E Φ c∈F)
  (hy₀:φ (MvPolynomial.X 0)∈F)(hy₁:φ (MvPolynomial.X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(hf₀:¬ ∀i,IsAlgebraic F (f.coeff i))
  (hH:φ H=0)(hy:degreeOf 3 H=2)(hr₀:RawBounds b 7 7 H)
  (hs₁:coeffDer δ f=0)
  (hx:level (some 2) G=1)(hs:f∣G.map (frontMap φ)):
  Irreducible G→0<degreeOf 1 (headQ G)→degreeOf 1 (headQ G)≤30 →
  ∃m:ℕ,0< m∧m≤30∧mixed223 H=(m:A E)*pderiv 1 ((lastEquiv H).coeff 2)∧mixed223 H≠0∧VerticalSource (headQ G) ((lastEquiv H).coeff 2):=by
 refine vertical_pair hc hy₀ hy₁ hinj hm hf₀ hH hy hr₀ (baseStep d₀)
  (coeffDer δ) ?_ (flow_back_X hη) ?_ hs₁ hx hs
 · intro c
   rw[back_C,coeffDer_C,hη.start,baseStep,Aster71.dr_C,one_mul,back_C]
 · rw[coeffDer_C]
   exact congrArg Polynomial.C (hη.next 2 Dp)

theorem moving_denominator_v[CharP E 2130706433](hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<2130706433)
  (ht:H.totalDegree*a<2130706433)
  (hb:H.totalDegree≤b)(hi:H.weightedTotalDegree Fin.val≤7)
  (hy:H.degreeOf 3=2)
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))
  (hf:f∈parts h)(he:coeffDer δ f=0)
  (hg:¬ ∀i,IsAlgebraic E (f.coeff i))
  (hx:level (some 2) G=1)(hs:f∣G.map (frontMap φ)):
  Irreducible G→0<degreeOf 1 (headQ G)→degreeOf 1 (headQ G)≤30 →
  ∃m:ℕ,0< m∧m≤30∧mixed223 H=(m:A E)*pderiv 1 ((lastEquiv H).coeff 2)∧mixed223 H≠0∧VerticalSource (headQ G) ((lastEquiv H).coeff 2):=by
 obtain⟨η,hη,hδ⟩:=has_flow hd hn
 have hf₀:¬ ∀i,IsAlgebraic (base φ 2).toSubfield (f.coeff i):=by
  intro ha
  apply hg
  intro i
  have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
  exact constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i)
   (copies_pos hf) ht (ha i) hz
 have hr₀:RawBounds b 7 7 H:=
  rawBounds_of_caps hb hi ((Banner.width_bound H).trans hi)
 have ha₀:Function.Injective (frontMap φ):=by
  intro p q hpq
  exact sub_eq_zero.mp (front_linear_independent φ (fun F he=>(hp F).mp he) hy 0 (p-q)
   (by rw[map_zero,zero_mul,zero_add,map_sub,hpq,sub_self])).2
 have hs₁:coeffDer η f=0:=by
  ext i
  rw[coeffDer_coeff,Polynomial.coeff_zero]
  exact hδ _ (by rw[←coeffDer_coeff,he,Polynomial.coeff_zero])
 exact flow_vertical_v (E:=E) (Φ:=Φ) (φ:=φ) (F:=(base φ 2).toSubfield)
  (G:=G) (H:=H) (f:=f) hη (fun x=>(base φ 2).algebraMap_mem x)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩) ha₀
  (good hh hf).2.1 hf₀ ((hp H).mpr dvd_rfl) hy hr₀ hs₁ hx hs

end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP Φ 2130706433]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h f:Polynomial Φ}{a b w n l k₀:ℕ}{G:B E}
variable{k:Type} [Field k][CharP k 2130706433][CharP E 2130706433]
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
open Aster71.Plane.QuadTaylor
set_option maxHeartbeats 420000
set_option maxRecDepth 9000
private theorem moving_pair_core(hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hbase:∀p:Polynomial k,d₀ (ν p)=ν p.derivative)
  (hv:H.totalDegree<2130706433)
  (ht:H.totalDegree*a<2130706433)
  (hw:Banner.width H*n<12*(k₀+1))
  (hy:H.degreeOf 3=2)
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))
  (hf:f∈parts h)(he:coeffDer δ f=0)
  (hg:¬ ∀i,IsAlgebraic E (f.coeff i))
  (hk:k₀<copies h f)(hG:Irreducible G)(hs:f∣G.map (frontMap φ))
  (hV:Vertical G)(he':level (some 2) G=1)
  (hy':level (some 0) G≤85)(hx':level (some 1) G≤30)(ht':G.natDegree≤359)
  (hb:H.totalDegree≤b)(hi:H.weightedTotalDegree Fin.val≤7):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤85∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤359) ∧
   (∀α:k, ¬ (MvPolynomial.X 0-MvPolynomial.C α∣P∧MvPolynomial.X 0-MvPolynomial.C α∣Q)) ∧
   Layered Q∧Compressed P Q ∧
   (0<degreeOf 2 Q→ ∃m:ℕ,0< m∧m≤30 ∧
    mixed223 H=(m:A E)*pderiv 1 ((lastEquiv H).coeff 2)∧mixed223 H≠0∧(b≤18→ExtraVertical Q H))∧ ∀(s:k) (y₀:Polynomial k),
    (G.map (MvPolynomial.eval ![ν y₀,ν y₀.derivative,ν y₀.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s y₀ Q*y₀.derivative.derivative=sample s y₀ P:=by
 obtain⟨η,U,V,hη,hU,hV₀,hDU,hDV,hpencil⟩:=
  moving_pencil hp hφ hn hd hv ht hw hy hh hr hf he hg hk hG hs
 have hder (p:Polynomial k):
   η (((algebraMap E Φ).comp ν) p)=((algebraMap E Φ).comp ν) p.derivative:=by
  rw[RingHom.comp_apply,RingHom.comp_apply,hη.start,hbase]
 have htr:Transcendental (base φ 2) (axis φ 2):=
  axis_trans (independent hp hn) (2:Fin 3)
 have hnV:φ (MvPolynomial.X 2)∉(base φ 2).toSubfield:=by
  intro hx
  exact htr (isAlgebraic_algebraMap (A:=Φ) (⟨_,hx⟩:base φ 2))
 obtain⟨hbound,_⟩:=solve_heads G he' hy' hx' ht'
 have hsrc:=fun hv₁=>moving_denominator_v hp hφ hn hd hv ht hb hi hy hh hr hf he hg he' hs hG
  hv₁ (hbound _ (by simp)).2.1
 have hproof (hpos:0<degreeOf 1 (headQ G)):
   VerticalSource (headQ G) ((lastEquiv H).coeff 2):=by
  obtain⟨_,_,_,_,_,hsource⟩:=hsrc hpos
  exact hsource
 obtain⟨P,Q,hQ,hbox,hpr,hla,hco,hdeg,hsol⟩:=compressed_pair_v (φ:=φ) hU hV₀ hder (fun c=>(base φ 2).algebraMap_mem c)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  (hη.next 0 Dp) (hη.next 1 Dp) hnV G hG hproof he' hy' hx' ht' hDU hDV hpencil

 refine⟨P,Q,hQ,hbox,hpr,hla.layered,hco,fun hpos=> ?_,hsol⟩
 obtain⟨m,hm,hm30,hmE,hB,hE₀⟩:=hsrc (hpos.trans_le hdeg)
 refine⟨m,hm,hm30,hmE,hB,fun hb18=>hla.extra hpos ?_⟩
 have raw:RawBounds b 7 7 H:=rawBounds_of_caps hb hi ((Banner.width_bound H).trans hi)
 have hy₀:=(lifted_coeff_bounds raw 2 hE₀.1).1
 omega






end
end Aster71.Plane.Quad
end
noncomputable section
namespace Aster71.Plane.Quad.Dense
open MvPolynomial Aster71.Plane.QuadTaylor Rank
open scoped Classical
variable{Φ k E:Type} [Field Φ][Field k][Field E][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
  {P Q:Form k}{G:B E}{f:Polynomial Φ}
  {F:Subfield Φ}
local notation "pc" => Polynomial.C
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => RingHom.comp (algebraMap E Φ) ν
local notation "μ" => focus (RingHom.comp κ pc) (κ Polynomial.X) (φ («X» 0)) (φ («X» 1))
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
private theorem restore_front(J:Aux k):
  eval₂Hom κ ![φ («X» 0),φ («X» 1),φ («X» 2)] J=frontMap φ (MvPolynomial.map ν J):=by
 induction J using MvPolynomial.induction_on with
 | C c=>
  rw[eval₂Hom_C,map_C]
  simp[frontMap]
 | add J K hJ hK=>simp only[map_add,hJ,hK]
 | mul_X J i hJ=>
  rw[map_mul,hJ,eval₂Hom_X',map_mul,map_X,map_mul]
  fin_cases i<;>simp[frontMap]

private theorem restore_mk[Fact (Irreducible f)](J:Form k):
  eval₂Hom ((AdjoinRoot.of f).comp κ)
   ![AdjoinRoot.of f (φ («X» 0)),AdjoinRoot.of f (φ («X» 1)),AdjoinRoot.root f] (restore J) =
   AdjoinRoot.mk f (μ J):=by
 induction J using MvPolynomial.induction_on with
 | C c=>simp[restore,focus]
 | add J K hJ hK=>simp only[map_add,hJ,hK]
 | mul_X J i hJ=>
  rw[map_mul,map_mul,hJ,map_mul,map_mul]
  rw[restore,eval₂Hom_X']
  cases i using Fin.cases
  · simp[focus]
  · rw[Fin.cons_succ,eval₂Hom_X']
    rename_i i
    fin_cases i<;>simp[focus]

theorem reach_of_aligned(h:Aster71.Plane.QuadTaylor.Rank.Aligned φ G P Q)
  (hc:∀c:E,algebraMap E Φ c∈F)
  (hy:φ («X» 0)∈F)(hv:φ («X» 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(ht:¬∀i,IsAlgebraic F (f.coeff i))(hi:Irreducible f)
  (hs:f∣G.map (frontMap φ))(hQ:Q≠0):Reach κ P Q:=by
 letI:Fact (Irreducible f):=⟨hi⟩
 refine⟨φ («X» 0),φ («X» 1),φ («X» 2), ?_,AdjoinRoot f,inferInstance,AdjoinRoot.of f,
  AdjoinRoot.root f, ?_⟩
 · intro A B h
   rw[restore_front,restore_front] at h
   exact MvPolynomial.map_injective ν (IsFractionRing.injective ..) (hinj h)
 dsimp only
 rw[restore_mk,restore_mk]
 refine⟨mk_focus_ne hc hy hv hinj hm ht hQ,?_⟩
 have hh:f∣μ Q*pc (φ («X» 2))-μ P:=by
  obtain⟨a,_,he⟩:=h
  rw[baseRow,map_sub,map_mul,orbit_focus,orbit_focus,
   show orbit φ («X» 4:Six k)=pc (φ («X» 2)) from by simp[orbit]] at he
  rw[he]
  exact dvd_mul_of_dvd_right hs _
 have e₀:=AdjoinRoot.mk_eq_zero.mpr hh
 rw[map_sub,map_mul,sub_eq_zero] at e₀
 rw[←e₀,mul_comm]
 rfl

end Aster71.Plane.Quad.Dense
end
noncomputable section
namespace Aster71.Plane.Quad
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP Φ 2130706433]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h f:Polynomial Φ}{a b w n l k₀:ℕ}{G:B E}
variable{k:Type} [Field k][CharP k 2130706433][CharP E 2130706433]
variable[Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
open Aster71.Plane.QuadTaylor
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
private theorem moving_pencil_rank(hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<2130706433)
  (ht:H.totalDegree*a<2130706433)
  (hw:Banner.width H*n<12*(k₀+1))
  (hy:H.degreeOf 3=2)
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))
  (hf:f∈parts h)(he:coeffDer δ f=0)
  (hg:¬ ∀i,IsAlgebraic E (f.coeff i))
  (hk:k₀<copies h f)(hG:Irreducible G)(hs:f∣G.map (frontMap φ)):
  ∃(η:Derivation ℤ Φ Φ) (U V:Polynomial Φ),Flow φ d₀ η ∧
   QuietRow (base φ 2).toSubfield η U∧QuietRow (base φ 2).toSubfield η V ∧
   U.natDegree≤G.natDegree∧V.natDegree≤G.natDegree ∧
   Pencil U V (G.map (frontMap φ))∧coeffDer η f=0 ∧
   (¬∀i,IsAlgebraic (base φ 2).toSubfield (f.coeff i)):=by
 obtain⟨η,hη,hδ⟩:=has_flow hd hn
 have hf₀:¬ ∀i,IsAlgebraic (base φ 2).toSubfield (f.coeff i):=by
  intro ha
  apply hg
  intro i
  have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
  exact constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i)
   (copies_pos hf) ht (ha i) hz
 have ha₀:Function.Injective (frontMap φ):=by
  intro p q hpq
  exact sub_eq_zero.mp (front_linear_independent φ (fun F he=>(hp F).mp he) hy 0 (p-q)
   (by rw[map_zero,zero_mul,zero_add,map_sub,hpq,sub_self])).2
 have hs₁:coeffDer η f=0:=by
  ext i
  rw[coeffDer_coeff,Polynomial.coeff_zero]
  exact hδ _ (by rw[←coeffDer_coeff,he,Polynomial.coeff_zero])

 obtain⟨j,hj⟩:=not_forall.mp hf₀
 have ht':Transcendental (base φ 2) (f.coeff j):=hj
 obtain⟨hz,hf₁⟩:=one_parameter hp hφ hn le_rfl hw hh hr hf hk hy hη hs₁ j ht'
 obtain⟨U,V,hU,hV,hU',hV',hpen⟩:=roof_pencil hp hφ hy hz (good hh hf).1
  (good hh hf).2.1 ⟨j,rfl⟩ hf₁ hG hs
 have hdeg:=(Polynomial.natDegree_le_of_dvd hs
  ((Polynomial.map_ne_zero_iff ha₀).mpr hG.ne_zero)).trans Polynomial.natDegree_map_le
 exact⟨η,U,V,hη,hU,hV,hU'.trans hdeg,hV'.trans hdeg,hpen,hs₁,hf₀⟩

theorem moving_rank{R:MvPolynomial (Fin 4) (Polynomial k)}
  (hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hbase:∀p:Polynomial k,d₀ (ν p)=ν p.derivative)
  (hv:H.totalDegree<2130706433)
  (ht:H.totalDegree*a<2130706433)
  (hw:Banner.width H*n<12*(k₀+1))
  (hy:H.degreeOf 3=2)
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))
  (hf:f∈parts h)(he:coeffDer δ f=0)
  (hg:¬ ∀i,IsAlgebraic E (f.coeff i))
  (hk:k₀<copies h f)(hG:Irreducible G)(hs:f∣G.map (frontMap φ))
  (hV:Vertical G)(he':level (some 2) G=1)
  (hy':level (some 0) G≤85)(hx':level (some 1) G≤30)(ht':G.natDegree≤359)
  (hb:H.totalDegree≤b)(hi:H.weightedTotalDegree Fin.val≤7)(hb18:b≤18)
  (hraw:Prime R)(hpos:0<R.totalDegree)(hwt:weightedTotalDegree Fin.val R≤7)
  (heq:MvPolynomial.map ν R=H):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤85∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤359) ∧
   (∀α:k, ¬ (MvPolynomial.X 0-MvPolynomial.C α∣P∧MvPolynomial.X 0-MvPolynomial.C α∣Q)) ∧
   Layered Q∧Compressed P Q∧(∀[Infinite k] (β:k), ¬ Rank.Regular P Q β) ∧
   (degreeOf 2 Q=0→Ray.Data P Q) ∧
   (0<degreeOf 2 Q→Ray.LayerWitness P Q) ∧
   Dense.Prepared P Q ∧
   (∀R:Form k,0<degreeOf 2 R→R∣Q→ ¬ R∣P)∧StrongRows P Q∧FormalFlow P Q R ∧
   (0<degreeOf 2 Q→ ∃m:ℕ,0< m∧m≤30 ∧
    mixed223 H=(m:A E)*pderiv 1 ((lastEquiv H).coeff 2)∧mixed223 H≠0∧ExtraVertical Q H)∧ ∀(s:k) (y₀:Polynomial k),
    (G.map (MvPolynomial.eval ![ν y₀,ν y₀.derivative,ν y₀.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s y₀ Q*y₀.derivative.derivative=sample s y₀ P:=by
 obtain⟨η,U,V,hη,hU,hV₀,hDU,hDV,hpencil,hd₀,htrans⟩:=
  moving_pencil_rank hp hφ hn hd hv ht hw hy hh hr hf he hg hk hG hs
 have hder (p:Polynomial k):
   η (((algebraMap E Φ).comp ν) p)=((algebraMap E Φ).comp ν) p.derivative:=by
  rw[RingHom.comp_apply,RingHom.comp_apply,hη.start,hbase]
 have htr:Transcendental (base φ 2) (axis φ 2):=
  axis_trans (independent hp hn) (2:Fin 3)
 have hnV:φ (MvPolynomial.X 2)∉(base φ 2).toSubfield:=by
  intro hx
  exact htr (isAlgebraic_algebraMap (A:=Φ) (⟨_,hx⟩:base φ 2))
 obtain⟨hbound,_⟩:=solve_heads G he' hy' hx' ht'
 have hsrc:=fun hv₁=>moving_denominator_v hp hφ hn hd hv ht hb hi hy hh hr hf he hg he' hs hG
  hv₁ (hbound _ (by simp)).2.1
 have hproof (hpos:0<degreeOf 1 (headQ G)):
   VerticalSource (headQ G) ((lastEquiv H).coeff 2):=by
  obtain⟨_,_,_,_,_,hsource⟩:=hsrc hpos
  exact hsource
 obtain⟨P,Q,hQ,hbox,hpr,hla,hco,hdeg,hlink,hmp,hmq,hvpr,hsol⟩:=compressed_pair_rank (φ:=φ) hU hV₀ hder (fun c=>(base φ 2).algebraMap_mem c)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  (hη.next 0 Dp) (hη.next 1 Dp) hnV G hG hproof he' hy' hx' ht' hDU hDV hpencil


 have hR:degreeOf 3 R=2:=by
  have hR':degreeOf 3 R=degreeOf 3 (MvPolynomial.map ν R):=by
   rw[degreeOf_eq_sup,degreeOf_eq_sup,support_map_of_injective R (IsFractionRing.injective ..)]
  rw[hR',heq,hy]
 have hker:∀S,φ (MvPolynomial.map ν S)=0↔R∣S:=by
  intro S
  rw[hp, ←heq]
  exact Raw.local_dvd (E:=E) hraw hpos
 have hX:coeffDer η Polynomial.X=0:=by
  ext i
  simp only[coeffDer_coeff,Polynomial.coeff_X,Polynomial.coeff_zero]
  split<;>simp
 have ha₀:Function.Injective (frontMap φ):=by
  intro p q hpq
  exact sub_eq_zero.mp (front_linear_independent φ (fun F he=>(hp F).mp he) hy 0 (p-q)
   (by rw[map_zero,zero_mul,zero_add,map_sub,hpq,sub_self])).2
 have hStrong:=strong_of_marked hU hV₀ (fun x=>(base φ 2).algebraMap_mem x)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  hnV (coeffDer_C η) hX (coeffDer_coeff η) hder
  (hη.next 0 Dp) (hη.next 1 Dp) hmp hmq
  ha₀ (good hh hf).2.1 htrans (hDU.trans ht') (hDV.trans ht')

 have hRanked:=ranked_of_marked hU hV₀ (fun x=>(base φ 2).algebraMap_mem x)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  hnV (coeffDer_C η) hX (coeffDer_coeff η) hder
  (hη.next 0 Dp) (hη.next 1 Dp) hmp hmq
 have hRooted (hD:degreeOf 2 Q=0):=rooted_of_aligned hlink
  (fun x=>(base φ 2).algebraMap_mem x)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  ha₀ (good hh hf).2.1 htrans (good hh hf).1 hs hd₀
  (coeffDer_C η) hX hder (hη.next 0 Dp) (hη.next 1 Dp)
  (hη.next 2 Dp) hQ hD

 have hData:degreeOf 2 Q=0→Ray.Data P Q:=by
  intro hdegree
  have hξ:∀z:base φ 2,RayField.ratio φ (z:Φ):=by
   refine RayField.extend (s:=axis φ '' outside 2) ?_
   rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
   have hsmall:i.val<3:=by omega
   let j:Fin 3:=⟨i.val,hsmall⟩
   have hji:j.castSucc=i:=Fin.ext rfl
   rw[←hji]
   exact RayField.from_axis j
  exact RayField.collect ν (base φ 2) (IsFractionRing.injective ..)
   (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
   (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
   hξ htr (fun F h=>(hp F).mp h) hy hwt hR hker ha₀ hRanked (hRooted hdegree)


 have hRankedFull:=ranked_full_of_marked hU hV₀ (fun x=>(base φ 2).algebraMap_mem x)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  hnV (coeffDer_C η) hX (coeffDer_coeff η) hder
  (hη.next 0 Dp) (hη.next 1 Dp) hmp hmq
 have hRootedFull:=rooted_full_of_aligned hlink
  (fun x=>(base φ 2).algebraMap_mem x)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  ha₀ (good hh hf).2.1 htrans (good hh hf).1 hs hd₀
  (coeffDer_C η) hX hder (hη.next 0 Dp) (hη.next 1 Dp)
  (hη.next 2 Dp) hQ

 have hLayerData:0<degreeOf 2 Q→Ray.LayerWitness P Q:=by
  intro hpos
  obtain⟨n,hn,hn',hnE,hB,hE₀⟩:=hsrc (hpos.trans_le hdeg)
  have raw:RawBounds b 7 7 H:=rawBounds_of_caps hb hi ((Banner.width_bound H).trans hi)
  have hy₀:=(lifted_coeff_bounds raw 2 hE₀.1).1
  obtain⟨F,T,j,hj,hFT,hT,_,hF,hF₀,hdiv⟩:=hla.extra hpos (by omega)
  have hF':0<degreeOf 2 F:=by
   by_contra! h
   rw[hFT] at hpos
   have h₀:degreeOf 2 (F^j)≤0:=(degreeOf_pow_le ..).trans (by simp[Nat.eq_zero_of_le_zero h])
   exact hpos.not_ge ((degreeOf_mul_le ..).trans (by omega))
  refine⟨F,T,j,n,hn,hn',hj,hFT,hT,hF,hF₀,?_⟩
  have hξ:∀z:base φ 2,RayField.ratio φ (z:Φ):=by
   refine RayField.extend (s:=axis φ '' outside 2) ?_
   rintro _ ⟨i,⟨hi,hj⟩,rfl⟩
   have hsmall:i.val<3:=by omega
   let j:Fin 3:=⟨i.val,hsmall⟩
   have hji:j.castSucc=i:=Fin.ext rfl
   rw[←hji]
   exact RayField.from_axis j
  exact RayField.collect_layer (base φ 2) ν (IsFractionRing.injective ..)
   (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
   (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
   hξ htr (fun F h=>(hp F).mp h) hy ha₀ hRankedFull hRootedFull raw
   ((hp H).mpr dvd_rfl) hnE hF₀ hF' hdiv


 have hReach:=Dense.reach_of_aligned hlink
  (fun x=>(base φ 2).algebraMap_mem x)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  ha₀ (good hh hf).2.1 htrans (good hh hf).1 hs hQ
 have hPrepared:Dense.Prepared P Q:=
  Dense.prepare (φ:=φ) hU hV₀ hder
   (fun x=>(base φ 2).algebraMap_mem x)
   (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
   (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
   (hη.next 0 Dp) (by change η (axis φ 1)∉(base φ 2).toSubfield;rw[hη.next 1 Dp];exact hnV)
   hbox hmp hmq hReach (hDU.trans ht') (hDV.trans ht')
 have hFormal:=formal_of_rooted (P:=P) (Q:=Q) ν (base φ 2) (IsFractionRing.injective ..)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩)
  htr hker ha₀ hRootedFull
 have hRank:∀[Infinite k] (β:k), ¬ Rank.Regular P Q β:=by
  intro hinf
  exact hlink.no_regular hU hV₀ hpencil hs (good hh hf).2.1 htrans hd₀
   (coeffDer_coeff η) (coeffDer_C η) hX hder (hη.next 0 Dp)
   (hη.next 1 Dp) (hη.next 2 Dp) R hraw hpos hwt hR hker
 refine⟨P,Q,hQ,hbox,hpr,hla.layered,hco,hRank,hData,hLayerData,hPrepared,hvpr,hStrong,hFormal,fun hpos=> ?_,hsol⟩
 obtain⟨m,hm,hm30,hmE,hB,hE₀⟩:=hsrc (hpos.trans_le hdeg)
 refine⟨m,hm,hm30,hmE,hB,hla.extra hpos ?_⟩
 have raw:RawBounds b 7 7 H:=rawBounds_of_caps hb hi ((Banner.width_bound H).trans hi)
 have hy₀:=(lifted_coeff_bounds raw 2 hE₀.1).1
 omega

end Aster71.Plane.Quad
end
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
open Bevel.Tilt Bevel.Tilt.Four
open Deck
open Plane.Quad Gauge Pool
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
private theorem cap_numbers{u b a w n c l t y r:ℕ}
  (hc:6≤u)(hb:b≤18)(hw:u*n<12*(c+1))
  (hl:l/180≤c)(ha:a≤38*(l/180+1))(h18:b=18→a≤37*(l/180+1))(hm:w≤15*(l/180+1))
  (ht:(c+1)*t≤2*l)
  (hp:(c+1)*y+2*(n/3)≤2*a+b*(n/3))
  (hq:(c+1)*r+6*(n/3)≤2*w+7*(n/3)):
  t≤359∧y≤85∧r≤30:=by
 have h₁:=Nat.mul_le_mul_right n hc
 have h₂:=Nat.mul_le_mul_right (n/3) hb
 refine⟨?_,?_,?_⟩
 · by_contra! hh
   have:=Nat.mul_le_mul_left (c+1) hh
   omega
 · by_contra! hh
   have h86:=Nat.mul_le_mul_left (c+1) hh
   by_cases he:b=18
   · have:=h18 he
     omega
   · have:=Nat.mul_le_mul_right (n/3) (show b≤17 by omega)
     omega
 · by_contra! hh
   have:=Nat.mul_le_mul_left (c+1) hh
   omega

private theorem low_eval{G:Plane.Quad.B E}{v:Scale Φ}{u:Coord→E}
  {s:E}{μ:ℚ}{f:Polynomial Φ}
  (hv:Local v φ.toRingHom u)
  (hμ:0<μ)(hf:f∣G.map (frontMap φ))
  (hpos:0<lift v μ (algebraMap E Φ s) f):
  (G.map (MvPolynomial.eval (u ∘ Fin.castSucc))).eval s=0:=by
 let j:=(MvPolynomial.rename (R:=E) (Fin.castSucc:Fin 3→Fin 4)).toRingHom
 have hf₀:f∣(G.map j).map φ.toRingHom:=by
  rw[Polynomial.map_map]
  exact hf
 have hz:=hv.eval_zero_of_gain hμ hf₀ hpos
 have hmap:(MvPolynomial.eval u).comp j=MvPolynomial.eval (u ∘ Fin.castSucc):=by
  apply RingHom.ext
  intro P
  exact MvPolynomial.eval_rename _ _ _
 rw[Polynomial.map_map,hmap] at hz
 exact hz

def VerticalWitness(Q:Plane.QuadTaylor.Form k)(J:MvPolynomial (Fin 4) E):Prop:=
 ∃ℓ:ℕ,0<ℓ∧ℓ≤30 ∧
  Plane.Quad.mixed223 J=(ℓ:Plane.Quad.A E)*pderiv 1 ((lastEquiv J).coeff 2) ∧
  Plane.Quad.mixed223 J≠0∧Plane.Quad.ExtraVertical Q J

def SecondEquation(ρ:K →+* k)(fam:Family)(E:Type)[Field E]
  [Algebra (Polynomial k) E](H:Form k):Prop:=
 ∃(G:Plane.Quad.B E) (labels₀:Finset K),
  (∃P Q:Plane.QuadTaylor.Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Plane.QuadTaylor.Form k)),degreeOf 1 R≤85∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤359) ∧
   (∀α:k, ¬ (MvPolynomial.X 0-MvPolynomial.C α∣P∧MvPolynomial.X 0-MvPolynomial.C α∣Q)) ∧
   Plane.Quad.Layered Q∧Plane.Quad.Compressed P Q ∧
   (∀[Infinite k](β:k), ¬ Plane.QuadTaylor.Rank.Regular P Q β) ∧
   (degreeOf 2 Q=0→ Plane.QuadTaylor.Ray.Data P Q) ∧
   (0<degreeOf 2 Q→ Plane.QuadTaylor.Ray.LayerWitness P Q) ∧
   Plane.Quad.Dense.Prepared P Q ∧
   (∀R:Plane.QuadTaylor.Form k,0<degreeOf 2 R→R∣Q→ ¬ R∣P)∧Plane.Quad.StrongRows P Q∧Plane.QuadTaylor.FormalFlow P Q H∧(0<degreeOf 2 Q→VerticalWitness Q (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H))∧ ∀(s:k)(y₀:Polynomial k),
    let ν:=algebraMap (Polynomial k) E
    (G.map (MvPolynomial.eval ![ν y₀,ν y₀.derivative,ν y₀.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    Plane.QuadTaylor.sample s y₀ Q*y₀.derivative.derivative=Plane.QuadTaylor.sample s y₀ P) ∧
  Irreducible G∧Vertical G∧level (some 2) G=1∧G.natDegree≤359 ∧
  level (some 0) G≤85∧level (some 1) G≤30 ∧
  47000000000000000<labels₀.card∧labels₀⊆Raw.hits fam (fieldJet E ρ fam) H ∧
   (∀z∈labels₀,MvPolynomial.eval (fieldJet E ρ fam z) (pderiv 3 (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H))≠0) ∧
  ∀z∈labels₀,(G.map (MvPolynomial.eval ((fieldJet E ρ fam z) ∘ Fin.castSucc))).eval (lifted E (ρ z))=0

theorem Widespread.equation(hwide:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H)
  (hb:H.totalDegree≤18)(hu:Raw.index H≤7)(ht:Clipped.endWeight H=2):
  SecondEquation ρ fam E H:=by
 obtain⟨L,hL,hAL,φ,hφ,hff⟩:=field hh.full.prime
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 obtain⟨table,h,a,w,l,n,c,h₀,hr,_,_,hl,ha,_,hw,hc,ha₀,h18,hw₀,hledger⟩:=hwide L φ hφ hff
 obtain⟨η,μ,v,labels₀,hη,hμ,hm,hsub,hbad⟩:=hledger
 have hfail:¬ Guarded E η h c:=by
  obtain⟨z,hz⟩:=Finset.card_pos.mp (Nat.lt_trans Dp hm)
  obtain⟨f,hf,h₁,h₂,h₃,_⟩:=(hbad z hz).2
  exact fun hg=>h₃ (hg f hf h₁ h₂)
 have hsep:φ (pderiv 3 (toE H))≠0:=fun he=>
  partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hsmall:(toE H).totalDegree<2130706433:=
  hh.full.degree.le.trans_lt (hh.full.small.trans_lt Dp)
 have hi:(toE H).weightedTotalDegree Fin.val≤7:=(base_index H).le.trans hu
 have hy:degreeOf 3 (toE H)=2:=by
  rw[←Clipped.endWeight_eq,Clipped.base_top,ht]
 have hq:6≤Banner.width (toE H):=by
  have hs:=quadWidth14 (E:=E) ht hu (pairHigh14 hu)
  rcases hs with hs|⟨hs,_,_⟩<;>rw[hs]<;>decide
 have hl':2*l<2130706433:=by clear * - hl;omega
 have hb':(toE H).totalDegree*a<2130706433:=by
  rw[hh.full.degree]
  exact ha
 obtain⟨G,hG,he,hcap,hforall⟩:=shared_equation hφ hff hsep hη hsmall hb'
  hh.full.degree.le hi le_rfl hq hy hw hl' h₀ hr hfail
 obtain⟨ht',hy',hx'⟩:=cap_numbers hq hb hw hc ha₀ h18 hw₀ hcap.label hcap.d0 hcap.d1
 obtain⟨z₀,hz₀⟩:=Finset.card_pos.mp (Nat.lt_trans Dp hm)
 obtain⟨f₀,hf₀,h₁,h₂,h₃,_⟩:=(hbad z₀ hz₀).2
 have hV:Plane.Quad.Vertical G:=moving_denominator hφ hff hsep hη hsmall hb'
  hh.full.degree.le hi hy h₀ hr hf₀ h₁ h₃ he (hforall f₀ hf₀ h₁ h₂ h₃)
 have hsolve:=moving_rank (k:=k) hφ hff hsep hη table.properties.deriv hsmall hb'
  hw hy h₀ hr hf₀ h₁ h₃ h₂ hG (hforall f₀ hf₀ h₁ h₂ h₃) hV he hy' hx' ht' hh.full.degree.le hi hb
  hh.prime hh.degree_pos hu rfl
 refine⟨G,labels₀,hsolve,hG,hV,he,ht',hy',hx',hm,?_,?_,?_⟩
 · exact hsub.trans (Finset.filter_subset ..)
 · exact fun _ hz=>(Finset.mem_filter.mp (hsub hz)).2
 · intro z hz
   obtain⟨hv,f,hf,hd,hcopies,htr,hw⟩:=hbad z hz
   exact low_eval hv hμ (hforall f hf hd hcopies htr) hw

theorem Widespread.stable(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H)
  (hb:H.totalDegree≤18)(hu:Raw.index H≤7)
  (σ:k →+* k)(hσ:∀z:k,σ z^2130706433=z)
  (hfix:∀z∈fam.labels,((fam.g z).map ρ).map σ=(fam.g z).map ρ):
  Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H):=by
 obtain⟨L,hL,hAL,φ,hφ,hff⟩:=field hh.full.prime
 obtain⟨table,_⟩:=hw L φ hφ hff
 let σ₀:=RingEquiv.ofBijective σ
  (show Function.Bijective σ from ⟨σ.injective,fun x=>⟨x^2130706433,by rw[map_pow,hσ]⟩⟩)
 let m:=Polynomial.mapRingHom σ
 let ν₀:=MvPolynomial.mapEquiv (Fin 4) (Polynomial.mapEquiv σ₀)
 have he:Prime (MvPolynomial.map m H):=(MulEquiv.prime_iff ν₀).mpr hh.prime
 apply hh.prime.irreducible.associated_of_dvd he.irreducible
 by_contra hn
 have hc:(MvPolynomial.map m H).totalDegree≤251:=by
  have h:(MvPolynomial.map m H).totalDegree≤H.totalDegree:=
   Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  exact h.trans (hb.trans Dp)
 have hd:Raw.index (MvPolynomial.map m H)≤109:=by
  have h:Raw.index (MvPolynomial.map m H)≤Raw.index H:=
   Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  exact h.trans (hu.trans Dp)
 refine hh.mid_high.not_ge (mid_regular_section hh table.toMidSetup
  (full_box.mpr ⟨hc,hd⟩) hn ?_)
 intro z hz ht _
 let u:=state ((fam.g z).map ρ)
 have hu₀:m ∘ u=u:=by
  funext i
  fin_cases i<;>simp[m,u,state,←Polynomial.derivative_map,hfix z hz]
 have hm:=congrArg m ht
 change m (MvPolynomial.eval u H)=m 0 at hm
 rw[MvPolynomial.eval₂_comp,hu₀,map_zero] at hm
 rw[MvPolynomial.eval_map]
 exact hm

end Aster71.Swell
end
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
open Bevel.Tilt Bevel.Tilt.Four
open Deck
open Plane.Quad
local notation "ν" => algebraMap (Polynomial k) E
private theorem projected_jet(z:K):
  ((fieldJet E ρ fam z) ∘ (Fin.castSucc:Fin 3→Fin 4)) =
   ![ν ((fam.g z).map ρ),ν ((fam.g z).map ρ).derivative,
    ν ((fam.g z).map ρ).derivative.derivative]:=by
 funext i
 fin_cases i<;>rfl

def primitivePair(P Q:Plane.QuadTaylor.Form k):Prop:=
 Q≠0∧(∀U∈({P,Q}:Set (Plane.QuadTaylor.Form k)),
  degreeOf 1 U≤85∧degreeOf 2 U≤30∧degreeOf 3 U≤359) ∧
  ∀α:k, ¬ (MvPolynomial.X 0-MvPolynomial.C α∣P∧MvPolynomial.X 0-MvPolynomial.C α∣Q)

theorem SecondEquation.flow(he:SecondEquation ρ fam E H):
  ∃(P Q:Plane.QuadTaylor.Form k) (labels₀:Finset K),
   primitivePair P Q∧Plane.Quad.Layered Q∧Plane.Quad.Compressed P Q ∧
   (∀[Infinite k](β:k), ¬ Plane.QuadTaylor.Rank.Regular P Q β) ∧
   (degreeOf 2 Q=0→ Plane.QuadTaylor.Ray.Data P Q) ∧
   (0<degreeOf 2 Q→ Plane.QuadTaylor.Ray.LayerWitness P Q) ∧
   Plane.Quad.Dense.Prepared P Q ∧
   (∀R:Plane.QuadTaylor.Form k,0<degreeOf 2 R→R∣Q→ ¬ R∣P)∧Plane.Quad.StrongRows P Q∧Plane.QuadTaylor.FormalFlow P Q H∧(0<degreeOf 2 Q→VerticalWitness Q (toE H))∧47000000000000000<labels₀.card∧labels₀⊆Raw.hits fam (fieldJet E ρ fam) H ∧
   (∀z∈labels₀,MvPolynomial.eval (fieldJet E ρ fam z) (pderiv 3 (toE H))≠0) ∧
   ∀z∈labels₀,let y₀:=(fam.g z).map ρ;
          Plane.QuadTaylor.sample (ρ z) y₀ Q*y₀.derivative.derivative =
           Plane.QuadTaylor.sample (ρ z) y₀ P:=by
 obtain⟨G,labels₀,hsol,hG,hV,hh,ht,hy,hv,hm,hs,hgood,hg⟩:=he
 obtain⟨P,Q,hQ,hc,hp,hLayer,hcompressed,hnoreg,hdata,hdata₂,hPrepared,hvpr,hStrong,hformal,hvert,hsolve⟩:=hsol
 refine⟨P,Q,labels₀,⟨hQ,hc,hp⟩,hLayer,hcompressed,hnoreg,hdata,hdata₂,hPrepared,hvpr,hStrong,hformal,hvert,hm,hs,hgood,?_⟩
 intro z hz
 apply hsolve
 have hpoint:=hg z hz
 rw[projected_jet] at hpoint
 exact hpoint

structure FamilyFlow(ρ:K →+* k) (fam:Family) (D:Polynomial k) (S:Axis k)
  (Λ:Finset k)(g:k→ Polynomial k)(P Q:Plane.QuadTaylor.Form k):Prop where
 pair:primitivePair P Q
 layered:Plane.Quad.Layered Q
 compressed:Plane.Quad.Compressed P Q
 noRegular:∀[Infinite k] (β:k), ¬ Plane.QuadTaylor.Rank.Regular P Q β
 rayData:degreeOf 2 Q=0→ Plane.QuadTaylor.Ray.Data P Q
 layerData:0<degreeOf 2 Q→ Plane.QuadTaylor.Ray.LayerWitness P Q
 prepared:Plane.Quad.Dense.Prepared P Q
 vprim:∀R:Plane.QuadTaylor.Form k,0<degreeOf 2 R→R∣Q→ ¬ R∣P
 strong:Plane.Quad.StrongRows P Q
 many:47000000000000000<Λ.card
 injective:Set.InjOn g (Λ:Set k)
 degree:∀z∈Λ,(g z).natDegree≤132162
 marks:∀z∈Λ,178305≤(Finset.univ.filter fun i=>(g z).eval (grid ρ i)=word ρ fam i).card
 eq:∀z∈Λ,Plane.QuadTaylor.sample z (g z) Q*(g z).derivative.derivative =
  Plane.QuadTaylor.sample z (g z) P
 residue:∀z∈Λ,S.residue D z (g z)
 source:∀z∈Λ, ∃a∈fam.labels,ρ a=z∧(fam.g a).map ρ=g z

theorem SecondEquation.family_clear(he:SecondEquation ρ fam E H)(τ:JetTrace ρ fam D S):
  ∃(Λ:Finset k) (g:k→ Polynomial k) (P Q:Plane.QuadTaylor.Form k),
   FamilyFlow ρ fam D S Λ g P Q∧Plane.QuadTaylor.FormalFlow P Q H∧(0<degreeOf 2 Q→VerticalWitness Q (toE H)) ∧
   (∀z∈Λ,MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,(g z).derivative.derivative.derivative] H=0) ∧
   (∀z∈Λ,MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,(g z).derivative.derivative.derivative] (pderiv 3 H)≠0):=by
 obtain⟨P,Q,labels₀,hpq,hLayer,hcompressed,hnoreg,hdata,hdata₂,hPrepared,hvpr,hStrong,hformal,hvert,hm,hs,hgood,heq⟩:=he.flow
 let g:=Function.extend ρ (fun z=>(fam.g z).map ρ) (fun _=>0)
 have hg:∀z,g (ρ z)=(fam.g z).map ρ:=ρ.injective.extend_apply _ _
 let Λ:=labels₀.image ρ
 have src:∀z∈Λ, ∃a∈fam.labels,ρ a=z∧(fam.g a).map ρ=g z:=by
  intro z hz
  obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
  exact⟨a,(Finset.mem_filter.mp (hs ha)).1,rfl,(hg a).symm⟩
 refine⟨Λ,g,P,Q,⟨hpq,hLayer,hcompressed,hnoreg,hdata,hdata₂,hPrepared,hvpr,hStrong,?_,?_,?_,?_,?_,?_,src⟩,hformal,hvert,?_,?_⟩
 · dsimp only[Λ]
   rw[Finset.card_image_of_injective _ ρ.injective]
   exact hm
 · intro z hz z' hz' h
   obtain⟨a,ha,rfl,ha'⟩:=src z hz
   obtain⟨b,hb,rfl,hb'⟩:=src z' hz'
   exact congrArg ρ (fam.inj ha hb
    (Polynomial.map_injective ρ ρ.injective (ha'.trans (h.trans hb'.symm))))
 · intro z hz
   obtain⟨a,ha,rfl,ha'⟩:=src z hz
   rw[←ha']
   exact(Polynomial.natDegree_map_le ..).trans
    ((τ.fits a ha).trans (Nat.add_le_add_left τ.tight 131071))
 · intro z hz
   obtain⟨a,ha,rfl,ha'⟩:=src z hz
   obtain⟨s,hcard,hval⟩:=Contact.chosen ρ fam ha
   rw[←ha',←hcard]
   exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,hval i hi⟩)
 · intro z hz
   obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
   rw[hg a]
   exact heq a ha
 · intro z hz
   obtain⟨a,ha,rfl,ha'⟩:=src z hz
   rw[←ha']
   exact τ.residue a ha
 · intro z hz
   obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
   rw[hg]
   have hH:MvPolynomial.eval (fieldJet E ρ fam a) (toE H)=0:=
    (Finset.mem_filter.mp (hs ha)).2
   have hv:ν ∘ (![(fam.g a).map ρ,((fam.g a).map ρ).derivative,
     ((fam.g a).map ρ).derivative.derivative,
     ((fam.g a).map ρ).derivative.derivative.derivative]:Coord→ Polynomial k) =
     fieldJet E ρ fam a:=by
    funext i
    fin_cases i<;>rfl
   apply IsFractionRing.injective (Polynomial k) E
   rw[MvPolynomial.eval₂_comp,hv,map_zero,←MvPolynomial.eval_map]
   exact hH
 · intro z hz
   obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
   rw[hg]
   have hv:ν ∘ (![(fam.g a).map ρ,((fam.g a).map ρ).derivative,
     ((fam.g a).map ρ).derivative.derivative,
     ((fam.g a).map ρ).derivative.derivative.derivative]:Coord→ Polynomial k) =
     fieldJet E ρ fam a:=by
    funext i
    fin_cases i<;>rfl
   intro he
   have h:=congrArg ν he
   rw[MvPolynomial.eval₂_comp,hv,map_zero,←MvPolynomial.eval_map,←MvPolynomial.pderiv_map] at h
   exact hgood a ha h

theorem SecondEquation.family(he:SecondEquation ρ fam E H)(τ:JetTrace ρ fam D S):
  ∃(Λ:Finset k) (g:k→ Polynomial k) (P Q:Plane.QuadTaylor.Form k),
   FamilyFlow ρ fam D S Λ g P Q∧Plane.QuadTaylor.FormalFlow P Q H∧(0<degreeOf 2 Q→VerticalWitness Q (toE H)) ∧
   (∀z∈Λ,MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,(g z).derivative.derivative.derivative] H=0):=by
 obtain⟨Λ,g,P,Q,hf,hformal,hvert,hH,_⟩:=he.family_clear τ
 exact⟨Λ,g,P,Q,hf,hformal,hvert,hH⟩

variable{Λ:Finset k}{g:k→ Polynomial k}{P₀ Q₀:Plane.QuadTaylor.Form k}

private theorem coprime_root{V:Polynomial k}{β:k}
  (hc:IsCoprime D V)(hb:D.eval β=0):V.eval β≠0:=by
 intro hv
 obtain⟨a,b,h⟩:=hc
 have hs:=congrArg (Polynomial.eval β) h
 simp[Polynomial.eval_add,Polynomial.eval_mul,hb,hv] at hs

theorem FamilyFlow.pole(hf:FamilyFlow ρ fam D S Λ g P₀ Q₀)(τ:JetTrace ρ fam D S)
  {β:k}(hb:D.eval β=0):
  (∀i,grid ρ i≠β) ∧
  ∃a b c d:k,a*d-b*c≠0 ∧
   (∀z∈Λ,(c+d*z)*(g z).eval β=a+b*z) ∧
   (∀z∈Λ,c+d*z≠0):=by
 refine⟨?_,S.anchor*S.unit.eval β, -S.unit.eval β,S.base.eval β,S.grad.eval β, ?_, ?_, ?_⟩
 · intro i hi
   have hs:=coprime_root (τ.sites i) hb
   apply hs
   simp[localX,hi]
 · have hs:=coprime_root τ.clean hb
   rw[Axis.determinant,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C] at hs
   convert hs using 2
   ring
 · intro z hz
   obtain⟨A,hA⟩:=hf.residue z hz
   have hu:=congrArg (Polynomial.eval β) hA
   simp only[Axis.factorAt,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_C,hb,zero_mul] at hu
   linear_combination -hu
 · intro z hz
   have hs:=coprime_root (Jet.residue_coprime τ.clean (hf.residue z hz)) hb
   rw[Axis.factorAt,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hs
   rw[add_comm]
   exact hs

theorem Widespread.flow_clear(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H)
  (hb:H.totalDegree≤18)(hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (τ:JetTrace ρ fam D S):
  ∃(Λ:Finset k) (g:k→ Polynomial k) (P Q:Plane.QuadTaylor.Form k),
   FamilyFlow ρ fam D S Λ g P Q∧Plane.QuadTaylor.FormalFlow P Q H∧(0<degreeOf 2 Q→VerticalWitness Q (toE H)) ∧
   (∀z∈Λ,MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,(g z).derivative.derivative.derivative] H=0) ∧
   (∀z∈Λ,MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,(g z).derivative.derivative.derivative] (pderiv 3 H)≠0):=
 (hw.equation hh hb hu ht).family_clear τ

theorem Widespread.flow_vertical(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H)
  (hb:H.totalDegree≤18)(hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (τ:JetTrace ρ fam D S):
  ∃(Λ:Finset k) (g:k→ Polynomial k) (P Q:Plane.QuadTaylor.Form k),
   FamilyFlow ρ fam D S Λ g P Q∧Plane.QuadTaylor.FormalFlow P Q H∧(0<degreeOf 2 Q→VerticalWitness Q (toE H)) ∧
   (∀z∈Λ,MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,(g z).derivative.derivative.derivative] H=0):=
 (hw.equation hh hb hu ht).family τ

theorem Widespread.flow(hw:Widespread ρ fam E H)(hh:MidPrimeCase fam jets R H)
  (hb:H.totalDegree≤18)(hu:Raw.index H≤7)(ht:Clipped.endWeight H=2)
  (τ:JetTrace ρ fam D S):
  ∃(Λ:Finset k) (g:k→ Polynomial k) (P Q:Plane.QuadTaylor.Form k),
   FamilyFlow ρ fam D S Λ g P Q:=by
 obtain⟨Λ,g,P,Q,hf,_⟩:=hw.flow_vertical hh hb hu ht τ
 exact⟨Λ,g,P,Q,hf⟩

end Aster71.Swell
end
