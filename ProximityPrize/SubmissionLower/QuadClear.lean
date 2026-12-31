import ProximityPrize.SubmissionLower.QuadSplit
import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.FractionRing
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad

open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors

variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]

local notation "ν" => algebraMap (Polynomial k) E
abbrev Aux(k:Type) [Field k]:=MvPolynomial (Fin 3) (Polynomial k)

def insertTime:Polynomial k →+* Form k:=
 Polynomial.eval₂RingHom MvPolynomial.C (X 0)

def lower:Aux k →+* Form k:=
 MvPolynomial.eval₂Hom insertTime (fun i=>X i.succ)

def restore:Form k →+* Aux k:=
 MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
  (Fin.cons (MvPolynomial.C Polynomial.X) MvPolynomial.X)

theorem lower_C(t:Polynomial k):lower (C t)=insertTime t:=by
 rw[lower,eval₂Hom_C]

theorem lower_X(j:Fin 3):lower (X j:Aux k)=X j.succ:=by
 rw[lower,eval₂Hom_X']

theorem insert_C(t:k):insertTime (Polynomial.C t)=C t:=by
 simp[insertTime]

theorem insert_X:insertTime (Polynomial.X:Polynomial k)=X 0:=by
 simp[insertTime]

theorem restore_time(t:Polynomial k):restore (insertTime t)=C t:=by
 induction t using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
 | monomial n t=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,insert_C,insert_X,
   map_mul,map_pow,restore,eval₂Hom_C,eval₂Hom_X']
  simp

theorem restore_lower(p:Aux k):restore (lower p)=p:=by
 induction p using MvPolynomial.induction_on with
 | C t=>rw[lower_C,restore_time]
 | add p q hp hq=>rw[map_add,map_add,hp,hq]
 | mul_X p j h=>
  rw[map_mul,map_mul,h,lower_X,restore,eval₂Hom_X',Fin.cons_succ]

theorem sample_time(s:k)(Y t:Polynomial k):sample s Y (insertTime t)=t:=by
 induction t using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,map_add,hp,hq]
 | monomial n t=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,insert_C,insert_X,
   map_mul,map_pow,sample_C,sample_X]
  rfl

theorem lower_sample(s:k)(Y:Polynomial k)(p:Aux k):
  sample s Y (lower p)=eval ![Y,Y.derivative,Polynomial.C s] p:=by
 induction p using MvPolynomial.induction_on with
 | C t=>rw[lower_C,sample_time,eval_C]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
 | mul_X p j h=>
  rw[map_mul,map_mul,h,lower_X,sample_X,map_mul,eval_X]
  fin_cases j<;>rfl

theorem deg_time(i:Fin 3)(t:Polynomial k):
  degreeOf i.succ (insertTime t)≤0:=by
 induction t using Polynomial.induction_on' with
 | add p q hp hq=>
  rw[map_add]
  exact(degreeOf_add_le ..).trans (max_le hp hq)
 | monomial n t=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,insert_C,insert_X]
  exact(degreeOf_C_mul_le ..).trans
   (degreeOf_X_pow_of_ne n (Fin.succ_ne_zero _)).le


theorem degree_lower(q:Aux k)(j:Fin 3):
  degreeOf j.succ (lower q)≤degreeOf j q:=by
 conv_lhs=>rw[q.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun m hm=> ?_)
 rw[monomial_eq,Finsupp.prod,map_mul,lower_C,map_prod]
 refine(degreeOf_mul_le ..).trans ?_
 rw[Nat.eq_zero_of_le_zero (deg_time ..),zero_add]
 refine(degreeOf_prod_le ..).trans ?_
 simp only[map_pow,lower_X]
 by_cases hj:j∈m.support
 · rw[Finset.sum_eq_single_of_mem j hj]
   · rw[degreeOf_X_self_pow]
     exact le_degreeOf_of_mem_support _ hm
   · intro i _ hi
     exact degreeOf_X_pow_of_ne _ (by simpa using Ne.symm hi)
 · rw[Finset.sum_eq_zero]
   · exact Nat.zero_le _
   · intro i hi
     exact degreeOf_X_pow_of_ne _ (by simpa using (show j≠i from fun h=>hj (h ▸ hi)))

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem clear_pair(P Q:A E):
  ∃S T:Aux k, ∃r:Polynomial k,r≠0 ∧
   P*C (ν r)=map ν S∧Q*C (ν r)=map ν T:=by
 let J:Submonoid (Aux k):=(Polynomial k)⁰.map MvPolynomial.C
 obtain⟨S,T,⟨d,hd⟩,hs,ht⟩:=IsLocalization.surj₂ J (A E) P Q
 obtain⟨r,hr,rfl⟩:=hd
 refine⟨S,T,r,mem_nonZeroDivisors_iff_ne_zero.mp hr,?_,?_⟩
 · simpa only[MvPolynomial.algebraMap_def,MvPolynomial.map_C] using hs
 · simpa only[MvPolynomial.algebraMap_def,MvPolynomial.map_C] using ht


theorem degree_clear{p:A E}{q:Aux k}{r:Polynomial k}
  (he:p*C (ν r)=map ν q)(i:Fin 3):
  degreeOf i.succ (lower q)≤degreeOf i p:=by
 have hi:Function.Injective ν:=IsFractionRing.injective ..
 have hh:degreeOf i q=degreeOf i (map ν q):=by
  rw[degreeOf_eq_sup,degreeOf_eq_sup,support_map_of_injective q hi]
 exact(degree_lower ..).trans (hh.trans_le (by rw[←he];exact degreeOf_mul_C_le ..))

theorem sample_clear{p:A E}{q:Aux k}{r:Polynomial k}
  (he:p*C (ν r)=map ν q)(Y:Polynomial k)(s:k):
  ν (sample s Y (lower q))=eval ![ν Y,ν Y.derivative,ν (Polynomial.C s)] p*ν r:=by
 rw[lower_sample,MvPolynomial.map_eval,←he,map_mul,eval_C]
 have hf:ν ∘ ![Y,Y.derivative,Polynomial.C s] =
   ![ν Y,ν Y.derivative,ν (Polynomial.C s)]:=by
  funext i
  fin_cases i<;>rfl
 rw[hf]

theorem neq_clear{p:A E}{q:Aux k}{r:Polynomial k}(hr:r≠0)
  (he:p*C (ν r)=map ν q)(hp:p≠0):lower q≠0:=by
 intro h
 have hi:Function.Injective ν:=IsFractionRing.injective ..
 have hq:q=0:=by rw[←restore_lower q,h,map_zero]
 rw[hq,map_zero] at he
 exact mul_ne_zero hp (MvPolynomial.C_ne_zero.mpr ((map_ne_zero_iff _ hi).mpr hr)) he


variable{a w l:ℕ}

def Boxed(p:Form k)(a w l:ℕ):=
 degreeOf 1 p≤a∧degreeOf 2 p≤w∧degreeOf 3 p≤l

theorem Boxed.shrink{s p:Form k}(h:Boxed (s*p) a w l)(hs:s≠0):
  Boxed p a w l:=by
 by_cases hp:p=0
 · simp[Boxed,hp]
 unfold Boxed at *
 rw[degreeOf_mul_eq hs hp,degreeOf_mul_eq hs hp,degreeOf_mul_eq hs hp] at h
 omega

theorem clean_pair(Z:k→ Polynomial k→ Prop)(P Q:Form k)
  (hne:Q≠0)(hp:Boxed P a w l)(hq:Boxed Q a w l)
  (hs:∀s Y,Z s Y→sample s Y Q*Y.derivative.derivative=sample s Y P):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤a∧degreeOf 2 R≤w ∧
    degreeOf 3 R≤l) ∧
   (∀α:k, ¬ (X 0-C α∣P∧X 0-C α∣Q)) ∧
   ∀s Y,Z s Y→sample s Y Q*Y.derivative.derivative=sample s Y P:=by
 generalize hd:degreeOf 0 Q=d
 induction d using Nat.strong_induction_on generalizing P Q with
 | ind d ih=>
  by_cases hh:∀α:k, ¬ (X 0-C α∣P∧X 0-C α∣Q)
  · refine⟨P,Q,hne,?_,hh,hs⟩
    intro R hR
    rcases hR with rfl|hR
    · exact hp
    · rw[show R=Q from hR]
      exact hq
  push Not at hh
  obtain⟨α,⟨P',rfl⟩,⟨Q',rfl⟩⟩:=hh
  have hs':=left_ne_zero_of_mul hne
  have hq':=right_ne_zero_of_mul hne
  have hdeg:degreeOf 0 Q'<d:=by
   have hj:=degreeOf_add_le 0 ((X 0-C α):Form k) (C α)
   rw[sub_add_cancel,degreeOf_X_self,degreeOf_C] at hj
   rw[degreeOf_mul_eq hs' hq'] at hd
   omega
  refine ih _ hdeg P' Q' hq' (hp.shrink hs') (hq.shrink hs') ?_ rfl
  intro s Y hY
  have hb:=hs s Y hY
  rw[map_mul,map_mul,mul_assoc] at hb
  refine mul_left_cancel₀ ?_ hb
  rw[map_sub,sample_X,sample_C]
  exact Polynomial.X_sub_C_ne_zero α


theorem clear_equation(G:B E)(hd:level (some 2) G=1)
  (hy:level (some 0) G≤a)(hv:level (some 1) G≤w)
  (ht:G.natDegree≤l):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤a∧degreeOf 2 R≤w ∧
    degreeOf 3 R≤l) ∧
   (∀α:k, ¬ (X 0-C α∣P∧X 0-C α∣Q)) ∧
   ∀(s:k) (Y:Polynomial k),
    (G.map (eval ![ν Y,ν Y.derivative,ν Y.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s Y Q*Y.derivative.derivative=sample s Y P:=by
 obtain⟨P,Q,hq,hf,hsol⟩:=solveV G hd hy hv ht
 obtain⟨S,T,r,hr,hS,hT⟩:=clear_pair (k:=k) P Q
 refine clean_pair _ (lower S) (lower T) (neq_clear hr hT hq) ?_ ?_ ?_
 · obtain⟨j₀,j₁,j₂⟩:=hf P (by simp)
   exact⟨(degree_clear hS 0).trans j₀,(degree_clear hS 1).trans j₁,
    (degree_clear hS 2).trans j₂⟩
 · obtain⟨j₀,j₁,j₂⟩:=hf Q (by simp)
   exact⟨(degree_clear hT 0).trans j₀,(degree_clear hT 1).trans j₁,
    (degree_clear hT 2).trans j₂⟩
 · intro s Y he
   apply IsFractionRing.injective (Polynomial k) E
   rw[map_mul,sample_clear hT,sample_clear hS,mul_right_comm,hsol _ _ _ _ he]

end Aster71.Plane.Quad
end
