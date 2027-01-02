-- ArcCurve
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwinSoftRule20
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
/- AsterLocal71 -/
section
/-! A finite local inequality on a curve. Every proper polynomial of every
degree is admitted at the same truncation level. Orders can be verified
modulo the prime independently at the different points. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Finite σ]{x:σ→E}{n t L:ℕ}
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
theorem a4n(h:g∈P⊔afE x t)(n:ℕ):
  amX P x (n+t)≤amX (P⊔Ideal.span {g}) x (n+t)+amX P x n:=by
 obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp h
 have hv':v∈P⊔Ideal.span {g}:=by
  have hh:=(P⊔Ideal.span {g}).sub_mem (Ideal.mem_sup_right
   (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hu)
  rwa[←he,add_sub_cancel_left,he] at hh
 have heq:P⊔Ideal.span {v}=P⊔Ideal.span {g}:=by
  apply le_antisymm
  · exact sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
  refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  rw[←he]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right
   (Ideal.mem_span_singleton_self v))
 rw[←heq]
 exact a4q P P v x n t Ideal.le_colon hv
theorem a4p(h:g∈P⊔afE x t)(hn:n<t):
  amX P x n=amX (P⊔Ideal.span {g}) x n:=by
 have hh:g∈P⊔afE x (n+1):=(sup_le_sup_left (al0 x hn) _) h
 have he:P⊔Ideal.span {g}⊔afE x (n+1)=P⊔afE x (n+1):=by
  rw[sup_right_comm]
  exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))
 rw[amX,amX,he]
theorem a4o(h:g∈P⊔afE x t)(n:ℕ):
  amX P x n*t≤(n+t)*amX (P⊔Ideal.span {g}) x n:=by
 by_cases ht:t=0
 · rw[ht,mul_zero]
   exact Nat.zero_le _
 induction n using Nat.strong_induction_on with
 | ind n ih=>
  by_cases hn:n<t
  · rw[a4p h hn,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hu:=ih (n-t) (by omega)
  rw[Nat.sub_add_cancel (by omega)] at hu
  have hw:=hu.trans (Nat.mul_le_mul_left n
   (a4m (P⊔Ideal.span {g}) x (Nat.sub_le _ _)))
  have hh:=a4n h (n-t)
  rw[Nat.sub_add_cancel (by omega)] at hh
  apply(Nat.mul_le_mul_right t hh).trans
  rw[add_mul,add_mul,mul_comm _ t,add_comm]
  exact Nat.add_le_add_right hw _
theorem a4r{T:Finset J}{u:J→σ→E}{ord:J→ℕ}
  (hu:Set.InjOn u (T:Set J))(hv:∀z∈T,g∈P⊔afE (u z) (ord z))
  (hl:∀z∈T,ord z≤L)(n:ℕ):
  (∑z∈T,amX P (u z) n*ord z) ≤
   (n+L)*volume (P⊔Ideal.span {g}) (T.image u) n:=by
 rw[volume,sum_image hu,mul_sum]
 refine sum_le_sum fun z hz=> ?_
 exact(a4o (hv z hz) n).trans
  (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl z hz) n))
theorem anm{T:Finset J}{u:J→σ→E}{ord:J→ℕ}
  (hu:Set.InjOn u (T:Set J))(hp:P.IsPrime)(hd:dim P=1)
  (hg:g∉P)(hv:∀z∈T,g∈P⊔afE (u z) (ord z))
  (hl:∀z∈T,ord z≤L)(n:ℕ):
  (∑z∈T,(amX P (u z) n:ℚ)*ord z) ≤
   ((n:ℚ)+L)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff:=by
 have h₁:(∑z∈T,(amX P (u z) n:ℚ)*ord z) ≤
   ((n:ℚ)+L)*volume (P⊔Ideal.span {g}) (T.image u) n:=by
  exact_mod_cast a4r hu hv hl n
 obtain⟨h₂,h₃⟩:=principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg
  le_rfl
 rw[show(affineHilbertPolynomial P).natDegree=1 from hd] at h₂ h₃
 have h₄:=apQ _ (show dim (P⊔Ideal.span {g})=0 by exact Nat.eq_zero_of_le_zero h₂)
  (T.image u) n
 rw[mul_assoc]
 refine h₁.trans (mul_le_mul_of_nonneg_left (h₄.trans ?_) (by positivity))
 simpa[Polynomial.leadingCoeff,show(affineHilbertPolynomial P).natDegree=1 from hd] using h₃
end aaa
end
end
/- AsterSum71 -/
section
/-! Exact discrete antiderivatives for leading-coefficient estimates.
The accumulated coefficient may lie exactly at the allowed bound. -/
set_option maxHeartbeats 750000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open Polynomial Filter abk.Geometry
open scoped Classical
variable{d t:ℕ}{V F:ℕ→ℕ}{q c:ℚ}
theorem a4t(m:ℕ)(t c:ℚ):
  (backwardDifference t (monomial (m+1) c)).coeff m=t*(m+1:ℕ)*c:=by
 by_cases h:c=0
 · simp[h,backwardDifference]
 have H:=coeff_backwardDifference_natDegree_sub_one t (monomial (m+1) c)
 simpa only[natDegree_monomial_eq _ h,Nat.succ_sub_one,leadingCoeff_monomial] using H
theorem a4s(t:ℚ)(ht:t≠0)(d:ℕ)
  (P:ℚ[X])(hp:P.natDegree≤d):
  ∃Q:ℚ[X],Q.natDegree≤d+1∧backwardDifference t Q=P ∧
   Q.coeff (d+1)=P.coeff d/(t*(d+1:ℕ)):=by
 induction d using Nat.strong_induction_on generalizing P with
 | ind d ih=>
  let c:=P.coeff d/(t*(d+1:ℕ))
  let M:=monomial (d+1) c
  let R:=P-backwardDifference t M
  have hm:M.natDegree≤d+1:=by unfold M;rw[natDegree_monomial];split<;>omega
  have hr:R.natDegree≤d:=
   (natDegree_sub_le ..).trans (max_le hp ((natDegree_backwardDifference_le ..).trans (by omega)))
  have hc:R.coeff d=0:=by
   unfold R M c
   rw[coeff_sub,a4t,mul_div_cancel₀ _ (mul_ne_zero ht (by positivity)),sub_self]
  by_cases hz:R=0
  · refine⟨M,hm,(sub_eq_zero.mp hz).symm,by simp[M,c]⟩
  have hh:R.natDegree<d:=lt_of_le_of_ne hr fun e=>
   leadingCoeff_ne_zero.mpr hz (by rw[leadingCoeff,e,hc])
  obtain⟨L,hL,he,_⟩:=ih (d-1) (by omega) R (by omega)
  refine⟨M+L,natDegree_add_le_of_degree_le hm (by omega),?_,?_⟩
  · rw[backwardDifference,map_add,add_sub_add_comm,←backwardDifference,←backwardDifference,he]
    exact add_sub_cancel _ _
  rw[coeff_add,coeff_eq_zero_of_natDegree_lt (by omega:L.natDegree<d+1),add_zero]
  simp[M,c]
theorem accumulate(hv:∀n,V (n+t)≤F (n+t)+V n)
  (hf:Cap F (d-1) c)(ht:0<t)(hd:0<d)
  (he:c≤t*(d:ℚ)*q):Cap V d q:=by
 obtain⟨Q,hq,hc,hf⟩:=hf
 obtain⟨P,hp,hP,hP'⟩:=a4s t (by positivity) (d-1) Q hq
 rw[Nat.sub_add_cancel hd] at hp hP'
 obtain⟨N,hN⟩:=eventually_atTop.mp hf
 let diff:=fun n:ℕ=>(V n:ℚ)-P.eval (n:ℚ)
 obtain⟨M,hM⟩:=((Set.finite_Iic (N+t)).image diff).bddAbove
 have hbd (n:ℕ):diff n≤M:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
   rcases le_or_gt n (N+t) with hn|hn
   · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
   have hvt:(V n:ℚ)≤F n+(V (n-t):ℚ):=by
    have a:=hv (n-t)
    rw[Nat.sub_add_cancel (by omega:t≤n)] at a
    exact_mod_cast a
   have h₁:=hN n (by omega)
   have hh:=ih (n-t) (by omega)
   rw[←hP,eval_backwardDifference,←Nat.cast_sub (by omega:t≤n)] at h₁
   unfold diff at hh ⊢
   linarith only[hvt,h₁,hh]
 refine⟨P+C M,natDegree_add_le_of_degree_le hp (by simp),?_,?_⟩
 · rw[coeff_add,coeff_C_of_ne_zero hd.ne',add_zero,hP',div_le_iff₀ (by positivity),mul_comm q]
   exact hc.trans he
 filter_upwards with n
 rw[eval_add,eval_C,add_comm]
 exact sub_le_iff_le_add.mp (hbd n)
end aaa
end
end
/- AsterWeighted71 -/
section
/-! Leading terms of weighted sums of local lengths. Orders can be checked
in the quotient at each point, and the bound is exact at the endpoint. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa
open MvPolynomial Finset Filter abk.Geometry
open scoped Classical
variable{E σ J:Type} [Field E][Finite σ]
 {P:Ideal (MvPolynomial σ E)}{g:MvPolynomial σ E}
 {T:Finset J}{u:J→σ→E}{w v:J→ℕ}
 {d l:ℕ}{c b:ℚ}{F G:ℕ→ℕ}
theorem af5(h:Cap F d c)(hg:∀n,G n≤F n)(hb:c≤b):Cap G d b:=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Q,hq,hc.trans hb,?_⟩
 filter_upwards [he] with n hn
 exact(show(G n:ℚ)≤F n by exact_mod_cast hg n).trans hn
theorem amn(h:Cap F d c)(l:ℕ):
  Cap (fun n=>l*F n) d (l*c):=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Polynomial.C (l:ℚ)*Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
 · rw[Polynomial.coeff_C_mul]
   exact mul_le_mul_of_nonneg_left hc (by positivity)
 filter_upwards [he] with n hn
 rw[Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
 exact mul_le_mul_of_nonneg_left hn (by positivity)
theorem aoX(h:Cap (fun n=>l*F n) d c)(hl:0<l)(hb:c≤l*b):
  Cap F d b:=by
 obtain⟨Q,hq,hc,he⟩:=h
 refine⟨Polynomial.C (l:ℚ)⁻¹*Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
 · rw[Polynomial.coeff_C_mul,inv_mul_le_iff₀ (by positivity)]
   exact hc.trans hb
 filter_upwards [he] with n hn
 rw[Polynomial.eval_mul,Polynomial.eval_C,le_inv_mul_iff₀ (by positivity)]
 rwa[Nat.cast_mul] at hn
def load(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E)
  (w:J→ℕ)(n:ℕ):= ∑z∈T,w z*amX P (u z) n
def band(P:Ideal (MvPolynomial σ E))(T:Finset J)(u:J→σ→E)
  (w v:J→ℕ)(n:ℕ):=
 ∑z∈T,w z * ∑i∈range (v z),amX P (u z) (n+i)
omit [Finite σ] in
theorem aph(h:Set.InjOn u (T:Set J)):
  load P T u (fun _=>1)=volume P (T.image u):=by
 funext n
 rw[load,volume,sum_image h]
 simp
omit [Finite σ] in
theorem api(l:ℕ):
  load P T u (fun z=>l*w z)=fun n=>l*load P T u w n:=by
 funext n
 rw[load,load,mul_sum]
 simp only[mul_assoc]
omit [Finite σ] in
theorem aBv(hw:∀z∈T,w z≤v z)(n:ℕ):load P T u w n≤load P T u v n:=
 sum_le_sum fun z hz=>Nat.mul_le_mul_right _ (hw z hz)
theorem aol(g:MvPolynomial σ E)(n:ℕ):
  load P T u w n≤load (P⊔Ideal.span {g}) T u w n+load (P.colon {g}) T u w n:=by
 rw[load,load,load,←sum_add_distrib]
 apply sum_le_sum
 intro z _
 rw[←mul_add]
 exact Nat.mul_le_mul_left _ (by
  simpa[volume] using a4u P g {u z} n)
theorem a4k(n:ℕ):load P T u (fun z=>w z*v z) n≤band P T u w v n:=by
 apply sum_le_sum
 intro z _
 rw[mul_assoc]
 apply Nat.mul_le_mul_left
 have he:=sum_le_sum (s:=range (v z)) (f:=fun _=>amX P (u z) n)
  (g:=fun i=>amX P (u z) (n+i)) (fun i _=>a4m P (u z) (by omega))
 simpa only[sum_const,card_range,smul_eq_mul] using he
theorem a4l(hv:∀z∈T,g∈P⊔afE (u z) (v z))(hl:∀z∈T,v z≤l)
  (n:ℕ):band P T u w v (n+1) ≤
   load (P⊔Ideal.span {g}) T u w (n+1+l)+band P T u w v n:=by
 rw[band,load,band,←sum_add_distrib]
 apply sum_le_sum
 intro z hz
 rw[←mul_add]
 apply Nat.mul_le_mul_left
 have he:=sum_range_succ' (fun i=>amX P (u z) (n+i)) (v z)
 rw[sum_range_succ] at he
 have heq:(fun i=>amX P (u z) (n+(i+1)))=(fun i=>amX P (u z) (n+1+i)):=by
  funext i
  rw[show n+(i+1)=n+1+i by omega]
 rw[heq] at he
 simp only[Nat.add_zero] at he
 have hi:=a4n (hv z hz) n
 have ht:=a4m (P⊔Ideal.span {g}) (u z)
  (show n+v z≤n+1+l by have:=hl z hz;omega)
 refine Nat.add_le_add_iff_right.mp (show _+amX P (u z) n≤_ from ?_)
 rw[←he]
 omega
theorem aoj(hv:∀z∈T,g∈P⊔afE (u z) (v z))
  (hd:0<d)(h:Cap (load (P⊔Ideal.span {g}) T u w) (d-1) c)
  (hb:c≤d*b):Cap (load P T u (fun z=>w z*v z)) d b:=by
 let l:=T.sup v
 have hh:∀z∈T,v z≤l:=fun z hz=>le_sup hz
 have ha:Cap (band P T u w v) d b:=
  accumulate (t:=1) (F:=fun n=>load (P⊔Ideal.span {g}) T u w (n+l))
   (a4l hv hh) (h.shift l) (by decide) hd (by simpa using hb)
 exact af5 ha a4k le_rfl
end aaa
end
end
end
