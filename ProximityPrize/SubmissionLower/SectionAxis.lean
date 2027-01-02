import ProximityPrize.SubmissionLower.SectionCore
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
namespace a6D.Sections
open Module Finset MvPolynomial
open scoped Classical
variable{σ ι K:Type*} [Field K]
def factor (j : σ) (c : K) : MvPolynomial σ K := «X» j - C c
def axis(j:σ)(c:K):MvPolynomial σ K →ₐ[K] MvPolynomial σ K:=
 aeval fun x => if x = j then C c else «X» x
theorem lMU(j:σ)(c:K):factor j c≠0:=by
 intro h
 have hh:=congrArg (eval (fun _:σ=>c+1)) h
 simp[factor] at hh
theorem tST(s:Finset ι)(j:ι→σ)(c:ι→K):
  (∏i∈s,factor (j i) (c i))≠0:=
 prod_ne_zero_iff.mpr (fun _ _=>lMU _ _)
@[simp] theorem tSO (j:σ) (c:K) (x:σ):
  axis j c («X» x) = if x = j then C c else «X» x := aeval_X _ _
@[simp] theorem tSN (j:σ) (c d:K):axis j c (C d)=C d:=aeval_C _ _
@[simp] theorem tSP (j:σ) (c:K):axis j c (factor j c)=0:=by
 simp[factor]
theorem tSQ{j k:σ}{c d:K}(hn:(j,c)≠(k,d)):
  axis j c (factor k d)≠0:=by
 rw[factor,map_sub,tSO,tSN]
 split
 · rename_i h
   exact sub_ne_zero.mpr fun he=>hn (Prod.ext h.symm ((C_injective σ K) he))
 exact lMU k d
theorem tSS(j:σ)(c:K)(p:MvPolynomial σ K):
  factor j c∣p-axis j c p:=by
 induction p using MvPolynomial.induction_on with
 | C r=>simp
 | add p q hp hq=>
  rw[map_add,add_sub_add_comm]
  exact dvd_add hp hq
 | mul_X p i hp=>
  have hx : factor j c ∣ «X» i - axis j c («X» i) := by
   rw[tSO]
   split
   · rename_i hi
     subst i
     exact dvd_refl _
   simp
  rw [map_mul,show p * «X» i - axis j c p * axis j c («X» i) =
   (p - axis j c p) * «X» i + axis j c p * («X» i - axis j c («X» i)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)
theorem tSR{j:σ}{c:K}{p:MvPolynomial σ K}
  (hp:axis j c p=0):factor j c∣p:=by
 simpa only[hp,sub_zero] using tSS j c p
theorem tSV(V:Submodule K (MvPolynomial σ K))[Module.Finite K V]
  (s:Finset ι)(j:ι→σ)(c:ι→K)(hpair:Set.InjOn (fun i=>(j i,c i)) ↑s):
  finrank K V≤finrank K (slice V (∏i∈s,factor (j i) (c i))) +
   ∑i∈s,finrank K (V.map (axis (j i) (c i)).toLinearMap):=by
 exact tSU V s (fun i=>axis (j i) (c i)) (fun i=>factor (j i) (c i))
  (fun i _=>lMU _ _) (fun _ _ _ h=>tSR h)
  (fun _ hi _ hk h=>tSQ fun he=>h (hpair hi hk he))
end a6D.Sections
end
