import ProximityPrize.SubmissionLower.QuadPoleHead
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 900000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Pole.Low
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
private def lead(Q:Form k)(i:ℕ):Polynomial k:=
 ∑t∈Q.support,if t 0=0∧t 2=i then pc (Q.coeff t)*px^t 3 else 0

private theorem lead_width{e:ℕ}{Q:Form k}(hQ:narrow e Q)(i:ℕ):
  (lead Q i).natDegree≤444:=by
 unfold lead
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun t ht=> ?_)
 split
 · refine(Polynomial.natDegree_mul_le ..).trans ?_
   rw[Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add]
   exact(hQ t ht).1
 · simp

private theorem lead_ne{Q:Form k}{t:Fin 4 →₀ ℕ}(ht:t∈Q.support)
  (ht₀:t 0=0)(h₂:∀i∈Q.support,i 0=0→i 1=0):lead Q (t 2)≠0:=by
 have hh:(lead Q (t 2)).coeff (t 3)=Q.coeff t:=by
  unfold lead
  rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem t ht]
  · simp[ht₀,Polynomial.coeff_C_mul_X_pow]
  intro u hu hu'
  split
  · next h=>
    have hs:t 3≠u 3:=by
     intro he
     have ht₂:=h₂ t ht ht₀
     have hu₂:=h₂ u hu h.1
     apply hu'
     ext i
     fin_cases i
     · exact h.1.trans ht₀.symm
     · exact hu₂.trans ht₂.symm
     · exact h.2
     · exact he.symm
    rw[Polynomial.coeff_C_mul_X_pow,if_neg hs]
  · simp
 intro hz
 rw[hz,Polynomial.coeff_zero] at hh
 exact(mem_support_iff.mp ht) hh.symm

private theorem lead_eval{e:ℕ}{Q:Form k}(he:e≤2)(hQ:narrow e Q)
  (hdepth:degreeOf 2 Q≤2)(h₂:∀i∈Q.support,i 0=0→i 1=0)(x z:k):
  (lead Q 2).eval z*x^2+(lead Q 1).eval z*x+(lead Q 0).eval z =
   eval ![0,x,x,z] Q:=by
 conv_rhs=>rw[Q.as_sum,map_sum]
 simp only[lead,Polynomial.eval_finsetSum,Finset.sum_mul,←Finset.sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 by_cases ht₀:t 0=0
 · have ht₂:=h₂ t ht ht₀
   have h:=(monomial_le_degreeOf 2 ht).trans hdepth
   have h₁:t 2=0∨t 2=1∨t 2=2:=by omega
   rcases h₁ with h₁|h₁|h₁ <;>
    simp[ht₀,h₁,ht₂,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four]<;>ring
 · simp[ht₀,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four,zero_pow ht₀]

theorem quadratic{e:ℕ}{Q:Form k}(he:e≤2)(hQ:narrow e Q)
  (hdepth:degreeOf 2 Q≤2)(h₂:∀i∈Q.support,i 0=0→i 1=0)(h₀:¬ X 0∣Q):
  ∃A B C:Polynomial k,A.natDegree≤444∧B.natDegree≤444∧C.natDegree≤444 ∧
   (A≠0∨B≠0∨C≠0) ∧
   ∀x z:k,A.eval z*x^2+B.eval z*x+C.eval z=eval ![0,x,x,z] Q:=by
 refine⟨lead Q 2,lead Q 1,lead Q 0,lead_width hQ _,lead_width hQ _,lead_width hQ _,?_,
  lead_eval he hQ hdepth h₂⟩
 have hex:∃t∈Q.support,t 0=0:=by
  by_contra! hn
  apply h₀
  rw[Q.as_sum]
  exact dvd_sum fun t ht=>X_dvd_monomial.mpr (Or.inr (hn t ht))
 obtain⟨t,ht,ht₀⟩:=hex
 have hw:=(monomial_le_degreeOf 2 ht).trans hdepth
 have h₁:t 2=0∨t 2=1∨t 2=2:=by omega
 have hn:=lead_ne ht ht₀ h₂
 rcases h₁ with h|h|h<;>rw[h] at hn
 · exact Or.inr (Or.inr hn)
 · exact Or.inr (Or.inl hn)
 · exact Or.inl hn

private theorem eval_zero_path(z:k)(u v:Polynomial k)(F:Form k):
  (path z u v F).eval 0=eval ![0,u.eval 0,v.eval 0,z] F:=by
 have h:(Polynomial.evalRingHom 0).comp (path z u v) =
   eval ![0,u.eval 0,v.eval 0,z]:=by
  ext i
  · simp[path]
  · fin_cases i<;>simp[path]
 exact DFunLike.congr_fun h F

theorem early{P Q:Form k}{z β:k}{g:Polynomial k}(hq:X 0∣Q)
  (h:path z (Polynomial.taylor β g).divX (Polynomial.taylor β g.derivative) Q *
     (Polynomial.taylor β g.derivative).derivative =
     path z (Polynomial.taylor β g).divX (Polynomial.taylor β g.derivative) P):
  eval ![0,g.derivative.eval β,g.derivative.eval β,z] P=0:=by
 have hv:(Polynomial.taylor β g.derivative).eval 0=g.derivative.eval β:=by
  simp[Polynomial.taylor_eval]
 have hu:(Polynomial.taylor β g).divX.eval 0=g.derivative.eval β:=by
  rw[←Polynomial.taylor_coeff_zero β g.derivative,Polynomial.taylor_derivative,
   Polynomial.coeff_derivative,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_divX]
  simp
 obtain⟨F,rfl⟩:=hq
 have hh:=congrArg (Polynomial.eval 0) h
 rw[Polynomial.eval_mul,eval_zero_path,eval_zero_path,hu,hv,map_mul,eval_X] at hh
 simpa using hh.symm

end Aster71.Plane.QuadTaylor.Pole.Low
end
