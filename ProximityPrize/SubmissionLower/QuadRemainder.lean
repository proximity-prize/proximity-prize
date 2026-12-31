import Mathlib.Algebra.Ring.GeomSum
import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
open MvPolynomial Finset
variable{k:Type} [Field k]
private def residual(P:Form k)(d:Fin 4 →₀ ℕ):Form k:=
 monomial (d-Finsupp.single 2 (d 2)) (P.coeff d)

private theorem span(P:Form k):P= ∑d∈P.support,residual P d*X 2^d 2:=by
 conv=>lhs;rw[P.as_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hl:Finsupp.single (2:Fin 4) (d 2)≤d:=by
  intro i
  by_cases hi:i=2
  · simp[hi]
  simp[Finsupp.single_eq_of_ne hi]
 rw[residual,X_pow_eq_monomial,monomial_mul_monomial,tsub_add_cancel_of_le hl,mul_one]

private theorem residual_zero(P:Form k)(d:Fin 4 →₀ ℕ):degreeOf 2 (residual P d)=0:=by
 rw[residual]
 by_cases h:P.coeff d=0
 · simp[h]
 simp[degreeOf_monomial_eq _ _ h,Finsupp.tsub_apply]

theorem part_free_of_degree{P:Form k}(hp:degreeOf 2 P=0):pderiv 2 P=0:=
 pderiv_eq_zero_of_notMem_vars (fun h=>mem_vars_iff_degreeOf_ne_zero.mp h hp)

theorem affine_v{R:Form k}(hr:degreeOf 2 R≤1):
  degreeOf 2 (pderiv 2 R)=0∧degreeOf 2 (pderiv 2 R*X 2-R)=0:=by
 have hf (d:Fin 4 →₀ ℕ) (hd:d∈R.support):
   let U:=residual R d*X 2^d 2
   degreeOf 2 (pderiv 2 U)=0∧degreeOf 2 (pderiv 2 U*X 2-U)=0:=by
  have hle:=(monomial_le_degreeOf 2 hd).trans hr
  have hder:=part_free_of_degree (residual_zero R d)
  rcases (show d 2=0∨d 2=1 by omega) with h|h
  · simp[h,hder,residual_zero]
  · simp[h,pderiv_mul,hder,pderiv_X,residual_zero]
 have ha:=span R
 constructor
 · refine Nat.eq_zero_of_le_zero ?_
   rw[ha,map_sum]
   exact(degreeOf_sum_le ..).trans (Finset.sup_le fun d hd=>(hf d hd).1.le)
 · refine Nat.eq_zero_of_le_zero ?_
   rw[ha,map_sum,sum_mul,←sum_sub_distrib]
   exact(degreeOf_sum_le ..).trans (Finset.sup_le fun d hd=>(hf d hd).2.le)

theorem deriv_bound(i j:Fin 4)(T:Form k):
  degreeOf i (pderiv j T)≤degreeOf i T:=by
 conv_lhs=>rw[T.as_sum,map_sum]
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 rw[pderiv_monomial]
 by_cases h:T.coeff d*(d j:k)=0
 · simp[h]
 · rw[degreeOf_monomial_eq _ _ h,Finsupp.tsub_apply]
   exact(Nat.sub_le _ _).trans (monomial_le_degreeOf i hd)




theorem remainder_bounded(R P:Form k)(d:ℕ)
  (hR:degreeOf 2 R≤1)(hP:degreeOf 2 P≤d):
  ∃N:Form k,degreeOf 2 N=0∧R∣(pderiv 2 R)^d*P-N ∧
   ∀i:Fin 4,i≠2→degreeOf i N≤degreeOf i P+d*degreeOf i R:=by
 let a:=pderiv 2 R
 let b:=a*X 2-R
 let F (m:Fin 4 →₀ ℕ):=residual P m*a^(d-m 2)*b^m 2
 refine⟨∑m∈P.support,F m,?_,?_,?_⟩
 · obtain⟨ha,hb⟩:=affine_v hR
   refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le ..).trans <| Finset.sup_le fun m hm=> ?_)
   apply(degreeOf_mul_le ..).trans
   apply(Nat.add_le_add (degreeOf_mul_le ..) (degreeOf_pow_le ..)).trans
   apply(Nat.add_le_add (Nat.add_le_add le_rfl (degreeOf_pow_le ..)) le_rfl).trans
   simp only[a,b,ha,hb,residual_zero,mul_zero,add_zero,le_refl]
 · conv=>rhs;lhs;rhs;rw[span P]
   rw[Finset.mul_sum,←sum_sub_distrib]
   refine Finset.dvd_sum fun m hm=> ?_
   have hl:=(monomial_le_degreeOf 2 hm).trans hP
   have he:a^d=a^(d-m 2)*a^(m 2):=by rw[←pow_add,Nat.sub_add_cancel hl]
   have hf:R∣(a*X 2)^m 2-b^m 2:=
    dvd_trans (show R∣a*X 2-b by rw[show b=a*X 2-R from rfl,sub_sub_cancel]) ((Commute.all _ _).sub_dvd_pow_sub_pow _)
   change R∣a^d*(residual P m*X 2^m 2)-_
   rw[he]
   convert dvd_mul_of_dvd_right hf (residual P m*a^(d-m 2)) using 1
   unfold F
   rw[mul_pow]
   ring
 · intro i hi
   have ha:degreeOf i a≤degreeOf i R:=deriv_bound .. 
   have hb:degreeOf i b≤degreeOf i R:=by
    apply(degreeOf_sub_le ..).trans
    refine max_le ((degreeOf_mul_le ..).trans ?_) le_rfl
    simpa[degreeOf_X,hi,Ne.symm hi] using ha
   refine(degreeOf_sum_le ..).trans (Finset.sup_le fun m hm=> ?_)
   have hl:=(monomial_le_degreeOf 2 hm).trans hP
   have hm':degreeOf i (residual P m)≤degreeOf i P:=by
    rw[residual,degreeOf_monomial_eq _ _ (mem_support_iff.mp hm),Finsupp.tsub_apply]
    exact(Nat.sub_le ..).trans (monomial_le_degreeOf _ hm)
   have ha':degreeOf i (a^(d-m 2))≤(d-m 2)*degreeOf i R:=
    (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ ha)
   have hb':degreeOf i (b^m 2)≤ m 2*degreeOf i R:=
    (degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hb)
   apply(degreeOf_mul_le ..).trans
   apply(Nat.add_le_add ((degreeOf_mul_le ..).trans <| Nat.add_le_add hm' ha') hb').trans
   rw[Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hl]

theorem remainder(R P:Form k)(d:ℕ)
  (hR:degreeOf 2 R≤1)(hP:degreeOf 2 P≤d):
  ∃N:Form k,degreeOf 2 N=0∧R∣(pderiv 2 R)^d*P-N:=by
 obtain⟨N,hN,h,_⟩:=remainder_bounded R P d hR hP
 exact⟨N,hN,h⟩

end Aster71.Plane.QuadTaylor.Singular
end
