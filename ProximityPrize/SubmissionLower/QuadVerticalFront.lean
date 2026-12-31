import Mathlib.Algebra.Ring.GeomSum
import ProximityPrize.SubmissionLower.QuadPoleHead
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import ProximityPrize.SubmissionLower.QuadStrongFocus
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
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
end
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
open MvPolynomial
open scoped Classical

variable{k:Type} [Field k]

private theorem vertical_prime(F:Form k)(hF:0<degreeOf 2 F):
  ∃T:Form k,Prime T∧T∣F∧0<degreeOf 2 T:=by
 induction F using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hF
 | unit U hU=>
  obtain⟨c,_,rfl⟩:=isUnit_iff_eq_C_of_isReduced.mp hU
  simp at hF
 | mul U T hU hT ih=>
  by_cases hpos:0<degreeOf 2 T
  · exact⟨T,hT.prime,dvd_mul_right _ _,hpos⟩
  rw[degreeOf_mul_eq hT.ne_zero hU] at hF
  obtain⟨V,hV,hVU,hdeg⟩:=ih (by omega)
  exact⟨V,hV,dvd_mul_of_dvd_right hVU _,hdeg⟩

private theorem vertical_zero{F:Form k}(h:degreeOf 2 F=0):pderiv 2 F=0:=
 pderiv_eq_zero_of_notMem_vars fun hv=>(mem_vars_iff_degreeOf_ne_zero.mp hv) h

private theorem linear_derivative{F:Form k}(hF:degreeOf 2 F=1):
  pderiv 2 F≠0∧degreeOf 2 (pderiv 2 F)=0:=by
 have hne:F≠0:=by
  rintro rfl
  simp at hF
 constructor
 · obtain⟨m,hm,htop⟩:=Finset.exists_mem_eq_sup F.support
    (support_nonempty.mpr hne) (fun m=>m 2)
   rw[←degreeOf_eq_sup,hF] at htop
   let e:Fin 4 →₀ ℕ:=m-Finsupp.single 2 1
   have hm':e+Finsupp.single 2 1=m:=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
   have he:e 2+1=m 2:=by
    simpa only[Finsupp.add_apply,Finsupp.single_eq_same] using
     congrArg (fun x:Fin 4 →₀ ℕ=>x 2) hm'
   have hc:(pderiv 2 F).coeff e≠0:=by
    rw[coeff_pderiv,hm',show e 2=0 by omega]
    simpa using mem_support_iff.mp hm
   exact fun h=>hc (by simp[h])
 · apply Nat.eq_zero_of_le_zero
   apply degreeOf_le_iff.mpr
   intro e he
   have hc:=mem_support_iff.mp he
   rw[coeff_pderiv] at hc
   have hm:e+Finsupp.single 2 1∈F.support:=
    mem_support_iff.mpr (left_ne_zero_of_mul hc)
   have hd:=monomial_le_degreeOf 2 hm
   rw[Finsupp.add_apply,Finsupp.single_eq_same,hF] at hd
   omega

private theorem vertical_elim{F T:Form k}(hT:0<degreeOf 2 T)
  (hF:degreeOf 2 F=0)(hTF:T∣F):F=0:=by
 by_contra hn
 obtain⟨U,rfl⟩:=hTF
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hF
 omega

/-- When the slope denominator has degree one in the vertical variable,
the two coefficients of the highest differentiated powers agree along it. -/
theorem vertical_front{P Q R B:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
  (h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (hQ:Q≠0)(hr:degreeOf 2 R=1)(hb:degreeOf 2 B=0)(he:Q=R*B)
  (hp:∀T:Form k,0<degreeOf 2 T→T∣Q→ ¬T∣P):
  part H 0 2*pderiv 2 R=part H 2 1*R:=by
 have hR:R≠0:=left_ne_zero_of_mul (he ▸ hQ)
 obtain⟨T,hT,⟨U,hRU⟩,hTpos⟩:=vertical_prime R (by omega)
 have hU:U≠0:=right_ne_zero_of_mul (hRU ▸ hR)
 have hTU:degreeOf 2 T+degreeOf 2 U=1:=by rwa[hRU,degreeOf_mul_eq hT.ne_zero hU] at hr
 have hTdeg:degreeOf 2 T=1:=by omega
 have hUdeg:degreeOf 2 U=0:=by omega
 let V:=U*B
 have hQ':Q=T*V:=by rw[he,hRU,mul_assoc]
 have hV:degreeOf 2 V=0:=
  Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans (by rwa[hUdeg,hb]))
 have hVne:V≠0:=right_ne_zero_of_mul (hQ' ▸ hQ)
 have hVnot:¬T∣V:=fun e=>hVne (vertical_elim hTpos hV e)
 have hP:¬T∣P:=hp T hTpos ⟨V,hQ'⟩
 obtain⟨hTd,hTddeg⟩:=linear_derivative hTdeg
 have hTdnot:¬T∣pderiv 2 T:=fun e=>hTd (vertical_elim hTpos hTddeg e)
 have hpdQ:pderiv 2 Q=pderiv 2 T*V:=by
  rw[hQ',pderiv_mul,vertical_zero hV,mul_zero,add_zero]
 have hpdR:pderiv 2 R=pderiv 2 T*U:=by
  rw[hRU,pderiv_mul,vertical_zero hUdeg,mul_zero,add_zero]

 let J:=Ray.chartJetFull P Q
 let J₀:=Q*Rank.side P+P*pderiv 2 P-P*Rank.side Q
 have hJ:J=Q*J₀-(P^2*V)*pderiv 2 T:=by
  dsimp only[J,J₀,Ray.chartJetFull,Ray.chartJet]
  rw[hpdQ]
  ring
 have hPV:¬T∣P^2*V:=by
  intro e
  exact(hT.dvd_mul.mp e).elim (fun e=>hP (hT.dvd_of_dvd_pow e)) hVnot
 have hJnot:¬T∣J:=by
  intro e
  have hf:=dvd_sub (show T∣Q*J₀ from dvd_mul_of_dvd_left ⟨V,hQ'⟩ _) e
  rw[hJ,sub_sub_cancel] at hf
  exact(hT.dvd_mul.mp hf).elim hPV hTdnot

 let E₀:=part H 0 2
 let F₀:=part H 2 1*P^2+part H 1 1*P*Q+part H 0 1*Q^2
 let G₀:=part H 3 0*P^3+part H 2 0*P^2*Q +
  part H 1 0*P*Q^2+part H 0 0*Q^3
 have hz:E₀*J^2+F₀*Q*J+G₀*Q^3=0:=h.cleared_eq_zero hw
 have heq:E₀*J^2= -(F₀*Q*J+G₀*Q^3):=by
  rw[eq_neg_iff_add_eq_zero,←add_assoc]
  exact hz
 have hdE:T∣E₀*J^2:=by
  refine⟨-(F₀*V*J+G₀*T^2*V^3),?_⟩
  rw[heq,hQ']
  ring
 obtain⟨A,hA⟩:T∣E₀:=
  (hT.dvd_mul.mp hdE).resolve_right (fun e=>hJnot (hT.dvd_of_dvd_pow e))
 have hAdeg:degreeOf 2 A=0:=by
  by_cases hAz:A=0
  · simp[hAz]
  have hn:part H 0 2≠0:=by
   change E₀≠0
   rw[hA]
   exact mul_ne_zero hT.ne_zero hAz
  have hbound:=part_degree hw hn
  change degreeOf 2 E₀+2*0+3*2≤7 at hbound
  rw[hA,degreeOf_mul_eq hT.ne_zero hAz,hTdeg] at hbound
  omega
 have hFdeg:degreeOf 2 (part H 2 1)=0:=by
  by_cases he':part H 2 1=0
  · simp[he']
  have hbound:=part_degree hw he'
  omega

 have hc:J*(A*J+F₀*V)+G₀*T^2*V^3=0:=by
  apply mul_left_cancel₀ hT.ne_zero
  rw[mul_zero]
  calc
   _=E₀*J^2+F₀*Q*J+G₀*Q^3:=by rw[hA,hQ'];ring
   _=0:=hz
 have hTsum:T∣A*J+F₀*V:=(hT.dvd_mul.mp (show T∣J*(A*J+F₀*V) from
  ⟨-(G₀*T*V^3),by linear_combination hc⟩)).resolve_left hJnot

 let diff:=part H 2 1-A*pderiv 2 T
 have hrem:T∣(A*J+F₀*V)-diff*(P^2*V):=by
  refine⟨V*(A*J₀+part H 1 1*P*V+part H 0 1*Q*V),?_⟩
  dsimp only[diff,F₀]
  rw[hJ,hQ']
  ring
 have hprod:T∣diff*(P^2*V):=by
  simpa only[sub_sub_cancel] using dvd_sub hTsum hrem
 have hdiffdeg:degreeOf 2 diff=0:=by
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_sub_le ..).trans (max_le hFdeg.le ?_)
  exact(degreeOf_mul_le ..).trans (by rw[hAdeg,hTddeg,zero_add])
 have hdiff:part H 2 1=A*pderiv 2 T:=
  sub_eq_zero.mp (vertical_elim hTpos hdiffdeg ((hT.dvd_mul.mp hprod).resolve_right hPV))
 change E₀*pderiv 2 R=_
 rw[hpdR,hA,hdiff,hRU]
 ring


/-- The cleared cubic evaluation at the root of the vertical denominator
is nonzero if no vertical divisor of the denominator divides the numerator. -/
theorem nondiv_rest{P Q R B:Form k}
  (hq:Q≠0)(hP:degreeOf 2 P≤3)(hr:degreeOf 2 R=1)
  (hs:degreeOf 3 R=0)(hb:degreeOf 2 B=0)(he:Q=R*B)
  (hp:∀T:Form k,0<degreeOf 2 T→T∣Q→ ¬T∣P):
  ∃N U:Form k,N≠0∧degreeOf 2 N=0 ∧
   degreeOf 1 N≤degreeOf 1 P+3*degreeOf 1 R∧degreeOf 3 N≤degreeOf 3 P ∧
   (pderiv 2 R)^3*P-N=R*U:=by
 obtain⟨N,hn,⟨U,hU⟩,hd⟩:=Singular.remainder_bounded R P 3 hr.le hP
 have hn':N≠0:=by
  intro hz
  obtain⟨T,hT,hTR,ht⟩:=vertical_prime R (by omega)
  have hf:T∣(pderiv 2 R)^3*P:=hTR.trans ⟨U,by simpa[hz] using hU⟩
  rcases hT.dvd_mul.mp hf with hf|hf
  · obtain⟨hR₀,hdR⟩:=linear_derivative hr
    exact hR₀ (vertical_elim ht hdR (hT.dvd_of_dvd_pow hf))
  · exact hp T ht (hTR.trans ⟨B,he⟩) hf
 exact⟨N,U,hn',hn,hd 1 (by decide),by simpa[hs] using hd 3 (by decide),hU⟩

end Aster71.Plane.QuadTaylor.FormalFlow
end
end
