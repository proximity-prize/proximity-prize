import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Order
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Tactic.FinCases
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.Quad
section
abbrev A(E:Type) [Field E]:=MvPolynomial (Fin 3) E
abbrev B(E:Type) [Field E]:=Polynomial (A E)
abbrev Stack(E:Type) [Field E]:=Polynomial (B E)

variable{E Φ:Type} [Field E][Field Φ]

/-- The label is the extra coordinate of the multivariate polynomial. -/
def level(i:Option (Fin 3))(p:B E):ℕ:=
 MvPolynomial.degreeOf i ((MvPolynomial.optionEquivLeft E (Fin 3)).symm p)

/-- Price of a coordinate after adjoining the last jet with weight w. -/
def boxed(i:Option (Fin 3))(w d:ℕ)(p:Stack E):Prop:=
 ∀j:ℕ,p.coeff j≠0→level i (p.coeff j)+w*j≤d

/-- Substitute the first three coordinates and then the final jet. -/
def read(φ:A E →+* Φ)(x:Φ)(p:Stack E):Polynomial Φ:=
 Polynomial.eval₂ (Polynomial.mapRingHom φ) (Polynomial.C x) p

end
section
set_option linter.all false
open MvPolynomial
open scoped Classical
variable{E:Type} [Field E][CharP E 2130706433]
private theorem small_cast_ne_zero{m:ℕ}(hm:0< m)(hn:m<2130706433):(m:E)≠0:=by
 intro h
 exact(Nat.not_le.mpr hn) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff E 2130706433 m).mp h))

private theorem extract_power(R:A E)(hR:R≠0)(hr:0<R.degreeOf 1)
  (F:A E)(hF:F≠0):∃n:ℕ, ∃S:A E,F=R^n*S∧ ¬R∣S:=by
 by_cases he:R∣F
 · obtain⟨G,hG⟩:=he
   have hG₀:G≠0:=fun hz=>hF (by simp[hG,hz])
   obtain⟨n,S,hS,hn⟩:=extract_power R hR hr G hG₀
   exact⟨n+1,S,by rw[hG,hS,pow_succ' R n,mul_assoc],hn⟩
 · exact⟨0,F,by simp,he⟩
termination_by F.degreeOf 1
decreasing_by
 rw[hG,degreeOf_mul_eq hR hG₀]
 omega

private theorem derivative_not_dvd(R:A E)(hr:0<R.degreeOf 1)
  (hp:R.degreeOf 1<2130706433):¬R∣pderiv 1 R:=by
 have hR:R≠0:=by rintro rfl;simp at hr
 have hlt:(pderiv 1 R).degreeOf 1<R.degreeOf 1:=(degreeOf_lt_iff hr).2 <| by
  intro m hm
  have hc:=mem_support_iff.mp hm
  rw[coeff_pderiv] at hc
  have hs:m+Finsupp.single 1 1∈R.support:=mem_support_iff.mpr <| fun z=>hc (by simp[z])
  have hd:=monomial_le_degreeOf 1 hs
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hd
  omega
 have hD:pderiv 1 R≠0:=by
  obtain⟨m,hm,he⟩:=Finset.exists_mem_eq_sup R.support (support_nonempty.mpr hR) (fun m=>m 1)
  rw[←degreeOf_eq_sup] at he
  let x:Fin 3 →₀ ℕ:=m-Finsupp.single 1 1
  have hx:x+Finsupp.single 1 1=m:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hx₁:x 1+1=m 1:=by
   simpa only[Finsupp.add_apply,Finsupp.single_eq_same] using congrArg (fun t:Fin 3 →₀ ℕ=>t 1) hx
  have hn:(m 1:E)≠0:=small_cast_ne_zero (by omega) (by omega)
  intro hz
  have hc:(pderiv 1 R).coeff x≠0:=by
   rw[coeff_pderiv,hx,←Nat.cast_one,←Nat.cast_add,hx₁]
   exact mul_ne_zero (mem_support_iff.mp hm) hn
  exact hc (by simp[hz])
 rintro ⟨S,h⟩
 have hS:S≠0:=fun hz=>hD (by simp[h,hz])
 rw[h,degreeOf_mul_eq hR hS] at hlt
 omega

theorem vertical_factor{P Q e u v:A E}(D:Derivation ℤ (A E) (A E))
  (hq:Q≠0)(hv:Q.degreeOf 1<2130706433)(hpq:IsRelPrime P Q)
  (he:let J:=Q^2*D P+P*Q*pderiv 1 P-P*Q*D Q-P^2*pderiv 1 Q
   e*J^2+Q*J*u+Q^3*v=0)
  {R:A E}(hr:Prime R)(hd:R∣Q)(hy:0<degreeOf 1 R):R∣e:=by
 have hp:¬R∣P:=fun h=>hr.not_unit (hpq h hd)
 obtain⟨S₁,hS₁⟩:=hd
 have hS₁₀:S₁≠0:=fun hz=>hq (by simp[hS₁,hz])
 obtain⟨n,S,hS,hSn⟩:=extract_power R hr.ne_zero hy S₁ hS₁₀
 have hQ:Q=R^(n+1)*S:=by rw[hS₁,hS,pow_succ' R n,mul_assoc]
 have hS₀:S≠0:=fun hz=>hq (by simp[hQ,hz])
 have hdeg:Q.degreeOf 1=(n+1)*R.degreeOf 1+S.degreeOf 1:=by
  rw[hQ,degreeOf_mul_eq (pow_ne_zero _ hr.ne_zero) hS₀,degreeOf_pow_eq _ _ _ hr.ne_zero]
 have hRle:R.degreeOf 1≤(n+1)*R.degreeOf 1:=by rw[Nat.add_mul,one_mul];omega
 have hnle:n+1≤(n+1)*R.degreeOf 1:=calc
  n+1=(n+1)*1:=(Nat.mul_one _).symm
  _≤(n+1)*R.degreeOf 1:=Nat.mul_le_mul_left _ hy
 have hm:((n+1:ℕ):E)≠0:=small_cast_ne_zero (by omega) (by omega)
 have hmu:IsUnit ((n+1:ℕ):A E):=by rw[←C_eq_natCast];exact hm.isUnit.map C
 have hdR:¬R∣pderiv 1 R:=derivative_not_dvd R hy (by omega)
 let J:=Q^2*D P+P*Q*pderiv 1 P-P*Q*D Q-P^2*pderiv 1 Q
 change e*J^2+Q*J*u+Q^3*v=0 at he
 let T:=R^(n+1)*S^2*D P+P*S*pderiv 1 P-P*S*D Q-P^2*pderiv 1 S
 let B:=P^2*((n+1:ℕ):A E)*pderiv 1 R*S
 let H:=R*T-B
 have hQ':pderiv 1 Q=((n+1:ℕ):A E)*R^n*pderiv 1 R*S+R^(n+1)*pderiv 1 S:=by
  rw[hQ,pderiv_mul,pderiv_pow,Nat.add_sub_cancel]
 have hJ:J=R^n*H:=by
  dsimp only[J,H,T,B]
  rw[hQ',hQ,pow_succ R n]
  ring
 have hB:¬R∣B:=by
  intro h
  change R∣P^2*((n+1:ℕ):A E)*pderiv 1 R*S at h
  rcases hr.dvd_mul.mp h with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact hp (hr.dvd_of_dvd_pow h)
      · exact hr.not_unit (isUnit_of_dvd_unit h hmu)
    · exact hdR h
  · exact hSn h
 have hH:¬R∣H:=by
  intro h
  have hg:=dvd_sub (dvd_mul_right R T) h
  change R∣R*T-(R*T-B) at hg
  exact hB (by simpa using hg)
 have hqJ:R^(2*n+1)∣Q*J*u:=by
  refine⟨S*H*u,?_⟩
  rw[hQ,hJ,show 2*n+1=(n+1)+n by omega,pow_add R (n+1) n]
  ring
 have hq₃:R^(2*n+1)∣Q^3*v:=by
  have hpow:R^(2*n+1)∣(R^(n+1))^3:=by
   rw[←pow_mul]
   exact pow_dvd_pow _ (by omega)
  exact dvd_mul_of_dvd_left (hpow.trans (pow_dvd_pow_of_dvd ⟨S,hQ⟩ 3)) _
 have he':e*J^2= -(Q*J*u+Q^3*v):=by
  rw[eq_neg_iff_add_eq_zero,←add_assoc]
  exact he
 have hE:R^(2*n+1)∣e*J^2:=by rw[he'];exact(dvd_add hqJ hq₃).neg_right
 obtain⟨Y,hY⟩:=hE
 have hcancel:R^(2*n)*(e*H^2)=R^(2*n)*(R*Y):=calc
  _=e*J^2:=by rw[hJ,mul_pow,←pow_mul R n 2,Nat.mul_comm n 2];ring
  _=R^(2*n+1)*Y:=hY
  _=_:=by rw[pow_succ R (2*n)];ring
 have heH:R∣e*H^2:=⟨Y,mul_left_cancel₀ (pow_ne_zero _ hr.ne_zero) hcancel⟩
 exact(hr.dvd_mul.mp heH).resolve_right fun he=>hH (hr.dvd_of_dvd_pow he)

private theorem exists_vertical_factor(Q:A E)(hQ:0<Q.degreeOf 1):
  ∃R:A E,Prime R∧R∣Q∧0<R.degreeOf 1:=by
 induction Q using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hQ
 | unit U hU=>
  obtain⟨a,_,rfl⟩:=isUnit_iff_eq_C_of_isReduced.mp hU
  simp at hQ
 | mul G R hG hR ih=>
  by_cases hd:0<R.degreeOf 1
  · exact⟨R,hR.prime,dvd_mul_right _ _,hd⟩
  rw[degreeOf_mul_eq hR.ne_zero hG] at hQ
  obtain⟨T,hT,hTG,hTd⟩:=ih (by omega)
  exact⟨T,hT,dvd_mul_of_dvd_right hTG _,hTd⟩

private theorem divisor_degree_le{F G:A E}(hG:G≠0)(h:F∣G)(i:Fin 3):
  F.degreeOf i≤G.degreeOf i:=by
 obtain⟨T,rfl⟩:=h
 have hf:F≠0:=fun h=>hG (by simp[h])
 have ht:T≠0:=fun h=>hG (by simp[h])
 rw[degreeOf_mul_eq hf ht]
 omega

theorem vertical_split{e Q:A E}(hq:Q≠0)(he:e≠0)
  (hs:degreeOf 2 e=0)(ht:degreeOf 1 e≤1)
  (hf:∀R:A E,Prime R→R∣Q→0<degreeOf 1 R→R∣e):
  ∃(m:ℕ) (R B:A E),Q=R^m*B∧degreeOf 1 B=0 ∧
   degreeOf 1 R≤1∧degreeOf 2 R=0:=by
 by_cases hd:0<Q.degreeOf 1
 · obtain⟨R,hR,hRQ,hRd⟩:=exists_vertical_factor Q hd
   obtain⟨m,B,hQ,hB⟩:=extract_power R hR.ne_zero hRd Q hq
   have hRe:=hf R hR hRQ hRd
   have hRdeg:=divisor_degree_le he hRe 1
   have hRseed:=divisor_degree_le he hRe 2
   refine⟨m,R,B,hQ,?_,hRdeg.trans ht,by omega⟩
   by_contra! hb
   have hbpos:0<B.degreeOf 1:=by omega
   obtain⟨T,hT,hTB,hTd⟩:=exists_vertical_factor B hbpos
   have hTQ:T∣Q:=by rw[hQ];exact dvd_mul_of_dvd_right hTB _
   obtain⟨G,heq⟩:=hRe
   have hg:G≠0:=fun eg=>he (by simp[heq,eg])
   have hg₀:G.degreeOf 1=0:=by
    rw[heq,degreeOf_mul_eq hR.ne_zero hg] at ht
    omega
   have htE:=hf T hT hTQ hTd
   rw[heq] at htE
   have hTR:T∣R:=(hT.dvd_mul.mp htE).resolve_right <| by
    intro hfG
    have:=divisor_degree_le hg hfG 1
    omega
   exact hB ((hT.irreducible.dvd_symm hR.irreducible hTR).trans hTB)
 · exact⟨0,1,Q,by simp,by omega,by simp,by simp⟩

end
end Aster71.Plane.Quad
end
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Polynomial
open scoped BigOperators Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
def frontMap(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ):A E →+* Φ:=
 φ.toRingHom.comp (MvPolynomial.rename Fin.castSucc).toRingHom

def finalJet(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ):Φ:=φ (MvPolynomial.X 3)

def lastEquiv:MvPolynomial (Fin 4) E ≃ₐ[E] B E:=
 (MvPolynomial.renameEquiv E (finRotate 4)).trans (MvPolynomial.finSuccEquiv E 3)

private lemma rotate_last:finRotate 4 (3:Fin 4)=0:=finRotate_last

private lemma rotate_castSucc(i:Fin 3):finRotate 4 i.castSucc=i.succ:=
 finRotate_of_lt i.isLt

@[simp] theorem lastEquiv_C (a:E):
  lastEquiv (MvPolynomial.C a)=Polynomial.C (MvPolynomial.C a):=by
 simp[lastEquiv,MvPolynomial.finSuccEquiv_apply]

@[simp] theorem lastEquiv_X_last:
  lastEquiv (MvPolynomial.X (R:=E) (3:Fin 4))=Polynomial.X:=by
 simp[lastEquiv,rotate_last,MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem lastEquiv_X_lower (i:Fin 3):
  lastEquiv (MvPolynomial.X (R:=E) i.castSucc)=Polynomial.C (MvPolynomial.X i):=by
 simp[lastEquiv,rotate_castSucc,MvPolynomial.finSuccEquiv_X_succ]

theorem lastEquiv_natDegree(F:MvPolynomial (Fin 4) E):
  (lastEquiv F).natDegree=F.degreeOf 3:=by
 rw[lastEquiv,AlgEquiv.trans_apply,MvPolynomial.natDegree_finSuccEquiv,
  MvPolynomial.renameEquiv_apply, ←rotate_last,MvPolynomial.degreeOf_rename_of_injective]
 exact(finRotate 4).injective

def exponent(m:Fin 3 →₀ ℕ)(j:ℕ):Fin 4 →₀ ℕ:=
 Finsupp.mapDomain (finRotate 4).symm (m.cons j)

@[simp] theorem exponent_lower (m:Fin 3 →₀ ℕ) (j:ℕ) (i:Fin 3):
  exponent m j i.castSucc=m i:=by
 simp only[exponent,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,rotate_castSucc,
  Finsupp.cons_succ]

@[simp] theorem exponent_last (m:Fin 3 →₀ ℕ) (j:ℕ):
  exponent m j 3=j:=by
 simp only[exponent,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,rotate_last,
  Finsupp.cons_zero]

theorem coeff_lastEquiv(F:MvPolynomial (Fin 4) E)(j:ℕ)(m:Fin 3 →₀ ℕ):
  ((lastEquiv F).coeff j).coeff m=F.coeff (exponent m j):=by
 rw[lastEquiv,AlgEquiv.trans_apply,MvPolynomial.finSuccEquiv_coeff_coeff,
  MvPolynomial.renameEquiv_apply]
 have he:Finsupp.mapDomain (finRotate 4) (exponent m j)=m.cons j:=by
  ext i
  simp only[exponent,Finsupp.mapDomain_equiv_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
 rw[←he,MvPolynomial.coeff_rename_mapDomain _ (finRotate 4).injective]

theorem lift_read(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(F:MvPolynomial (Fin 4) E):
  (lastEquiv F).eval₂ (frontMap φ) (finalJet φ)=φ F:=by
 induction F using MvPolynomial.induction_on with
 | C a=>simp[frontMap]
 | add F G hF hG=>simp[hF,hG]
 | mul_X F i hF=>
  refine Fin.lastCases ?_ (fun j=> ?_) i
  · rw[show Fin.last 3=(3:Fin 4) by decide,map_mul,map_mul,
     lastEquiv_X_last,Polynomial.eval₂_mul,Polynomial.eval₂_X,hF]
    rfl
  · rw[map_mul,map_mul,lastEquiv_X_lower,Polynomial.eval₂_mul,Polynomial.eval₂_C,hF]
    simp[frontMap]

theorem lifted_lower(P:A E):
  lastEquiv (MvPolynomial.rename Fin.castSucc P)=Polynomial.C P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp
 | add P Q hP hQ=>simp[hP,hQ]
 | mul_X P i hP=>
  simp only[map_mul,MvPolynomial.rename_X,hP]
  rw[lastEquiv_X_lower (E:=E) i]

theorem front_linear_independent(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)
  {H:MvPolynomial (Fin 4) E}(hp:∀F,φ F=0→H∣F)
  (hH:H.degreeOf 3=2)(a b:A E)
  (hz:frontMap φ a*finalJet φ+frontMap φ b=0):a=0∧b=0:=by
 let G:=MvPolynomial.rename Fin.castSucc a*MvPolynomial.X 3 +
  MvPolynomial.rename Fin.castSucc b
 have h₀:φ G=0:=by simpa[G,frontMap,finalJet,map_add,map_mul] using hz
 have hG:lastEquiv G=Polynomial.C a*Polynomial.X+Polynomial.C b:=by
  simp[G,lifted_lower]
 have hG₀:lastEquiv G=0:=by
  by_contra hG₀
  have hd:=Polynomial.natDegree_le_of_dvd (map_dvd lastEquiv (hp G h₀)) hG₀
  rw[lastEquiv_natDegree,hH,hG] at hd
  have ht:(Polynomial.C a*Polynomial.X+Polynomial.C b).natDegree≤1:=by
   refine(Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
   exact(Polynomial.natDegree_mul_le ..).trans (by simp)
  omega
 rw[hG] at hG₀
 constructor
 · simpa[Polynomial.coeff_add,Polynomial.coeff_C_mul_X] using congrArg (fun q=>q.coeff 1) hG₀
 · simpa[Polynomial.coeff_add,Polynomial.coeff_C_mul_X] using congrArg (fun q=>q.coeff 0) hG₀

def transpose(r:ℕ)(l:ℕ)(raw:ℕ→MvPolynomial (Fin 4) E):Stack E:=
 Polynomial.ofFn (r+1) (fun j=>Polynomial.ofFn (l+1) (fun t=>(lastEquiv (raw t)).coeff j))

theorem transpose_natDegree(r l:ℕ)(raw:ℕ→MvPolynomial (Fin 4) E):
  (transpose r l raw).natDegree≤r:=by
 unfold transpose
 exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (Nat.succ_pos _) _)

theorem transpose_coeff(r l:ℕ)(raw:ℕ→MvPolynomial (Fin 4) E)(j t:ℕ)
  (hj:j≤r)(ht:t≤l):
  ((transpose r l raw).coeff j).coeff t=(lastEquiv (raw t)).coeff j:=by
 rw[transpose,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hj),
  Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le ht)]

theorem transpose_nonzero(r l:ℕ)(raw:ℕ→MvPolynomial (Fin 4) E){j t:ℕ}
  (h:((transpose r l raw).coeff j).coeff t≠0):j≤r∧t≤l:=by
 have hj:j≤r:=by
  by_contra hj
  have he:(transpose r l raw).coeff j=0:=
   Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (transpose_natDegree ..) (by omega))
  simp[he] at h
 refine⟨hj, ?_⟩
 by_contra ht
 rw[transpose,Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hj),
  Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)] at h
 exact h rfl

theorem transpose_read(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)
  (r l:ℕ)(raw:ℕ→MvPolynomial (Fin 4) E)(h:Polynomial Φ)
  (hr:∀t,(lastEquiv (raw t)).natDegree≤r)(hl:h.natDegree≤l)
  (he:∀t,φ (raw t)=h.coeff t):
  read (frontMap φ) (finalJet φ) (transpose r l raw)=h:=by
 ext t
 unfold read
 rw[Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (transpose_natDegree r l raw))]
 simp only[Polynomial.finsetSum_coeff, ←map_pow,Polynomial.coeff_mul_C,
  Polynomial.coeff_map,Polynomial.coe_mapRingHom]
 by_cases ht:t≤l
 · rw[←he t, ←lift_read φ (raw t),
    Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hr t))]
   refine Finset.sum_congr rfl fun j hj=> ?_
   rw[transpose_coeff r l raw j t (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) ht]
 · rw[Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hl (by omega))]
   apply Finset.sum_eq_zero
   intro j _
   have hz:((transpose r l raw).coeff j).coeff t=0:=by
    by_contra hz
    exact ht (transpose_nonzero r l raw hz).2
   simp[hz]

def RawBounds(a w n:ℕ)(F:MvPolynomial (Fin 4) E):Prop:=
 ∀m∈F.support,m.degree≤a∧Finsupp.weight Fin.val m≤w∧2*m 2+3*m 3≤n

def CoeffBounds(l a w n:ℕ)(P:Stack E):Prop:=
 ∀j t,(P.coeff j).coeff t≠0 →
  t≤l∧((P.coeff j).coeff t).degreeOf 0+j≤a ∧
   ((P.coeff j).coeff t).degreeOf 1+3*j≤w ∧
   2*((P.coeff j).coeff t).degreeOf 2+3*j≤n

private theorem exponent_degree_bound(m:Fin 3 →₀ ℕ)(j:ℕ):
  m 0+j≤(exponent m j).degree:=by
 have h₀:exponent m j (0:Fin 4)=m 0:=exponent_lower m j 0
 simp only[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Fin.sum_univ_succ,
  Fin.sum_univ_zero,smul_eq_mul,mul_one]
 change m 0+j≤exponent m j 0+(exponent m j 1+(exponent m j 2+(exponent m j 3+0)))
 rw[h₀,exponent_last]
 omega

private theorem exponent_index_bound(m:Fin 3 →₀ ℕ)(j:ℕ):
  m 1+3*j≤Finsupp.weight Fin.val (exponent m j):=by
 have h₁:exponent m j (1:Fin 4)=m 1:=exponent_lower m j 1
 simp only[Finsupp.weight_eq_sum,Fin.sum_univ_succ,Fin.sum_univ_zero,smul_eq_mul]
 change m 1+3*j≤exponent m j 0*0 +
  (exponent m j 1*1+(exponent m j 2*2+(exponent m j 3*3+0)))
 rw[h₁,exponent_last]
 omega

private theorem exponent_tail(m:Fin 3 →₀ ℕ)(j:ℕ):
  2*exponent m j 2+3*exponent m j 3=2*m 2+3*j:=by
 rw[exponent_last,show exponent m j (2:Fin 4)=m 2 from exponent_lower m j 2]

private theorem bound_degree{F:A E}(hne:F≠0)(i:Fin 3){v j b:ℕ}
  (hh:∀m∈F.support,v*m i+j≤b):v*F.degreeOf i+j≤b:=by
 obtain⟨m,hm,he⟩:=Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hne)
  (fun m=>m i)
 rw[MvPolynomial.degreeOf_eq_sup,he]
 exact hh m hm

theorem lifted_coeff_bounds{a w n:ℕ}{F:MvPolynomial (Fin 4) E}(hf:RawBounds a w n F)
  (j:ℕ)(hne:(lastEquiv F).coeff j≠0):
  ((lastEquiv F).coeff j).degreeOf 0+j≤a ∧
   ((lastEquiv F).coeff j).degreeOf 1+3*j≤w ∧
   2*((lastEquiv F).coeff j).degreeOf 2+3*j≤n:=by
 have hsup (m:Fin 3 →₀ ℕ) (hm:m∈((lastEquiv F).coeff j).support):=by
  have h₀:exponent m j∈F.support:=by
   simpa only[MvPolynomial.mem_support_iff,coeff_lastEquiv] using hm
  exact hf _ h₀
 refine⟨?_, ?_, ?_⟩
 · simpa only[one_mul] using bound_degree hne 0 (v:=1) (j:=j)
    (fun m hm=>by simpa only[one_mul] using (exponent_degree_bound m j).trans (hsup m hm).1)
 · simpa only[one_mul] using bound_degree hne 1 (v:=1) (j:=3*j)
    (fun m hm=>by simpa only[one_mul] using (exponent_index_bound m j).trans (hsup m hm).2.1)
 · exact bound_degree hne 2 (v:=2) (j:=3*j)
    (fun m hm=>(exponent_tail m j).symm ▸ (hsup m hm).2.2)

theorem lifted_last_bound{a w n:ℕ}{F:MvPolynomial (Fin 4) E}(hf:RawBounds a w n F):
  (lastEquiv F).natDegree≤n/3:=by
 rw[lastEquiv_natDegree,MvPolynomial.degreeOf_eq_sup]
 refine Finset.sup_le fun m hm=> ?_
 have hh:=(hf m hm).2.2
 omega

theorem roof_lift(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(h:Polynomial Φ)(l a w n:ℕ)
  (hl:h.natDegree≤l)(hh:∀t, ∃F,RawBounds a w n F∧φ F=h.coeff t):
  ∃P:Stack E,P.natDegree≤n/3∧CoeffBounds l a w n P ∧
   read (frontMap φ) (finalJet φ) P=h:=by
 choose raw hs he using hh
 refine⟨transpose (n/3) l raw,transpose_natDegree .., ?_,
  transpose_read φ (n/3) l raw h (fun t=>lifted_last_bound (hs t)) hl he⟩
 intro j t hjt
 obtain⟨hj,ht⟩:=transpose_nonzero (n/3) l raw hjt
 rw[transpose_coeff (n/3) l raw j t hj ht] at hjt ⊢
 exact⟨ht,lifted_coeff_bounds (hs t) j hjt⟩

def constantStack(H:MvPolynomial (Fin 4) E):Stack E:=
 (lastEquiv H).map Polynomial.C

theorem constantStack_natDegree(H:MvPolynomial (Fin 4) E):
  (constantStack H).natDegree=H.degreeOf 3:=by
 rw[constantStack,Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective,
  lastEquiv_natDegree]

@[simp] theorem constantStack_label_degree (H:MvPolynomial (Fin 4) E) (j:ℕ):
  ((constantStack H).coeff j).natDegree=0:=by
 simp[constantStack]

theorem constantStack_read(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ)(H:MvPolynomial (Fin 4) E):
  read (frontMap φ) (finalJet φ) (constantStack H)=Polynomial.C (φ H):=by
 rw[read,constantStack,Polynomial.eval₂_map]
 have he:(Polynomial.mapRingHom (frontMap φ)).comp Polynomial.C =
   Polynomial.C.comp (frontMap φ):=by
  apply RingHom.ext
  intro r
  simp only[RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C]
 rw[he, ←Polynomial.hom_eval₂,lift_read]

theorem constantStack_bounds{b w q:ℕ}{H:MvPolynomial (Fin 4) E}
  (hh:RawBounds b w q H):CoeffBounds 0 b w q (constantStack H):=by
 intro j t hne
 simp only[constantStack,Polynomial.coeff_map,Polynomial.coeff_C] at hne ⊢
 by_cases ht:t=0
 · subst t
   simp only[if_pos rfl] at hne ⊢
   exact⟨le_rfl,lifted_coeff_bounds hh j hne⟩
 · simp[ht] at hne

theorem front_low{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  (hc:∀x:E,algebraMap E Φ x∈F)(h₀:φ (MvPolynomial.X 0)∈F)
  (h₁:φ (MvPolynomial.X 1)∈F)(q:A E)(hq:MvPolynomial.degreeOf 2 q=0):
  frontMap φ q∈F:=by
 rw[q.as_sum,map_sum]
 refine F.sum_mem fun m hm=> ?_
 have hz:m 2=0:=Nat.eq_zero_of_le_zero (hq ▸ MvPolynomial.le_degreeOf_of_mem_support 2 hm)
 simp only[MvPolynomial.monomial_eq,map_mul,Finsupp.prod,map_prod,map_pow]
 refine F.mul_mem ?_ (F.prod_mem fun i _=> ?_)
 · simpa[frontMap] using hc (q.coeff m)
 fin_cases i
 · simpa[frontMap] using pow_mem h₀ (m 0)
 · simpa[frontMap] using pow_mem h₁ (m 1)
 · simpa[hz] using F.one_mem


end Aster71.Plane.Quad
end
