import ProximityPrize.SubmissionLower.Bivariate
import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Order
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Koala29.Polar
open MvPolynomial Finset
open scoped Classical
variable{K:Type} [Field K]{p:ℕ}
variable{P:MvPolynomial (Fin 4) K}{a b c d β z x v y s:K}
local notation "U" => (MvPolynomial.X (0:Fin 2) : MvPolynomial (Fin 2) K)
local notation "V" => (MvPolynomial.X (1:Fin 2) : MvPolynomial (Fin 2) K)
local notation "con" => (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4600
def node(a b:K):MvPolynomial (Fin 2) K:=con a+con b*U

def clear(p:ℕ)(a b c d β:K)(P:MvPolynomial (Fin 4) K)
  (L:MvPolynomial (Fin 2) K):MvPolynomial (Fin 2) K:=
 ∑m∈P.support,
  con ((P.coeff m*β^(m 0))^p)*node a b^(m 1) *
  node c d^(85-m 1)*V^(m 2)*L^(m 3)

private theorem edge(i:Fin 2)(a b:K):degreeOf i (node a b)≤degreeOf i U:=by
 unfold node
 refine(degreeOf_add_le ..).trans (max_le ?_ ((degreeOf_mul_le ..).trans ?_))<;>simp

private theorem clear_deg(p:ℕ)(a b c d β:K)
  (h1:degreeOf 1 P≤85)(h2:degreeOf 2 P≤30)(h3:degreeOf 3 P≤359)
  (L:MvPolynomial (Fin 2) K)(i:Fin 2):degreeOf i (clear p a b c d β P L) ≤
   85*degreeOf i U+30*degreeOf i V+359*degreeOf i L:=by
 unfold clear
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun m hm=> ?_)
 have hb:=(le_degreeOf_of_mem_support 1 hm).trans h1
 have hc:=(le_degreeOf_of_mem_support 2 hm).trans h2
 have hd:=(le_degreeOf_of_mem_support 3 hm).trans h3
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ ((degreeOf_pow_le ..).trans
  (Nat.mul_le_mul_right _ hd)))
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ ((degreeOf_pow_le ..).trans
  (Nat.mul_le_mul_right _ hc)))
 apply(degreeOf_mul_le ..).trans
 conv_rhs=>lhs;rw[←Nat.add_sub_of_le hb]
 rw[Nat.add_mul]
 refine Nat.add_le_add ((degreeOf_mul_le ..).trans ?_) ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (edge ..)))
 rw[degreeOf_C,zero_add]
 exact(degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (edge ..))

private theorem clear_eval[Fact p.Prime][CharP K p]
  (h1:degreeOf 1 P≤85)(hy:(c+d*z)*y^p=a+b*z)(hv:v^p=x)
  {L:MvPolynomial (Fin 2) K}(hL:eval ![z,x] L=s^p):
  eval ![z,x] (clear p a b c d β P L) =
   (c+d*z)^85*(eval ![β,y,v,s] P)^p:=by
 rw[←frobenius_def p (eval ![β,y,v,s] P),show eval ![β,y,v,s] P =
  eval ![β,y,v,s] (∑m∈P.support,monomial m (P.coeff m)) from
  congrArg (eval ![β,y,v,s]) P.as_sum,map_sum,map_sum,Finset.mul_sum]
 unfold clear
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro m hm
 have h:=(le_degreeOf_of_mem_support 1 hm).trans h1
 rw[eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
 simp only[node,map_mul,map_add,eval_X,eval_C,map_pow,Matrix.cons_val_zero,
  Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,hL,frobenius_def,hv]
 rw[←hy,mul_pow,mul_pow]
 have ee:(c+d*z)^(m 1)*(c+d*z)^(85-m 1)=(c+d*z)^85:=by
  rw[←pow_add,Nat.add_sub_of_le h]
 conv_rhs=>lhs;rw[←ee]
 rw[pow_right_comm β _ p,show Matrix.vecHead (Matrix.vecTail ![y,v,s])=v from rfl,
  show Matrix.vecHead (Matrix.vecTail (Matrix.vecTail ![y,v,s]))=s from rfl,hv]
 ring


private theorem witness[Infinite K]{B:Polynomial K}(hB:B≠0)
  (h:∃t:K,eval ![β,y,v,t] P≠0):
  ∃t:K,B.eval t≠0∧eval ![β,y,v,t] P≠0:=by
 let H:Polynomial K:= ∑m∈P.support,
  Polynomial.C (P.coeff m*(β^(m 0)*y^(m 1)*v^(m 2)))*Polynomial.X^(m 3)
 have ev (t:K):H.eval t=eval ![β,y,v,t] P:=by
  rw[P.as_sum,map_sum]
  unfold H
  rw[Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  rw[eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four,
   Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_assoc]
  rfl
 by_contra! hn
 have he:B*H=0:=by
  apply Polynomial.funext
  intro t
  rw[Polynomial.eval_mul,Polynomial.eval_zero,ev]
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hn t))
 obtain⟨t,h⟩:=h
 exact h (by rw[←ev,(mul_eq_zero.mp he).resolve_left hB,Polynomial.eval_zero])


end Koala29.Polar
end
set_option maxHeartbeats 265000
set_option maxRecDepth 2250

noncomputable section
namespace Koala29.Polar
open MvPolynomial Finset
open scoped Classical
variable{K:Type} [Field K]
variable{P:MvPolynomial (Fin 4) K}{a b c d β z x v y s:K}
def freeze(β t:K):MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 2) K:=
 eval₂Hom C ![C β,X 0,X 1,C t]

@[simp] theorem freeze_eval (β t y v:K) (P:MvPolynomial (Fin 4) K):
  eval ![y,v] (freeze β t P)=eval ![β,y,v,t] P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp[freeze]
 | add P Q hP hQ=>rw[map_add,map_add,map_add,hP,hQ]
 | mul_X P i hP=>
  rw[map_mul,map_mul,map_mul,hP]
  fin_cases i<;>simp[freeze]

theorem freeze_degree(β t:K)(P:MvPolynomial (Fin 4) K)(i:Fin 2):
  degreeOf i (freeze β t P)≤degreeOf 1 P*degreeOf i (X 0:MvPolynomial (Fin 2) K) +
   degreeOf 2 P*degreeOf i (X 1:MvPolynomial (Fin 2) K):=by
 conv_lhs=>rw[P.as_sum,map_sum]
 apply(degreeOf_sum_le ..).trans
 refine Finset.sup_le fun m hm=> ?_
 unfold freeze
 rw[eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
 change degreeOf i (C _*(C β^m 0*X 0^m 1*X 1^m 2*C t^m 3))≤_
 refine(degreeOf_C_mul_le ..).trans ((degreeOf_mul_le ..).trans ?_)
 rw[←map_pow,←map_pow,degreeOf_C,Nat.add_zero]
 exact(degreeOf_mul_le ..).trans (Nat.add_le_add
  ((degreeOf_C_mul_le ..).trans ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_right _ (le_degreeOf_of_mem_support 1 hm))))
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_right _ (le_degreeOf_of_mem_support 2 hm))))





end Koala29.Polar
end

set_option maxHeartbeats 1200000

noncomputable section
namespace Koala29.Polar
open MvPolynomial Finset
open scoped Classical
variable{K:Type} [Field K]
variable{F G:MvPolynomial (Fin 2) K}{Γ:Finset K}{x y:K→K}
theorem zero_slope[Infinite K](hF:F≠0)(h0:degreeOf 1 F=0)
  (hsol:∀z∈Γ,eval ![z,x z] F=0):Γ.card≤degreeOf 0 F:=by
 let L:= ∑m∈F.support,Polynomial.C (F.coeff m)*Polynomial.X^m 0
 have he (u:Fin 2→K):L.eval (u 0)=eval u F:=by
  conv_rhs=>rw[F.as_sum,map_sum]
  unfold L
  rw[Polynomial.eval_finsetSum]
  refine sum_congr rfl fun m hm=> ?_
  have hh:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans_eq h0)
  rw[eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,hh,
   pow_zero,mul_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
 have hn:L≠0:=by
  intro h
  apply hF
  apply MvPolynomial.funext
  intro u
  rw[←he,h,Polynomial.eval_zero,map_zero]
 have hl:Γ.card≤L.natDegree:=by
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  exact(Polynomial.mem_roots hn).mpr ((he ![z,x z]).trans (hsol z hz))
 refine hl.trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm=> ?_)
 exact(Polynomial.natDegree_C_mul_X_pow_le ..).trans (le_degreeOf_of_mem_support 0 hm)

variable[CharP K 2130706433]

private theorem small_cast_ne_zero{m:ℕ}(hm:0< m)(hn:m<2130706433):(m:K)≠0:=by
 intro h
 exact(Nat.not_le.mpr hn) (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff K 2130706433 m).mp h))
private theorem derivative_not_dvd(R:MvPolynomial (Fin 2) K)(hr:0<R.degreeOf 1)
  (hp:R.degreeOf 1<2130706433):¬R∣pderiv 1 R:=by
 have hR:R≠0:=by rintro rfl;simp at hr
 have hlt:(pderiv 1 R).degreeOf 1<R.degreeOf 1:=(degreeOf_lt_iff hr).2 <| by
  intro m hm
  have hc:=mem_support_iff.mp hm
  rw[coeff_pderiv] at hc
  have hs:m+Finsupp.single 1 1∈R.support:=mem_support_iff.mpr <| fun z=>hc (by simp[z])
  have hd:=le_degreeOf_of_mem_support 1 hs
  simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hd
  omega
 have hD:pderiv 1 R≠0:=by
  obtain⟨m,hm,he⟩:=Finset.exists_mem_eq_sup R.support (support_nonempty.mpr hR) (fun m=>m 1)
  rw[←degreeOf_eq_sup] at he
  let x:Fin 2 →₀ ℕ:=m-Finsupp.single 1 1
  have hx:x+Finsupp.single 1 1=m:=tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hx₁:x 1+1=m 1:=by
   simpa only[Finsupp.add_apply,Finsupp.single_eq_same] using congrArg (fun t:Fin 2 →₀ ℕ=>t 1) hx
  have hn:(m 1:K)≠0:=small_cast_ne_zero (by omega) (by omega)
  intro hz
  have hc:(pderiv 1 R).coeff x≠0:=by
   rw[coeff_pderiv,hx,show(x 1:K)+1=(m 1:K) by rw[←Nat.cast_succ];exact congrArg (fun n:ℕ=>(n:K)) hx₁]
   exact mul_ne_zero (mem_support_iff.mp hm) hn
  exact hc (by simp[hz])
 rintro ⟨S,h⟩
 have hS:S≠0:=fun hz=>hD (by simp[h,hz])
 rw[h,degreeOf_mul_eq hR hS] at hlt
 omega

theorem divides_twice(hg:Irreducible G)(hdeg:0<degreeOf 1 G)
  (hmax:degreeOf 1 G<2130706433)(hv:G∣F)(hd:G∣pderiv 1 F):G^2∣F:=by
 obtain⟨Q,rfl⟩:=hv
 rw[pderiv_mul] at hd
 have h:G∣pderiv 1 G*Q:=by
  exact(dvd_add_left (dvd_mul_right G _)).mp hd
 rw[pow_two]
 exact mul_dvd_mul_left _ (((irreducible_iff_prime.mp hg).dvd_mul.mp h).resolve_left
  (derivative_not_dvd G hdeg hmax))

theorem degree_partial{n:ℕ}(i j:Fin n)(T:MvPolynomial (Fin n) K):
  degreeOf i (pderiv j T)≤degreeOf i T:=by
 conv_lhs=>rw[T.as_sum,map_sum]
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 rw[pderiv_monomial]
 by_cases h:T.coeff d*(d j:K)=0
 · simp[h]
 · rw[degreeOf_monomial_eq _ _ h,Finsupp.tsub_apply]
   exact(Nat.sub_le _ _).trans (le_degreeOf_of_mem_support i hd)

private def cut(Γ:Finset K)(x:K→K)(G:MvPolynomial (Fin 2) K):=
 Γ.filter fun z=>eval ![z,x z] G=0

def Common(H:K→MvPolynomial (Fin 2) K)(z v:K):Prop:=
 ∃G:MvPolynomial (Fin 2) K,Irreducible G∧0<degreeOf 1 G ∧
  eval ![z,v] G=0∧ ∀t,G^2∣H t





end Koala29.Polar
end

set_option maxHeartbeats 1200000

noncomputable section
namespace Koala29.Polar
open MvPolynomial Finset Aster71.Plane.QuadTaylor
open scoped Classical
variable{K:Type} [Field K]
variable{P Q:Form K}{s ξ:K}{Y:Polynomial K}
def focus(ξ s:K)(Y:Polynomial K):Fin 4→K:=
 ![ξ,Y.eval ξ,Y.derivative.eval ξ,s]

theorem sample_eval(ξ s:K)(Y:Polynomial K)(P:Form K):
  (sample s Y P).eval ξ=eval (focus ξ s Y) P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp
 | add P Q hp hq=>rw[map_add,map_add,Polynomial.eval_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,Polynomial.eval_mul,hp]
  fin_cases i<;>simp[point,focus]




end Koala29.Polar
end

set_option maxHeartbeats 1200000

noncomputable section
namespace Koala29.Polar
open MvPolynomial Finset Aster71.Plane.QuadTaylor
open scoped Classical
variable{K:Type} [Field K][Infinite K][CharP K 2130706433]
variable{P Q:Form K}{s ξ:K}{Y:Polynomial K}
variable{Γ:Finset K}{g:K→ Polynomial K}
end Koala29.Polar
end
