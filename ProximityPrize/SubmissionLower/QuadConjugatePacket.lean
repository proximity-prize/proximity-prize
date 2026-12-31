import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
noncomputable section
namespace Aster71.Plane.QuadTaylor
open MvPolynomial
section
variable{K:Type} [Field K]{s:K}{Y:Polynomial K}{P Q:Form K}
def flow(P Q T:Form K):=
 Q*pderiv 0 T+Q*X 2*pderiv 1 T+P*pderiv 2 T

theorem flow_apply(he:sample s Y Q*Y.derivative.derivative=sample s Y P)
  (T:Form K):sample s Y (flow P Q T)=sample s Y Q*(sample s Y T).derivative:=by
 have hX (i:Fin 4):
   sample s Y (flow P Q (X i))=sample s Y Q*(sample s Y (X i)).derivative:=by
  fin_cases i<;>simp[flow,point,pderiv_X,he]
 induction T using MvPolynomial.induction_on with
 | C a=>simp[flow]
 | add p q hp hq=>
  simp only[flow,map_add,map_mul,Polynomial.derivative_add] at hp hq ⊢
  linear_combination hp+hq
 | mul_X p i hp=>
  have hi:=hX i
  simp only[flow,pderiv_mul,map_add,map_mul,Polynomial.derivative_mul] at hp hi ⊢
  linear_combination sample s Y (X i)*hp+sample s Y p*hi

def jetNum(P Q:Form K):ℕ→Form K
 | 0=>X 1
 | n+1=>Q*flow P Q (jetNum P Q n)-C ((2*n:ℕ):K)*jetNum P Q n*flow P Q Q

private theorem differentiate(p f:Polynomial K)(m:ℕ):
  p*(p*(p^m*f).derivative) -
   Polynomial.C (m:K)*(p^m*f)*(p*p.derivative) =
   p^(m+2)*f.derivative:=by
 cases m with
 | zero=>simp;ring
 | succ m=>
  rw[Polynomial.derivative_mul,Polynomial.derivative_pow]
  simp only[Nat.succ_sub_one,pow_succ]
  ring

theorem jetNum_apply(he:sample s Y Q*Y.derivative.derivative=sample s Y P)
  (n:ℕ):sample s Y (jetNum P Q n) =
   sample s Y Q^(2*n)*((Polynomial.derivative)^[n] Y):=by
 induction n with
 | zero=>simp[jetNum,point]
 | succ n ih=>
  rw[jetNum,map_sub,map_mul,map_mul,map_mul,sample_C,flow_apply he,flow_apply he,
   ih,Nat.mul_succ,Function.iterate_succ_apply']
  exact differentiate _ _ _

private theorem degree_partial(i j:Fin 4)(T:Form K):
  degreeOf i (pderiv j T)≤degreeOf i T:=by
 conv_lhs=>rw[T.as_sum,map_sum]
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd=> ?_)
 rw[pderiv_monomial]
 by_cases h:T.coeff d*(d j:K)=0
 · simp[h]
 · rw[degreeOf_monomial_eq _ _ h,Finsupp.tsub_apply]
   exact(Nat.sub_le _ _).trans (monomial_le_degreeOf i hd)

theorem flow_degree{i:Fin 4}{d u:ℕ}(hP:degreeOf i P≤d)(hQ:degreeOf i Q≤d)
  (hu:degreeOf i (X 2:Form K)≤u)(T:Form K):
  degreeOf i (flow P Q T)≤degreeOf i T+d+u:=by
 unfold flow
 refine(degreeOf_add_le ..).trans (max_le ?_ ?_)
 · refine(degreeOf_add_le ..).trans (max_le ?_ ?_)
   · exact(degreeOf_mul_le ..).trans ((Nat.add_le_add hQ (degree_partial i 0 T)).trans (by omega))
   · refine(degreeOf_mul_le ..).trans ?_
     exact(Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add hQ hu))
      (degree_partial i 1 T)).trans (by omega)
 · exact(degreeOf_mul_le ..).trans ((Nat.add_le_add hP (degree_partial i 2 T)).trans (by omega))

theorem jetNum_degree{i:Fin 4}{d u v:ℕ}
  (hP:degreeOf i P≤d)(hQ:degreeOf i Q≤d)
  (hu:degreeOf i (X 2:Form K)≤u)(hv:degreeOf i (X 1:Form K)≤v)(n:ℕ):
  degreeOf i (jetNum P Q n)≤2*n*d+n*u+v:=by
 induction n with
 | zero=>simpa[jetNum] using hv
 | succ n ih=>
  rw[jetNum,Nat.mul_succ 2 n,Nat.add_mul (2*n) 2 d,Nat.succ_mul n u]
  refine(degreeOf_sub_le ..).trans (max_le ?_ ?_)
  · refine(degreeOf_mul_le ..).trans ?_
    have ht:=flow_degree hP hQ hu (jetNum P Q n)
    omega
  · refine(degreeOf_mul_le ..).trans ?_
    have ht:=flow_degree hP hQ hu Q
    have hz:=(degreeOf_C_mul_le (jetNum P Q n) i ((2*n:ℕ):K)).trans ih
    omega

def packet(P Q:Form K)(m j:ℕ):=Q^(2*(m-j))*jetNum P Q j

theorem packet_degree{i:Fin 4}{d u v m j:ℕ}
  (hP:degreeOf i P≤d)(hQ:degreeOf i Q≤d)
  (hu:degreeOf i (X 2:Form K)≤u)(hv:degreeOf i (X 1:Form K)≤v)
  (hj:j≤ m):degreeOf i (packet P Q m j)≤2*m*d+m*u+v:=by
 unfold packet
 refine(degreeOf_mul_le ..).trans ?_
 refine(Nat.add_le_add ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hQ))
  (jetNum_degree hP hQ hu hv j)).trans ?_
 have hh:=Nat.mul_le_mul_right u hj
 have hz:2*(m-j)*d+2*j*d=2*m*d:=by
  rw[←Nat.add_mul,←Nat.mul_add,Nat.sub_add_cancel hj]
 omega

theorem packet_apply{m j:ℕ}(he:sample s Y Q*Y.derivative.derivative=sample s Y P)
  (hj:j≤ m):sample s Y (packet P Q m j) =
   sample s Y Q^(2*m)*((Polynomial.derivative)^[j] Y):=by
 rw[packet,map_mul,map_pow,jetNum_apply he,←mul_assoc,←pow_add,←Nat.mul_add,Nat.sub_add_cancel hj]

end
section
variable{K:Type} [Field K]{s β a b c d:K}{Y:Polynomial K}{P Q:Form K}
def affine(a b:K):Pair K:=C a+C b*X 0

private theorem affine_le(a b:K)(i:Fin 2):
  degreeOf i (affine a b)≤degreeOf i (X 0:Pair K):=by
 refine(degreeOf_add_le ..).trans (max_le ?_ ?_)
 · simp
 · exact degreeOf_C_mul_le ..

def clear(β a b c d:K)(r:ℕ)(T:Form K):Pair K:=
 ∑e∈T.support,C (T.coeff e*β^e 0) *
  (affine a b)^e 1*(affine c d)^(r-e 1)*X 1^e 2*X 0^e 3

theorem clear_degree{r v l:ℕ}(hr:degreeOf 1 P≤r)
  (hv:degreeOf 2 P≤v)(hl:degreeOf 3 P≤l)(i:Fin 2):
  degreeOf i (clear β a b c d r P) ≤
   (r+l)*degreeOf i (X 0:Pair K)+v*degreeOf i (X 1:Pair K):=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun e he=> ?_)
 have hu:=(monomial_le_degreeOf 1 he).trans hr
 have hs:=(monomial_le_degreeOf 3 he).trans hl
 have hx:=(monomial_le_degreeOf 2 he).trans hv
 have ha:=(degreeOf_pow_le i (affine a b) (e 1)).trans
  (Nat.mul_le_mul_left _ (affine_le a b i))
 have hc:=(degreeOf_pow_le i (affine c d) (r-e 1)).trans
  (Nat.mul_le_mul_left _ (affine_le c d i))
 have hw:=Nat.add_le_add ((degreeOf_C_mul_le ((affine a b)^(e 1)) i
  (P.coeff e*β^e 0)).trans ha) hc
 have hu':=(degreeOf_mul_le ..).trans hw
 rw[←Nat.add_mul,Nat.add_sub_of_le hu] at hu'
 refine(degreeOf_mul_le ..).trans (le_trans (Nat.add_le_add
  ((degreeOf_mul_le ..).trans (Nat.add_le_add hu'
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_right _ hx))))
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_right _ hs))) ?_)
 rw[Nat.add_mul];omega

theorem clear_eval{r:ℕ}(hr:degreeOf 1 P≤r)(hβ:(c+d*s)*Y.eval β=a+b*s):
  eval ![s,Y.derivative.eval β] (clear β a b c d r P) =
   (c+d*s)^r*(sample s Y P).eval β:=by
 unfold clear
 conv_rhs=>rw[P.as_sum,map_sum,Polynomial.eval_finsetSum,Finset.mul_sum]
 rw[map_sum]
 refine Finset.sum_congr rfl fun e he=> ?_
 have hr':=(monomial_le_degreeOf 1 he).trans hr
 simp[affine,sample,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,point]
 rw[←hβ,mul_pow]
 have hp:(c+d*s)^e 1*(c+d*s)^(r-e 1)=(c+d*s)^r:=by
  rw[←pow_add,Nat.add_sub_of_le hr']
 rw[←hp]
 ring

theorem regular_packet(n:ℕ)(Λ:Finset K)(g:K→ Polynomial K)
  (P Q:Form K)(β a b c d:K)
  (hP:P.degreeOf 1≤85∧P.degreeOf 2≤30∧P.degreeOf 3≤359)
  (hQ:Q.degreeOf 1≤85∧Q.degreeOf 2≤30∧Q.degreeOf 3≤359)
  (he:∀z∈Λ,sample z (g z) Q*(g z).derivative.derivative=sample z (g z) P)
  (hβ:∀z∈Λ,(c+d*z)*(g z).eval β=a+b*z)
  (hden:∀z∈Λ,c+d*z≠0)
  (hr:∀z∈Λ,(sample z (g z) Q).eval β≠0):
  ∃W:Pair K, ∃R:ℕ→ Pair K,
   W.degreeOf 0≤2*n*444+1∧W.degreeOf 1≤n*61 ∧
   (∀j≤n,(R j).degreeOf 0≤2*n*444+1∧(R j).degreeOf 1≤n*61) ∧
   ∀z∈Λ,eval ![z,(g z).derivative.eval β] W≠0 ∧
    ∀j≤n,eval ![z,(g z).derivative.eval β] (R j) =
     eval ![z,(g z).derivative.eval β] W*(((Polynomial.derivative)^[j] (g z)).eval β):=by
 let R:=fun T:Form K=>clear β a b c d (2*n*85+1) T
 have width (T:Form K) (h₁:T.degreeOf 1≤2*n*85+1)
   (h₂:T.degreeOf 2≤2*n*30+n)(h₃:T.degreeOf 3≤2*n*359):
   (R T).degreeOf 0≤2*n*444+1∧(R T).degreeOf 1≤n*61:=by
  have h₄:=clear_degree (β:=β) (a:=a) (b:=b) (c:=c) (d:=d) h₁ h₂ h₃ 0
  have h₅:=clear_degree (β:=β) (a:=a) (b:=b) (c:=c) (d:=d) h₁ h₂ h₃ 1
  simp[degreeOf_X] at h₄ h₅
  unfold R;omega
 have hy:(Q^(2*n)).degreeOf 1≤2*n*85+1:=
  (degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ hQ.1).trans (by omega))
 have hw:=width _ hy
  ((degreeOf_pow_le ..).trans ((Nat.mul_le_mul_left _ hQ.2.1).trans (by omega)))
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hQ.2.2))
 have hj {j:ℕ} (h:j≤n):(packet P Q n j).degreeOf 1≤2*n*85+1:=by
  simpa using packet_degree hP.1 hQ.1 (u:=0) (v:=1) (by simp[degreeOf_X]) (by simp) h
 refine⟨R (Q^(2*n)),fun j=>R (packet P Q n j),hw.1,hw.2,fun j h=>width _ (hj h) ?_ ?_,?_⟩
 · simpa using packet_degree hP.2.1 hQ.2.1 (u:=1) (v:=0)
    (by simp) (by simp[degreeOf_X]) h
 · simpa using packet_degree hP.2.2 hQ.2.2 (u:=0) (v:=0)
    (by simp[degreeOf_X]) (by simp[degreeOf_X]) h
 intro z hz
 unfold R
 rw[clear_eval hy (hβ z hz),map_pow,Polynomial.eval_pow]
 refine⟨mul_ne_zero (pow_ne_zero _ (hden z hz)) (pow_ne_zero _ (hr z hz)),?_⟩
 intro j h
 rw[clear_eval (hj h) (hβ z hz),packet_apply (he z hz) h,
  Polynomial.eval_mul,Polynomial.eval_pow]
 exact(mul_assoc _ _ _).symm

end
end Aster71.Plane.QuadTaylor
end
set_option Elab.async false

noncomputable section
namespace Aster71.Plane.QuadTaylor
open MvPolynomial
variable{K:Type} [Field K]{s β a b c d:K}{yr₀:Polynomial K}{P Q:Form K}
private abbrev Triple(K:Type)[Field K]:=MvPolynomial (Fin 3) K

private def conjugateAffine(a b:K):Triple K:=C a+C b*X 0


private def conjugateClear(β a b c d:K)(r:ℕ)(T:Form K):Triple K:=
 ∑e∈T.support,C (T.coeff e*β^e 0) *
  conjugateAffine a b^e 1*conjugateAffine c d^(r-e 1)*X 2^e 2*X 1^e 3




end Aster71.Plane.QuadTaylor
end
