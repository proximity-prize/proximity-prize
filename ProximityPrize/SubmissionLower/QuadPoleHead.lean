import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Choose
import Mathlib.Algebra.MvPolynomial.Division
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Plane.QuadTaylor
open MvPolynomial
variable{K:Type} [Field K]
abbrev Form(K:Type) [Field K]:=MvPolynomial (Fin 4) K
abbrev Pair(K:Type) [Field K]:=MvPolynomial (Fin 2) K

def point(s:K)(Y:Polynomial K):Fin 4→ Polynomial K:=
 ![Polynomial.X,Y,Y.derivative,Polynomial.C s]

def sample(s:K)(Y:Polynomial K):Form K →+* Polynomial K:=
 MvPolynomial.eval₂Hom Polynomial.C (point s Y)

@[simp] theorem sample_X (s:K) (Y:Polynomial K) (i:Fin 4):
  sample s Y (X i)=point s Y i:=by rw[sample,eval₂Hom_X']
@[simp] theorem sample_C (s:K) (Y:Polynomial K) (a:K):
  sample s Y (C a)=Polynomial.C a:=by rw[sample,eval₂Hom_C]

end Aster71.Plane.QuadTaylor
end
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
noncomputable section
namespace Aster71.Plane.QuadTaylor.Fiber
open Finset MvPolynomial
open scoped Classical
variable{K:Type} [Field K]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
private theorem spaced{p r s:ℕ}(hp:r<p)(B:ℕ→ Polynomial K)
  (hb:∀j∈range (s+1),(B j).natDegree≤r)
  (j:ℕ)(hj:j∈range (s+1))(h:B j≠0):
  (∑l∈range (s+1),B l*px^(l*p))≠0:=by
 intro he
 apply h
 ext t
 by_cases ht:t≤r
 · have hh:=congrArg (fun P:Polynomial K=>P.coeff (t+j*p)) he
   rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem j hj,Polynomial.coeff_mul_X_pow] at hh
   · simpa using hh
   · intro l hl hl'
     rw[Polynomial.coeff_mul_X_pow']
     rcases lt_or_gt_of_ne hl' with h | h
     · have:=Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
       rw[Nat.succ_mul] at this
       rw[if_pos (by omega)]
       apply Polynomial.coeff_eq_zero_of_natDegree_lt
       have hw:=hb l hl
       omega
     · have:=Nat.mul_le_mul_right p (Nat.succ_le_of_lt h)
       rw[Nat.succ_mul] at this
       rw[if_neg (by omega)]
 · rw[Polynomial.coeff_zero]
   exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hb _ hj).trans_lt (lt_of_not_ge ht))

private theorem degree_spaced{p r s:ℕ}(B:ℕ→ Polynomial K)
  (hb:∀j∈range (s+1),(B j).natDegree≤r):
  (∑l∈range (s+1),B l*px^(l*p)).natDegree≤r+s*p:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi=> ?_
 refine(Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (hb _ hi) ?_)
 rw[Polynomial.natDegree_X_pow]
 exact Nat.mul_le_mul_right p (Nat.le_of_lt_succ (mem_range.mp hi))

private def line(i:Fin 4)(v:Fin 4→K):Form K →+* Polynomial K:=
 eval₂Hom Polynomial.C (fun j=>if i=j then Polynomial.X else Polynomial.C (v j))

private theorem line_deg(i:Fin 4)(v:Fin 4→K)(P:Form K):
  (line i v P).natDegree≤degreeOf i P:=by
 calc
  _=(∑e∈P.support,line i v (monomial e (P.coeff e))).natDegree:=by
   rw[←map_sum,←P.as_sum]
  _≤_:=by
   refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
   intro e he
   rw[line,eval₂Hom_monomial,Finsupp.prod]
   apply le_trans (Polynomial.natDegree_mul_le ..)
   rw[Polynomial.natDegree_C,zero_add]
   apply le_trans (Polynomial.natDegree_prod_le _ _)
   apply le_trans _ (monomial_le_degreeOf i he)
   calc
    _≤ ∑j∈e.support,(if i=j then e j else 0):=by
     refine Finset.sum_le_sum fun j _=> ?_
     apply le_trans Polynomial.natDegree_pow_le
     by_cases h:i=j<;>simp[h]
    _≤e i:=by simp[Finset.sum_ite_eq];split<;>simp

private theorem line_eval{i:Fin 4}{v w:Fin 4→K}
  (h:∀j,i≠j→v j=w j)(P:Form K):
  (line i v P).eval (w i)=eval w P:=by
 have he:(Polynomial.evalRingHom (w i)).comp (line i v)=eval w:=by
  apply RingHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a=>simp[line]
  | add p q hp hq=>rw[map_add,map_add,hp,hq]
  | mul_X p j hp=>
   rw[map_mul,map_mul,hp]
   by_cases hi:i=j
   · subst j;simp[line]
   · simp[line,hi,h j hi]
 exact DFunLike.congr_fun he P

private theorem sample_eval(s α:K)(y:Polynomial K)(P:Form K):
  (sample s y P).eval α=eval ![α,y.eval α,y.derivative.eval α,s] P:=by
 have he:(Polynomial.evalRingHom α).comp (sample s y) =
   eval ![α,y.eval α,y.derivative.eval α,s]:=by
  apply RingHom.ext
  intro p
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>rw[map_add,map_add,hp,hq]
  | mul_X p j hp=>
   rw[map_mul,map_mul,hp]
   fin_cases j<;>simp[point]
 exact DFunLike.congr_fun he P


private def block(R:Form K)(ξ:K)(N D:Polynomial K)(r j:ℕ):Polynomial K:=
 ∑e∈R.support,if e 3=j then
  pc (R.coeff e*ξ^(e 0))*N^(e 1)*D^(r-e 1) else 0

private theorem block_degree{R:Form K}{N D:Polynomial K}{r:ℕ}
  (hn:N.natDegree≤1)(hd:D.natDegree≤1)(hy:degreeOf 1 R≤r)
  (ξ:K)(j:ℕ):(block R ξ N D r j).natDegree≤r:=by
 unfold block
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he=> ?_
 split
 · have h:=(monomial_le_degreeOf 1 he).trans hy
   refine(Polynomial.natDegree_mul_le ..).trans ((Nat.add_le_add
    ((Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add le_rfl
     (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hn))))
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hd))).trans ?_)
   rw[Polynomial.natDegree_C]
   omega
 · simp

private theorem block_eval{R:Form K}{N D:Polynomial K}{r s:ℕ}{ξ x y v z:K}
  (hy:degreeOf 1 R≤r)(hv:degreeOf 2 R=0)(hs:degreeOf 3 R≤ s)
  (h:D.eval x*y=N.eval x):
  ∑j∈range (s+1),(block R ξ N D r j).eval x*z^j =
   D.eval x^r*eval ![ξ,y,v,z] R:=by
 conv_rhs=>rw[R.as_sum,map_sum,Finset.mul_sum]
 simp only[block,Polynomial.eval_finsetSum,Finset.sum_mul]
 rw[Finset.sum_comm]
 refine sum_congr rfl fun e he=> ?_
 have h₁:=(monomial_le_degreeOf 1 he).trans hy
 have h₂:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 he).trans hv.le)
 have h₃:=(monomial_le_degreeOf 3 he).trans hs
 rw[sum_eq_single_of_mem (e 3) (mem_range.mpr (Nat.lt_succ_of_le h₃))]
 · simp[eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four,h₂]
   rw[←h,mul_pow]
   have hp:D.eval x^e 1*D.eval x^(r-e 1)=D.eval x^r:=by
    rw[←pow_add,Nat.add_sub_of_le h₁]
   rw[←hp]
   ring
 · intro j hj hh
   simp[Ne.symm hh]

theorem count{p r s:ℕ}(hp:r<p)(Λ:Finset K)(R:Form K)(ξ:K)
  (N D:Polynomial K)(x y v:K→K)
  (hn:N.natDegree≤1)(hd:D.natDegree≤1)
  (hy:degreeOf 1 R≤r)(hv:degreeOf 2 R=0)(hs:degreeOf 3 R≤ s)
  (hxi:Set.InjOn x ↑Λ)(hyi:Set.InjOn y ↑Λ)
  (hx:∀z∈Λ,x z^p=z)
  (hm:∀z∈Λ,D.eval (x z)*y z=N.eval (x z))
  (hdn:∀z∈Λ,D.eval (x z)≠0)
  (he:∀z∈Λ,eval ![ξ,y z,v z,z] R=0)
  (hneq:∃a b c:K,eval ![ξ,a,b,c] R≠0):
  Λ.card≤r+s*p:=by
 let B:=block R ξ N D r
 have hB:∀j∈range (s+1),(B j).natDegree≤r:=
  fun j _=>block_degree hn hd hy ξ j
 let T:= ∑l∈range (s+1),B l*px^(l*p)
 by_cases hT:T=0
 · have hb (j:ℕ) (hj:j∈range (s+1)):B j=0:=by
    by_contra h
    exact spaced hp B hB j hj h hT
   obtain⟨a,b,c,ha⟩:=hneq
   let L:=line 1 ![ξ,a,b,c] R
   have hl:L≠0:=by
    intro hz
    apply ha
    rw[←line_eval (i:=1) (v:=![ξ,a,b,c]) (fun _ _=>rfl) R]
    change L.eval a=0
    rw[hz,Polynomial.eval_zero]
   rw[←card_image_of_injOn hyi]
   refine le_trans (Polynomial.card_le_degree_of_subset_roots (p:=L) ?_)
    (((line_deg ..).trans hy).trans (Nat.le_add_right ..))
   intro t ht
   obtain⟨z,hz,rfl⟩:=mem_image.mp ht
   apply(Polynomial.mem_roots hl).mpr
   change L.eval (![ξ,y z,b,c] 1)=0
   unfold L
   rw[line_eval (w:=![ξ,y z,b,c]) (fun j hj=>by fin_cases j<;>first | rfl | contradiction)]
   have h:=block_eval (ξ:=ξ) (v:=b) (z:=c) hy hv hs (hm z hz)
   have he₀: ∑j∈range (s+1),(B j).eval (x z)*c^j=0:=
    sum_eq_zero fun j hj=>by rw[hb _ hj,Polynomial.eval_zero,zero_mul]
   exact(mul_eq_zero.mp (h.symm.trans he₀)).resolve_left (pow_ne_zero r (hdn z hz))
 · rw[←card_image_of_injOn hxi]
   refine le_trans (Polynomial.card_le_degree_of_subset_roots (p:=T) ?_)
    (degree_spaced B hB)
   intro t ht
   obtain⟨z,hz,rfl⟩:=mem_image.mp ht
   apply(Polynomial.mem_roots hT).mpr
   change T.eval (x z)=0
   unfold T
   rw[Polynomial.eval_finsetSum]
   calc
    _= ∑j∈range (s+1),(B j).eval (x z)*z^j:=by
     refine sum_congr rfl fun j _=> ?_
     rw[Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Nat.mul_comm,pow_mul,hx z hz]
    _=_:=(block_eval (ξ:=ξ) (v:=v z) (z:=z) hy hv hs (hm z hz)).trans
     (by rw[he z hz,mul_zero])


end Aster71.Plane.QuadTaylor.Fiber
end
end
section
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
end
section
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor
open MvPolynomial
variable{K:Type} [Field K]
def path(z:K)(U V:Polynomial K):Form K →+* Polynomial K:=
 eval₂Hom Polynomial.C ![Polynomial.X,U,V,Polynomial.C z]

def narrow(e:ℕ)(F:Form K):Prop:=
 ∀x∈F.support,x 3≤359∧x 1+x 2≤30+e+x 0

end Aster71.Plane.QuadTaylor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Pole
open MvPolynomial Finset
variable{K:Type} [Field K]
set_option maxHeartbeats 1600000
def narrow(e:ℕ)(F:Form K):Prop:=
 ∀x∈F.support,x 3≤444∧x 1+x 2≤30+e+x 0

/-- A chart uses one denominator for all coefficients on the chosen labels. -/
structure Chart(K:Type) [Field K] where
 labels:Finset K
 slope:K→K
 den:Pair K
 d:ℕ
 sdeg:den.degreeOf 0≤444
 vdeg:den.degreeOf 1≤d

namespace Chart
variable{c:Chart K}{f g:K→K}
 {a b u v r q p n m i j:ℕ}{S:Finset K}

def pt(c:Chart K)(z:K):= ![z,c.slope z]

def Can(c:Chart K)(r a b:ℕ)(f:K→K):Prop:=
 ∃R:Pair K,R.degreeOf 0≤r*444+a∧R.degreeOf 1≤r*c.d+b ∧
  ∀z∈c.labels,eval (c.pt z) R=eval (c.pt z) c.den^r*f z

theorem Can.like(h:c.Can r a b f)(he:∀z∈c.labels,f z=g z):c.Can r a b g:=by
 obtain⟨R,hs,hv,hR⟩:=h
 exact⟨R,hs,hv,fun z hz=>by rw[←he z hz,hR z hz]⟩

theorem Can.raise(h:c.Can r a b f)(hr:r≤q)(ha:a≤u)(hb:b≤v):
  c.Can q u v f:=by
 obtain⟨R,hs,hv,hR⟩:=h
 refine⟨c.den^(q-r)*R,?_,?_,?_⟩
 · refine(degreeOf_mul_le ..).trans (le_trans (Nat.add_le_add
     ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ c.sdeg)) hs) ?_)
   rw[←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hr]
   omega
 · refine(degreeOf_mul_le ..).trans (le_trans (Nat.add_le_add
     ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ c.vdeg)) hv) ?_)
   rw[←Nat.add_assoc,←Nat.add_mul,Nat.sub_add_cancel hr]
   omega
 · intro z hz
   rw[map_mul,map_pow,hR z hz,←mul_assoc,←pow_add,Nat.sub_add_cancel hr]

theorem Can.prod(h:c.Can r a b f)(k:c.Can q u v g):
  c.Can (r+q) (a+u) (b+v) (fun z=>f z*g z):=by
 obtain⟨R,hs,hv,hR⟩:=h
 obtain⟨T,hs',hv',hT⟩:=k
 refine⟨R*T,(degreeOf_mul_le ..).trans ?_,(degreeOf_mul_le ..).trans ?_,?_⟩
 · rw[Nat.add_mul];omega
 · rw[Nat.add_mul];omega
 · intro z hz
   rw[map_mul,hR z hz,hT z hz,pow_add]
   ring

theorem Can.scale(h:c.Can r a b f)(t:K):c.Can r a b (fun z=>f z*t):=by
 obtain⟨R,hs,hv,hR⟩:=h
 refine⟨C t*R,(degreeOf_C_mul_le ..).trans hs,(degreeOf_C_mul_le ..).trans hv,?_⟩
 intro z hz
 rw[map_mul,eval_C,hR z hz]
 ring

theorem Can.sub(h:c.Can r a b f)(k:c.Can r a b g):
  c.Can r a b (fun z=>f z-g z):=by
 obtain⟨R,hs,hv,hR⟩:=h
 obtain⟨T,hs',hv',hT⟩:=k
 refine⟨R-T,(degreeOf_sub_le ..).trans (max_le hs hs'),
  (degreeOf_sub_le ..).trans (max_le hv hv'),?_⟩
 intro z hz
 rw[map_sub,hR z hz,hT z hz,mul_sub]

theorem can_zero(c:Chart K)(r a b:ℕ):c.Can r a b (fun _=>0):=
 ⟨0,by simp,by simp,by simp⟩

theorem can_sum{ι:Type}{t:Finset ι}{F:ι→K→K}
  (h:∀x∈t,c.Can r a b (F x)):
  c.Can r a b (fun z=> ∑x∈t,F x z):=by
 classical
 choose! R h₀ h₁ he using h
 refine⟨∑x∈t,R x,(degreeOf_sum_le ..).trans (Finset.sup_le h₀),
  (degreeOf_sum_le ..).trans (Finset.sup_le h₁),?_⟩
 intro z hz
 rw[map_sum,mul_sum]
 exact sum_congr rfl fun x hx=>he x hx z hz

def denom(i:ℕ):=2*i-1

def Series(c:Chart K)(n a b:ℕ)(F:K→ Polynomial K):Prop:=
 ∀i≤n,c.Can (denom i) a (i+b) (fun z=>(F z).coeff i)

variable{F G:K→ Polynomial K}

theorem Series.prod(h:c.Series n a b F)(k:c.Series n u v G):
  c.Series n (a+u) (b+v) (fun z=>F z*G z):=by
 intro i hi
 simp only[Polynomial.coeff_mul]
 refine can_sum (F:=fun (x:ℕ×ℕ) z=>(F z).coeff x.1*(G z).coeff x.2) ?_
 intro x hx
 have he:=Finset.mem_antidiagonal.mp hx
 exact((h x.1 (by omega)).prod (k x.2 (by omega))).raise
  (by unfold denom;omega) le_rfl (by omega)

theorem Series.const(h:c.Can 0 a b f):c.Series n a b (fun z=>Polynomial.C (f z)):=by
 rintro (_|i) _
 · simpa[denom] using h
 · simpa using can_zero c (denom (i+1)) a (i+1+b)

theorem Series.pow(h:c.Series n a b F)(q:ℕ):
  c.Series n (q*a) (q*b) (fun z=>F z^q):=by
 induction q with
 | zero=>
  have hh:c.Can 0 0 0 (fun _=>1):=⟨1,by simp,by simp,by simp⟩
  simpa using (Series.const (n:=n) hh)
 | succ q ih=>
  simpa only[pow_succ,Nat.succ_mul] using ih.prod h


theorem Series.shift(h:c.Series n a b F)(ha:a≤u)(hb:b≤v+q):
  c.Series n u v (fun z=>F z*Polynomial.X^q):=by
 intro i hi
 by_cases hq:q≤ i
 · simp only[Polynomial.coeff_mul_X_pow',if_pos hq]
   exact(h (i-q) (by omega)).raise (by unfold denom;omega) ha (by omega)
 · simp only[Polynomial.coeff_mul_X_pow',if_neg hq]
   exact can_zero ..

theorem Series.sum{ι:Type}{t:Finset ι}{R:ι→K→ Polynomial K}
  (h:∀x∈t,c.Series n a b (R x)):
  c.Series n a b (fun z=> ∑x∈t,R x z):=by
 intro i hi
 refine(can_sum (F:=fun x z=>(R x z).coeff i) (t:=t) (fun x hx=>h x hx i hi)).like ?_
 intro z hz
 rw[Polynomial.finsetSum_coeff]

theorem Series.path_eval{U V:K→ Polynomial K}{Q:Form K}{e:ℕ}
  (hU:c.Series n 0 1 U)(hV:c.Series n 0 1 V)
  (hd:c.d=30+e)(hQ:narrow e Q):
  c.Series n 444 c.d (fun z=>path z (U z) (V z) Q):=by
 have hlabel:c.Can 0 1 0 (fun z=>z):=
  ⟨X 0,by simp,by simp[degreeOf_X],by simp[pt]⟩
 have hC (a:K):c.Can 0 0 0 (fun _=>a):=⟨C a,by simp,by simp,by simp⟩
 rw[Q.as_sum]
 simp only[map_sum]
 refine Series.sum (R:=fun x z=>path z (U z) (V z) (monomial x (Q.coeff x))) ?_
 intro x hx
 obtain⟨hs,hv⟩:=hQ x hx
 have h:=((Series.const (n:=n) (hC (Q.coeff x))).prod
  (((hU.pow (x 1)).prod (hV.pow (x 2))).prod
   ((Series.const (n:=n) hlabel).pow (x 3))))
 convert h.shift (q:=x 0) (u:=444) (v:=c.d) (by omega) (by omega) using 1
 funext z
 simp only[path,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
 simp
<;>ring

theorem can_slope(c:Chart K):c.Can (denom 0) 0 (0+1) c.slope:=
 ⟨X 1,by simp[degreeOf_X],by simp,by simp[pt,denom]⟩

end Chart
namespace Chart
variable{c:Chart K}{f:K→K}{U V:K→ Polynomial K}{P Q:Form K}{e j n r b:ℕ}

/-- One division by the leading coefficient is paid for by increasing the exponent. -/
theorem Can.pivot(h:c.Can r 444 (b+c.d) (fun z=>eval (c.pt z) c.den*f z)):
  c.Can (r+1) 0 b f:=by
 obtain⟨R,hs,hv,hR⟩:=h
 refine⟨R,by rw[Nat.succ_mul];omega,by rw[Nat.succ_mul];omega,?_⟩
 intro z hz
 rw[hR z hz,pow_succ,mul_assoc]

theorem primitive(hV:c.Series n 0 1 V)
  (hu:∀z∈c.labels, ∀i≤n,(V z).coeff i=(U z).coeff i*((i:K)+1))
  (hc:∀i≤n,(i:K)+1≠0):c.Series n 0 1 U:=by
 intro i hi
 refine((hV i hi).scale (((i:K)+1)⁻¹)).like ?_
 intro z hz
 rw[hu z hz i hi,mul_inv_cancel_right₀ (hc i hi)]

theorem next_value(D A B:Polynomial K)(he:A*D.derivative=B)
  (hc:(j:K)+1≠0):
  (B.coeff j - ∑i∈range j,
   A.coeff (i+1)*D.derivative.coeff (j-(i+1)))*((j:K)+1)⁻¹ =
   A.coeff 0*D.coeff (j+1):=by
 rw[←he,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
  Finset.sum_range_succ',Nat.sub_zero,add_sub_cancel_left,Polynomial.coeff_derivative,
  ←mul_assoc,mul_inv_cancel_right₀ hc]

theorem derivative_series(hV:c.Series n 0 1 V)(hj:j<n):
  c.Can (denom (j+1)) 0 (j+1+1) (fun z=>(V z).derivative.coeff j):=by
 refine((hV (j+1) hj).scale ((j:K)+1)).like ?_
 intro z hz
 rw[Polynomial.coeff_derivative]

theorem solve_step
  (hV:c.Series j 0 1 V)(hU:c.Series j 0 1 U)(hd:c.d=30+e)
  (hP:narrow e P)(hQ:narrow e Q)
  (he:∀z∈c.labels,path z (U z) (V z) Q*(V z).derivative=path z (U z) (V z) P)
  (hw:∀z∈c.labels,eval (c.pt z) c.den=(path z (U z) (V z) Q).coeff 0)
  (hnz:(j:K)+1≠0):
  c.Can (denom (j+1)) 0 (j+1+1) (fun z=>(V z).coeff (j+1)):=by
 have hA:=Series.path_eval hU hV hd hQ
 have hB:=Series.path_eval hU hV hd hP
 let F:=fun i z=>(path z (U z) (V z) Q).coeff (i+1) *
  (V z).derivative.coeff (j-(i+1))
 have hf:∀i∈range j,c.Can (2*j) 444 (j+1+1+c.d) (F i):=by
  intro i hi
  have hi':=mem_range.mp hi
  exact((hA (i+1) hi').prod (derivative_series hV (j:=j-(i+1)) (by omega))).raise
   (by unfold denom;omega) (by omega) (by omega)
 have hb:=(hB j le_rfl).raise (q:=2*j) (u:=444) (v:=j+1+1+c.d)
  (by unfold denom;omega) le_rfl (by omega)
 rw[show denom (j+1)=2*j+1 by unfold denom;omega]
 apply Can.pivot
 refine((hb.sub (can_sum hf)).scale (((j:K)+1)⁻¹)).like ?_
 intro z hz
 rw[hw z hz]
 exact next_value _ _ _ (he z hz) hnz

theorem solve
  (hd:c.d=30+e)(hP:narrow e P)(hQ:narrow e Q)
  (he:∀z∈c.labels,path z (U z) (V z) Q*(V z).derivative=path z (U z) (V z) P)
  (hu:∀z∈c.labels, ∀i≤n,(V z).coeff i=(U z).coeff i*((i:K)+1))
  (hc:∀i≤n,(i:K)+1≠0)
  (hw:∀z∈c.labels,eval (c.pt z) c.den=(path z (U z) (V z) Q).coeff 0)
  (h₀:∀z∈c.labels,c.slope z=(V z).coeff 0):
  c.Series n 0 1 V:=by
 intro j hj
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  cases j with
  | zero=>exact(can_slope c).like h₀
  | succ j=>
   have hv:c.Series j 0 1 V:=fun i hi=>ih i (by omega) (by omega)
   have hU:c.Series j 0 1 U:=primitive hv (fun z hz i hi=>hu z hz i (by omega))
    (fun i hi=>hc i (by omega))
   exact solve_step hv hU hd hP hQ he hw (hc j (by omega))

theorem path_initial(z:K)(U V:Polynomial K)(Q:Form K)
  (hu:V.coeff 0=U.coeff 0):
  (path z U V Q).coeff 0=eval ![0,V.coeff 0,V.coeff 0,z] Q:=by
 induction Q using MvPolynomial.induction_on with
 | C x=>simp[path,eval₂Hom_C]
 | add x y hx hy=>rw[map_add,map_add,Polynomial.coeff_add,hx,hy]
 | mul_X x i hx=>
  rw[map_mul,Polynomial.mul_coeff_zero,hx,map_mul,eval_X,path,eval₂Hom_X']
  fin_cases i<;>simp[hu]

end Chart

theorem recurrence_packet(n e:ℕ)(Λ:Finset K)(U V:K→ Polynomial K)(P Q:Form K)
  (hfac:∀j≤n+1,(j.factorial:K)≠0)
  (hP:narrow e P)(hQ:narrow e Q)
  (he:∀z∈Λ,path z (U z) (V z) Q*(V z).derivative=path z (U z) (V z) P)
  (hu:∀z∈Λ, ∀j≤n,(V z).coeff j=(U z).coeff j*((j:K)+1))
  (hr:∀z∈Λ,eval ![0,(V z).coeff 0,(V z).coeff 0,z] Q≠0):
  ∃W:Pair K, ∃R:ℕ→ Pair K,
   W.degreeOf 0≤2*n*444∧W.degreeOf 1≤n*(61+2*e) ∧
   (∀j<n,(R j).degreeOf 0≤2*n*444∧(R j).degreeOf 1≤n*(61+2*e)) ∧
   ∀z∈Λ,eval ![z,(V z).coeff 0] W≠0 ∧
    ∀j<n,eval ![z,(V z).coeff 0] (R j) =
     eval ![z,(V z).coeff 0] W*(V z).coeff j:=by
 classical
 have hc (j:ℕ) (h:j≤n):(j:K)+1≠0:=by
  have ht:=hfac (j+1) (by omega)
  rw[Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ht
  exact left_ne_zero_of_mul ht
 let x:=fun z=>(V z).coeff 0
 let c₀:Chart K:=⟨Λ,x,1,30+e,by simp,by simp⟩
 have hv:c₀.Series 0 0 1 V:=by
  intro i hi
  obtain rfl:i=0:=by omega
  exact c₀.can_slope
 have hU:c₀.Series 0 0 1 U:=
  Chart.primitive hv (fun z hz j hj=>hu z hz j (by omega)) (fun j hj=>hc j (by omega))
 obtain⟨D,hD₀,hD₁,hD⟩:=Chart.Series.path_eval hU hv (e:=e) rfl hQ 0 le_rfl
 simp only[Chart.denom,Nat.mul_zero,Nat.zero_mul,Nat.zero_sub,Nat.zero_add,pow_zero,one_mul] at hD₀ hD₁ hD
 let c:Chart K:=⟨Λ,x,D,30+e,hD₀,hD₁⟩
 have hinit (z:K) (hz:z∈Λ):eval ![z,x z] D≠0:=by
  have hu₀:(V z).coeff 0=(U z).coeff 0:=by simpa using hu z hz 0 (Nat.zero_le _)
  exact ne_of_eq_of_ne ((hD z hz).trans (Chart.path_initial z (U z) (V z) Q hu₀)) (hr z hz)
 have hV:c.Series n 0 1 V:=
  Chart.solve (e:=e) rfl hP hQ he hu hc hD (fun _ _=>rfl)
 have hR:∀j<n,c.Can (2*n) 0 n (fun z=>(V z).coeff j):=by
  intro j hj
  exact(hV j hj.le).raise (by unfold Chart.denom;omega) le_rfl hj
 choose! R h₀ h₁ h₂ using hR
 have hd:2*n*c.d+n=n*(61+2*e):=by
  change 2*n*(30+e)+n=_
  ring
 refine⟨D^(2*n),R,(degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hD₀),?_,?_,?_⟩
 · rw[←hd]
   exact(degreeOf_pow_le ..).trans
    ((Nat.mul_le_mul_left _ hD₁).trans (Nat.le_add_right _ _))
 · intro j hj
   rw[←hd]
   exact⟨by simpa using h₀ j hj,h₁ j hj⟩
 intro z hz
 rw[map_pow]
 exact⟨pow_ne_zero _ (hinit z hz),fun j hj=>h₂ j hj z hz⟩

end Aster71.Plane.QuadTaylor.Pole
end
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Pole
open MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
private def lead(Q:Form k)(i:ℕ):Polynomial k:=
 ∑t∈Q.support,if t 0=0∧t 1=i then pc (Q.coeff t)*px^t 3 else 0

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
  (ht₀:t 0=0)(h₂:degreeOf 2 Q=0):lead Q (t 1)≠0:=by
 have hh:(lead Q (t 1)).coeff (t 3)=Q.coeff t:=by
  unfold lead
  rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem t ht]
  · simp[ht₀,Polynomial.coeff_C_mul_X_pow]
  intro u hu hu'
  split
  · next h=>
    have hs:t 3≠u 3:=by
     intro he
     have ht₂:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 ht).trans h₂.le)
     have hu₂:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 hu).trans h₂.le)
     apply hu'
     ext i
     fin_cases i
     · exact h.1.trans ht₀.symm
     · exact h.2
     · exact hu₂.trans ht₂.symm
     · exact he.symm
    rw[Polynomial.coeff_C_mul_X_pow,if_neg hs]
  · simp
 intro hz
 rw[hz,Polynomial.coeff_zero] at hh
 exact(mem_support_iff.mp ht) hh.symm

private theorem lead_eval{e:ℕ}{Q:Form k}(he:e≤2)(hQ:narrow e Q)
  (hdepth:∀i∈Q.support,i 1≤e+i 0)(h₂:degreeOf 2 Q=0)(x z:k):
  (lead Q 2).eval z*x^2+(lead Q 1).eval z*x+(lead Q 0).eval z =
   eval ![0,x,x,z] Q:=by
 conv_rhs=>rw[Q.as_sum,map_sum]
 simp only[lead,Polynomial.eval_finsetSum,Finset.sum_mul,←Finset.sum_add_distrib]
 refine sum_congr rfl fun t ht=> ?_
 have ht₂:=Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 2 ht).trans h₂.le)
 by_cases ht₀:t 0=0
 · have h:=hdepth _ ht
   have h₁:t 1=0∨t 1=1∨t 1=2:=by omega
   rcases h₁ with h₁|h₁|h₁ <;>
    simp[ht₀,h₁,ht₂,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four]<;>ring
 · simp[ht₀,ht₂,eval_monomial,Finsupp.prod_pow,Fin.prod_univ_four,zero_pow ht₀]

theorem quadratic{e:ℕ}{Q:Form k}(he:e≤2)(hQ:narrow e Q)
  (hdepth:∀i∈Q.support,i 1≤e+i 0)(h₂:degreeOf 2 Q=0)(h₀:¬ X 0∣Q):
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
 have hw:=hdepth _ ht
 have h₁:t 1=0∨t 1=1∨t 1=2:=by omega
 have hn:=lead_ne ht ht₀ h₂
 rcases h₁ with h|h|h<;>rw[h] at hn
 · exact Or.inr (Or.inr hn)
 · exact Or.inr (Or.inl hn)
 · exact Or.inl hn

end Aster71.Plane.QuadTaylor.Pole
end
end
