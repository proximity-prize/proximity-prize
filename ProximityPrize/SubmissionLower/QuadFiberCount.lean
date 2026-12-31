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
set_option linter.all false

set_option Elab.async false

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
