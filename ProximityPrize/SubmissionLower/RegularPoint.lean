import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace Aster71.Plane.RegularPoint
open Polynomial
variable{K ι:Type*} [Field K]
private def lowEval(β:K)(n:ℕ)(f:K[X])(ξ:K):K:=
 ∑j:Fin (n+1),(taylor β f).coeff j*(ξ-β)^j.val

private theorem eval_split(β ξ:K)(n:ℕ)(f:K[X]):
  f.eval ξ=lowEval β n f ξ+(ξ-β)^(n+1) *
   ((taylor β f) /ₘ (X:K[X])^(n+1)).eval (ξ-β):=by
 let T:=taylor β f
 let Q:K[X]:=X^(n+1)
 have hm:Q.Monic:=monic_X.pow _
 have hQ:Q.degree=(n+1:ℕ):=degree_X_pow _
 have hqr:=modByMonic_add_div T Q
 have hcoeff (j:Fin (n+1)):(T %ₘ Q).coeff j=T.coeff j:=by
  have h:=congrArg (fun p:K[X]=>p.coeff j) hqr
  simpa[Q,coeff_X_pow_mul',Nat.not_le.mpr j.isLt] using h
 have hlow:(T %ₘ Q).eval (ξ-β)=lowEval β n f ξ:=by
  rw[←sum_modByMonic_coeff (p:=T) hm (le_of_eq hQ)]
  simp[lowEval,eval_finsetSum,hcoeff,T]
 have h:=congrArg (eval (ξ-β)) hqr
 change (T %ₘ Q+Q*(T /ₘ Q)).eval (ξ-β)=T.eval (ξ-β) at h
 rw[eval_add,eval_mul,hlow] at h
 simpa[Q,T,taylor_eval_sub] using h.symm

private theorem quotient_degree(β:K)(n m:ℕ)(f:K[X])
  (hf:f.natDegree≤n+m):
  ((taylor β f) /ₘ (X:K[X])^(n+1)).degree<(m:ℕ):=by
 let T:=taylor β f
 let Q:K[X]:=X^(n+1)
 have hm:Q.Monic:=monic_X.pow _
 have hT:T.natDegree=f.natDegree:=natDegree_taylor f β
 change (T /ₘ Q).degree<(m:ℕ)
 rcases Nat.eq_zero_or_pos m with rfl | hmpos
 · have hq:T /ₘ Q=0:=(divByMonic_eq_zero_iff hm).2 (by
    have hlt:T.natDegree<n+1:=by omega
    rw[show Q.degree= ↑(n+1:ℕ) from degree_X_pow _]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt))
   simp[hq]
 by_cases hq:T /ₘ Q=0
 · simp[hq]
 rw[degree_eq_natDegree hq]
 simp only[Nat.cast_withBot,WithBot.coe_lt_coe,natDegree_divByMonic _ hm,hT]
 have:Q.natDegree=n+1:=natDegree_X_pow _
 omega

private theorem eval_interpolated[DecidableEq ι](β ξ:K)(n:ℕ)(S:Finset ι)
  (site:ι→K)(hinj:Set.InjOn site S)(hβ:∀i∈S,site i≠β)
  (f:K[X])(hf:f.natDegree≤n+S.card):
  f.eval ξ=lowEval β n f ξ+(ξ-β)^(n+1) *
   ∑i∈S,((f.eval (site i)-lowEval β n f (site i))/(site i-β)^(n+1)) *
    (Lagrange.basis S (fun i=>site i-β) i).eval (ξ-β):=by
 let R:=(taylor β f) /ₘ (X:K[X])^(n+1)
 let v:=fun i=>site i-β
 let r:=fun i=>(f.eval (site i)-lowEval β n f (site i))/v i^(n+1)
 have hv:Set.InjOn v S:=by
  intro i hi j hj he
  exact hinj hi hj (sub_left_inj.mp he)
 have hR:R=Lagrange.interpolate S v r:=by
  refine Lagrange.eq_interpolate_of_eval_eq r hv (quotient_degree β n S.card f hf) ?_
  intro i hi
  dsimp[r]
  apply(eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr (hβ i hi)))).2
  rw[mul_comm,eq_sub_iff_add_eq,add_comm]
  exact(eval_split β (site i) n f).symm
 have h:=eval_split β ξ n f
 change f.eval ξ=lowEval β n f ξ+(ξ-β)^(n+1)*R.eval (ξ-β) at h
 rw[h,hR,Lagrange.interpolate_apply]
 simp[eval_finsetSum,r,v]

private theorem eval_iterate(β:K)(f:K[X])(j:ℕ):
  ((derivative^[j]) f).eval β=(j.factorial:K)*(taylor β f).coeff j:=by
 rw[←factorial_smul_hasseDeriv]
 simp[LinearMap.smul_apply,eval_smul,nsmul_eq_mul,taylor_coeff]

open MvPolynomial in
private def lowNumerator(β:K)(n:ℕ)(P:ℕ→MvPolynomial (Fin 2) K)
  (ξ:K):MvPolynomial (Fin 2) K:=
 ∑j:Fin (n+1),MvPolynomial.C ((j.val.factorial:K)⁻¹*(ξ-β)^j.val)*P j

open MvPolynomial in
private theorem degree_lowNumerator(β ξ:K)(n:ℕ)
  (P:ℕ→MvPolynomial (Fin 2) K)(i:Fin 2)(b:ℕ)
  (hP:∀j≤n,(P j).degreeOf i≤b):
  (lowNumerator β n P ξ).degreeOf i≤b:=by
 unfold lowNumerator
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _=> ?_)
 exact(degreeOf_C_mul_le _ _ _).trans (hP j (Nat.le_of_lt_succ j.isLt))

open MvPolynomial in
private theorem eval_lowNumerator(β ξ:K)(n:ℕ)(f:K[X])
  (P:ℕ→MvPolynomial (Fin 2) K)(v:Fin 2→K)(w:K)
  (hfac:∀j≤n,(j.factorial:K)≠0)
  (hjet:∀j≤n,eval v (P j)=w*((derivative^[j]) f).eval β):
  eval v (lowNumerator β n P ξ)=w*lowEval β n f ξ:=by
 simp only[lowNumerator,lowEval,map_sum,map_mul,MvPolynomial.eval_C,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 have hj:j.val≤n:=Nat.le_of_lt_succ j.isLt
 rw[hjet _ hj,eval_iterate]
 calc
  _=((j.val.factorial:K)⁻¹*(j.val.factorial:K)) *
    (w*((taylor β f).coeff j*(ξ-β)^j.val)):=by ring
  _=_:=by rw[inv_mul_cancel₀ (hfac _ hj),one_mul]

open MvPolynomial in
theorem point_test(β:K)(n:ℕ)(S:Finset ι)(site value:ι→K)
  (hinj:Set.InjOn site S)(hβ:∀i∈S,site i≠β)
  (hfac:∀j≤n,(j.factorial:K)≠0)
  (W:MvPolynomial (Fin 2) K)(P:ℕ→MvPolynomial (Fin 2) K)
  (b:Fin 2→ℕ)(hW:∀i,W.degreeOf i≤b i)
  (hP:∀j≤n, ∀i,(P j).degreeOf i≤b i)
  (Γ:Finset K)(g:K→K[X])(x:K→K)
  (hdeg:∀z∈Γ,(g z).natDegree≤n+S.card)
  (hjet:∀z∈Γ, ∀j≤n,eval ![z,x z] (P j) =
   eval ![z,x z] W*((derivative^[j]) (g z)).eval β)
  (hhit:∀i∈S, ∀z∈Γ,(g z).eval (site i)=value i)
  (ξ r:K):
  ∃F:MvPolynomial (Fin 2) K,(∀i,F.degreeOf i≤b i) ∧
   ∀z∈Γ,eval ![z,x z] F=eval ![z,x z] W*((g z).eval ξ-r):=by
 classical
 let L:=lowNumerator β n P
 let c:=fun i:ι=>(Lagrange.basis S (fun i=>site i-β) i).eval (ξ-β)
 let D:=fun i:ι=>MvPolynomial.C (c i/(site i-β)^(n+1)) *
  (MvPolynomial.C (value i)*W-L (site i))
 refine⟨L ξ+MvPolynomial.C ((ξ-β)^(n+1))*(∑i∈S,D i)-MvPolynomial.C r*W, ?_, ?_⟩
 · intro i
   have hL u:(L u).degreeOf i≤b i:=
    degree_lowNumerator β u n P i (b i) fun j hj=>hP j hj i
   have hCW (a:K):(MvPolynomial.C a*W).degreeOf i≤b i:=
    (degreeOf_C_mul_le _ _ _).trans (hW i)
   have hD j:(D j).degreeOf i≤b i:=
    (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le _ _ _).trans
     (max_le (hCW _) (hL _)))
   refine(degreeOf_sub_le _ _ _).trans (max_le ?_ (hCW r))
   refine(degreeOf_add_le _ _ _).trans (max_le (hL ξ) ((degreeOf_C_mul_le _ _ _).trans ?_))
   exact(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _=>hD j)
 · intro z hz
   let w:=eval ![z,x z] W
   have hL u:eval ![z,x z] (L u)=w*lowEval β n (g z) u:=
    eval_lowNumerator β u n (g z) P _ w hfac (hjet z hz)
   have hi:=eval_interpolated β ξ n S site hinj hβ (g z) (hdeg z hz)
   change (g z).eval ξ=lowEval β n (g z) ξ+(ξ-β)^(n+1) *
    ∑i∈S,(((g z).eval (site i)-lowEval β n (g z) (site i))/(site i-β)^(n+1))*c i at hi
   have hsum:eval ![z,x z] (∑i∈S,D i)=w *
     ∑i∈S,(((g z).eval (site i)-lowEval β n (g z) (site i))/(site i-β)^(n+1))*c i:=by
    rw[map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hmem=> ?_
    simp only[D,map_mul,map_sub,MvPolynomial.eval_C,hL,hhit i hmem z hz]
    change c i/(site i-β)^(n+1)*(value i*w-w*lowEval β n (g z) (site i)) =
     w*(((value i-lowEval β n (g z) (site i))/(site i-β)^(n+1))*c i)
    simp only[div_eq_mul_inv]
    ring
   simp only[map_sub,map_add,map_mul,MvPolynomial.eval_C,hsum,hL]
   change w*lowEval β n (g z) ξ+(ξ-β)^(n+1)*(_:K)-r*w =
    w*((g z).eval ξ-r)
   rw[hi]
   ring

theorem factorial_ne_zero(p:ℕ)[CharP K p](hp:p.Prime){j:ℕ}(hj:j<p):
  (j.factorial:K)≠0:=by
 rw[Ne,CharP.cast_eq_zero_iff K p,hp.dvd_factorial]
 exact not_le.mpr hj

open MvPolynomial in
theorem point_tests(d:ℕ)(β:K)(Λ:Finset K)(I:Finset ι)
  (g:K→K[X])(x:K→K)(site value:ι→K)
  (hinj:Set.InjOn site I)(hβ:∀i∈I,site i≠β)
  (hfac:∀j≤d,(j.factorial:K)≠0)
  (hdeg:∀z∈Λ,(g z).natDegree≤d)
  (hpacket:∀n≤d, ∃W:MvPolynomial (Fin 2) K, ∃P:ℕ→MvPolynomial (Fin 2) K,
   W.degreeOf 0≤2*n*444+1∧W.degreeOf 1≤n*61 ∧
   (∀j≤n,(P j).degreeOf 0≤2*n*444+1∧(P j).degreeOf 1≤n*61) ∧
   ∀z∈Λ,eval ![z,x z] W≠0 ∧
    ∀j≤n,eval ![z,x z] (P j)=eval ![z,x z] W*((derivative^[j]) (g z)).eval β):
  ∀Γ⊆Λ,1<Γ.card→ ∀S⊆I,S.card≤d →
   (∀i∈S, ∀z∈Γ,(g z).eval (site i)=value i)→ ∀i∈I,
   ∃F:MvPolynomial (Fin 2) K,
    F.degreeOf 0≤2*(d-S.card)*444+1∧F.degreeOf 1≤(d-S.card)*61 ∧
    ∀z∈Γ,(g z).eval (site i)=value i↔eval ![z,x z] F=0:=by
 intro Γ hΓ _ S hS hcard hhit i _
 let n:=d-S.card
 have hnd:n≤d:=Nat.sub_le ..
 have hnS:n+S.card=d:=Nat.sub_add_cancel hcard
 let b:Fin 2→ℕ:= ![2*n*444+1,n*61]
 obtain⟨W,P,hW0,hW1,hP,he⟩:=hpacket n hnd
 have hW:∀i,W.degreeOf i≤b i:=by
  intro j
  fin_cases j
  · exact hW0
  · exact hW1
 have hPb:∀j≤n, ∀i,(P j).degreeOf i≤b i:=by
  intro j hj k
  fin_cases k
  · exact(hP j hj).1
  · exact(hP j hj).2
 have hf z (hz:z∈Γ):(g z).natDegree≤n+S.card:=hnS ▸ hdeg z (hΓ hz)
 obtain⟨F,hF,hFe⟩:=point_test β n S site value
  (hinj.mono fun _ hi=>hS hi) (fun q hq=>hβ q (hS hq))
  (fun j hj=>hfac j (hj.trans hnd)) W P b hW hPb Γ g x hf
  (fun z hz=>(he z (hΓ hz)).2) hhit (site i) (value i)
 refine⟨F,hF 0,hF 1,fun z hz=> ?_⟩
 simp[hFe z hz,(he z (hΓ hz)).1,sub_eq_zero]

end Aster71.Plane.RegularPoint
end
