import ProximityPrize.SubmissionLower.QuadPricing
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
namespace Aster71.Plane.QuadTaylor.Triple
open Polynomial
variable{K:Type}{ι:Type*} [Field K]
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
private def lowNumerator(β:K)(n:ℕ)(P:ℕ→MvPolynomial (Fin 3) K)
  (ξ:K):MvPolynomial (Fin 3) K:=
 ∑j:Fin (n+1),MvPolynomial.C ((j.val.factorial:K)⁻¹*(ξ-β)^j.val)*P j

open MvPolynomial in
private theorem degree_lowNumerator(β ξ:K)(n:ℕ)
  (P:ℕ→MvPolynomial (Fin 3) K)(i:Fin 3)(b:ℕ)
  (hP:∀j≤n,(P j).degreeOf i≤b):
  (lowNumerator β n P ξ).degreeOf i≤b:=by
 unfold lowNumerator
 refine(degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _=> ?_)
 exact(degreeOf_C_mul_le _ _ _).trans (hP j (Nat.le_of_lt_succ j.isLt))

open MvPolynomial in
private theorem eval_lowNumerator(β ξ:K)(n:ℕ)(f:K[X])
  (P:ℕ→MvPolynomial (Fin 3) K)(v:Fin 3→K)(w:K)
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
  (W:MvPolynomial (Fin 3) K)(P:ℕ→MvPolynomial (Fin 3) K)
  (b:Fin 3→ℕ)(hW:∀i,W.degreeOf i≤b i)
  (hP:∀j≤n, ∀i,(P j).degreeOf i≤b i)
  (Γ:Finset K)(g:K→K[X])(x v:K→K)
  (hdeg:∀z∈Γ,(g z).natDegree≤n+S.card)
  (hjet:∀z∈Γ, ∀j≤n,eval ![z,x z,v z] (P j) =
   eval ![z,x z,v z] W*((derivative^[j]) (g z)).eval β)
  (hhit:∀i∈S, ∀z∈Γ,(g z).eval (site i)=value i)
  (ξ r:K):
  ∃F:MvPolynomial (Fin 3) K,(∀i,F.degreeOf i≤b i) ∧
   ∀z∈Γ,eval ![z,x z,v z] F=eval ![z,x z,v z] W*((g z).eval ξ-r):=by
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
   let w:=eval ![z,x z,v z] W
   have hL u:eval ![z,x z,v z] (L u)=w*lowEval β n (g z) u:=
    eval_lowNumerator β u n (g z) P _ w hfac (hjet z hz)
   have hi:=eval_interpolated β ξ n S site hinj hβ (g z) (hdeg z hz)
   change (g z).eval ξ=lowEval β n (g z) ξ+(ξ-β)^(n+1) *
    ∑i∈S,(((g z).eval (site i)-lowEval β n (g z) (site i))/(site i-β)^(n+1))*c i at hi
   have hsum:eval ![z,x z,v z] (∑i∈S,D i)=w *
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
theorem point_tests(β:K)(Λ:Finset K)(I:Finset ι)
  (g:K→K[X])(x v:K→K)(site value:ι→K)
  (hinj:Set.InjOn site I)(hβ:∀i∈I,site i≠β)
  (hfac:∀j≤132162,(j.factorial:K)≠0)
  (hdeg:∀z∈Λ,(g z).natDegree≤132162)
  (hpacket:∀n≤132162, ∃W:MvPolynomial (Fin 3) K, ∃P:ℕ→MvPolynomial (Fin 3) K,
   W.degreeOf 0≤170*n+1∧W.degreeOf 1≤4*n∧W.degreeOf 2≤61*n ∧
   (∀j≤n,(P j).degreeOf 0≤170*n+1∧(P j).degreeOf 1≤4*n∧(P j).degreeOf 2≤61*n) ∧
   ∀z∈Λ,eval ![z,x z,v z] W≠0 ∧
    ∀j≤n,eval ![z,x z,v z] (P j)=eval ![z,x z,v z] W*((derivative^[j]) (g z)).eval β):
  Branch.Tests Λ I x v (fun i z=>(g z).eval (site i)=value i):=by
 intro Γ hΓ _ S hS hcard hhit i _ _
 let n:=132162-S.card
 have hnd:n≤132162:=Nat.sub_le ..
 have hnS:n+S.card=132162:=Nat.sub_add_cancel hcard
 let b:Fin 3→ℕ:= ![170*n+1,4*n,61*n]
 obtain⟨W,P,hW0,hW1,hW2,hP,he⟩:=hpacket n hnd
 have hW:∀i,W.degreeOf i≤b i:=by
  intro j
  fin_cases j
  · exact hW0
  · exact hW1
  · exact hW2
 have hPb:∀j≤n, ∀i,(P j).degreeOf i≤b i:=by
  intro j hj k
  fin_cases k
  · exact(hP j hj).1
  · exact(hP j hj).2.1
  · exact(hP j hj).2.2
 have hf z (hz:z∈Γ):(g z).natDegree≤n+S.card:=hnS ▸ hdeg z (hΓ hz)
 obtain⟨F,hF,hFe⟩:=point_test β n S site value
  (hinj.mono fun _ hi=>hS hi) (fun q hq=>hβ q (hS hq))
  (fun j hj=>hfac j (hj.trans hnd)) W P b hW hPb Γ g x v hf
  (fun z hz=>(he z (hΓ hz)).2) hhit (site i) (value i)
 refine⟨F,hF 0,hF 1,hF 2,fun z hz=> ?_⟩
 simp[hFe z hz,(he z (hΓ hz)).1,sub_eq_zero]

open Finset
open scoped Classical
/-- At common hits the difference of the two messages vanishes. -/
private theorem common_hits{Λ:Finset K}{I:Finset ι}{g:K→ Polynomial K}
  {site:ι→K}(value:ι→K)
  (hinj:Set.InjOn site ↑I)(hg:Set.InjOn g ↑Λ)
  (hdeg:∀z∈Λ,(g z).natDegree≤132162)
  (z:K)(hz:z∈Λ)(w:K)(hw:w∈Λ)(h:z≠w):
  (I.filter fun i=>(g z).eval (site i)=value i ∧
   (g w).eval (site i)=value i).card≤132162:=by
 have hn:g z-g w≠0:=sub_ne_zero.mpr (fun he=>h (hg hz hw he))
 let S:=I.filter fun i=>(g z).eval (site i)=value i∧(g w).eval (site i)=value i
 have hsub:S⊆I:=filter_subset _ _
 have hi:Set.InjOn site ↑S:=hinj.mono fun _ hi=>hsub hi
 change S.card≤_
 rw[←card_image_of_injOn hi]
 apply le_trans _ ((natDegree_sub_le (g z) (g w)).trans (max_le (hdeg z hz) (hdeg w hw)))
 apply Polynomial.card_le_degree_of_subset_roots
 intro t ht
 obtain⟨i,hi,rfl⟩:=mem_image.mp ht
 obtain⟨_,h₁,h₂⟩:=mem_filter.mp hi
 rw[mem_roots hn,IsRoot.def,eval_sub,h₁,h₂,sub_self]

open MvPolynomial in
theorem project_packet(p:ℕ)[CharP K p][NeZero (2:K)](hp:p.Prime)(hp':132162<p)
  (Λ:Finset K)(I:Finset ι)(g:K→K[X])(x v:K→K)(site value:ι→K)(β:K)
  (A B C:Pair K)
  (hdA:A.degreeOf 0≤444∧A.degreeOf 1=0)
  (hdB:B.degreeOf 0≤444∧B.degreeOf 1=0)
  (hdC:C.degreeOf 0≤444∧C.degreeOf 1=0)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>(g z).eval (site i)=value i).card)
  (hinj:Set.InjOn site ↑I)(hsite:∀i∈I,site i≠β)
  (hg:Set.InjOn g ↑Λ)(hdeg:∀z∈Λ,(g z).natDegree≤132162)
  (hAA:∀z∈Λ,eval ![z,x z] A≠0)
  (hEq:∀z∈Λ,eval ![z,x z] A*v z^2+eval ![z,x z] B*v z+eval ![z,x z] C=0)
  (hpacket:∀n≤132162, ∃W:MvPolynomial (Fin 3) K, ∃P:ℕ→MvPolynomial (Fin 3) K,
   W.degreeOf 0≤170*n+1∧W.degreeOf 1≤4*n∧W.degreeOf 2≤61*n ∧
   (∀j≤n,(P j).degreeOf 0≤170*n+1∧(P j).degreeOf 1≤4*n∧(P j).degreeOf 2≤61*n) ∧
   ∀z∈Λ,eval ![z,x z,v z] W≠0 ∧
    ∀j≤n,eval ![z,x z,v z] (P j)=eval ![z,x z,v z] W*((derivative^[j]) (g z)).eval β):
  Λ.card≤34500000000000888:=by
 have hfac (j:ℕ) (hj:j≤132162):(j.factorial:K)≠0:=
  factorial_ne_zero p hp (hj.trans_lt hp')
 exact Branch.project Λ I x v (fun i z=>(g z).eval (site i)=value i) A B C
  hdA hdB hdC hN hA (common_hits value hinj hg hdeg) hAA hEq
  (point_tests β Λ I g x v site value hinj hsite hfac hdeg hpacket)

open MvPolynomial in
theorem project_any(p:ℕ)[CharP K p][NeZero (2:K)](hp:p.Prime)(hp':132162<p)
  (Λ:Finset K)(I:Finset ι)(g:K→K[X])(x v:K→K)(site value:ι→K)(β:K)
  (A B C:Pair K)
  (hdA:A.degreeOf 0≤444∧A.degreeOf 1=0)
  (hdB:B.degreeOf 0≤444∧B.degreeOf 1=0)
  (hdC:C.degreeOf 0≤444∧C.degreeOf 1=0)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>(g z).eval (site i)=value i).card)
  (hinj:Set.InjOn site ↑I)(hsite:∀i∈I,site i≠β)
  (hg:Set.InjOn g ↑Λ)(hdeg:∀z∈Λ,(g z).natDegree≤132162)
  (hne:A≠0∨B≠0∨C≠0)
  (hEq:∀z∈Λ,eval ![z,x z] A*v z^2+eval ![z,x z] B*v z+eval ![z,x z] C=0)
  (hpacket:∀n≤132162, ∃W:MvPolynomial (Fin 3) K, ∃P:ℕ→MvPolynomial (Fin 3) K,
   W.degreeOf 0≤170*n+1∧W.degreeOf 1≤4*n∧W.degreeOf 2≤61*n ∧
   (∀j≤n,(P j).degreeOf 0≤170*n+1∧(P j).degreeOf 1≤4*n∧(P j).degreeOf 2≤61*n) ∧
   ∀z∈Λ,eval ![z,x z,v z] W≠0 ∧
    ∀j≤n,eval ![z,x z,v z] (P j)=eval ![z,x z,v z] W*((derivative^[j]) (g z)).eval β):
  Λ.card≤34500000000001332:=by
 have pass (D E F:Pair K)
   (hdD:D.degreeOf 0≤444∧D.degreeOf 1=0)
   (hdE:E.degreeOf 0≤444∧E.degreeOf 1=0)
   (hdF:F.degreeOf 0≤444∧F.degreeOf 1=0)
   (hn:D≠0)
   (he:∀z∈Λ,eval ![z,x z] D*v z^2+eval ![z,x z] E*v z+eval ![z,x z] F=0):
   Λ.card≤34500000000001332:=by
  let S:=Λ.filter fun z=>eval ![z,x z] D=0
  let U:=Λ.filter fun z=> ¬eval ![z,x z] D=0
  have hs:S.card≤444:=
   (Branch.zero_count S x hn hdD.2 (fun z hz=>(mem_filter.mp hz).2)).trans hdD.1
  have hu:U⊆Λ:=filter_subset ..
  have ht:S.card+U.card=Λ.card:=card_filter_add_card_filter_not ..
  have hb:U.card≤34500000000000888:=by
   refine project_packet p hp hp' U I g x v site value β D E F hdD hdE hdF hN
    (fun z hz=>hA z (hu hz)) hinj hsite (hg.mono (fun _ hz=>hu hz))
    (fun z hz=>hdeg z (hu hz)) (fun _ hz=>(mem_filter.mp hz).2)
    (fun z hz=>he z (hu hz)) ?_
   intro n hn
   obtain⟨W,R,h₀,h₁,h₂,hR,h⟩:=hpacket n hn
   exact⟨W,R,h₀,h₁,h₂,hR,fun z hz=>h z (hu hz)⟩
  omega
 by_cases h₀:A=0
 · subst A
   by_cases h₁:B=0
   · subst B
     have hn:C≠0:=by simpa using hne
     refine le_trans (Branch.zero_count Λ x hn hdC.2 ?_) (hdC.1.trans (by decide))
     intro z hz
     simpa using hEq z hz
   · refine pass B C 0 hdB hdC (by simp) h₁ ?_
     intro z hz
     have h:eval ![z,x z] B*v z+eval ![z,x z] C=0:=by
      simpa using hEq z hz
     rw[map_zero]
     linear_combination v z*h
 · exact pass A B C hdA hdB hdC h₀ hEq

end Aster71.Plane.QuadTaylor.Triple
end
