import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import ProximityPrize.SubmissionLower.QuadPoleHead
import ProximityPrize.SubmissionLower.RegularPoint
import ProximityPrize.SubmissionLower.Bivariate
import Mathlib.Algebra.Polynomial.Div
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 950000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Pole
section
open Finset MvPolynomial
open scoped Classical
variable{K:Type} [Field K]{ι:Type*}
variable{Λ Γ:Finset K}{I:Finset ι}{hit:ι→K→ Prop}{x:K→K}
private theorem sum_card_indicator{α:Type*}(P:α→ Prop)(A:Finset α):
   (A.filter P).card= ∑a∈A,if P a then 1 else 0:=by
  simpa using (Finset.natCast_card_filter (R:=ℕ) P A)

private theorem flip_count(Γ:Finset K)(J:Finset ι)(hit:ι→K→ Prop):
  ∑z∈Γ,(J.filter fun i=>hit i z).card =
   ∑i∈J,(Γ.filter (hit i)).card:=by
 simp_rw [sum_card_indicator]
 exact Finset.sum_comm

/-- Count only the incidences outside the common set S. The trade-off
between its size and the residual degree is used in both rounds. -/
private theorem greedy_step(c:ℕ)
  (hN:I.card≤262144)
  (hA:∀z∈Γ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Γ, ∀w∈Γ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (ht:1<Γ.card)
  (hB:∀S⊆I,S.card≤132162→(∀i∈S, ∀z∈Γ,hit i z) →
   ∀i∈I,(∃z∈Γ, ¬hit i z)→(Γ.filter (hit i)).card≤(132163-S.card)*c):
  Γ.card≤194310*c:=by
 let S:=I.filter fun i=> ∀z∈Γ,hit i z
 let J:=I \ S
 have hs:S⊆I:=filter_subset _ _
 have hall (i:ι) (hi:i∈S):∀z∈Γ,hit i z:=(mem_filter.mp hi).2
 have hc:S.card≤132162:=by
  obtain⟨z,hz,w,hw,ne⟩:=one_lt_card.mp ht
  refine(card_le_card ?_).trans (hd z hz w hw ne)
  exact fun i hi=>mem_filter.mpr ⟨hs hi,hall i hi z hz,hall i hi w hw⟩
 have hsmall (i:ι) (hi:i∈J):
   (Γ.filter (hit i)).card≤(132163-S.card)*c:=by
  obtain⟨hiI,hiS⟩:=mem_sdiff.mp hi
  apply hB S hs hc hall i hiI
  by_contra hn
  exact hiS (mem_filter.mpr ⟨hiI,fun z hz=>by
   by_contra hz'
   exact hn ⟨z,hz,hz'⟩⟩)
 have hlarge (z:K) (hz:z∈Γ):
   178304-S.card≤(J.filter fun i=>hit i z).card:=by
  have hsub:(I.filter fun i=>hit i z)⊆S ∪ (J.filter fun i=>hit i z):=by
   intro i hi
   obtain⟨a,b⟩:=mem_filter.mp hi
   by_cases t:i∈S
   · exact mem_union_left _ t
   · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,t⟩,b⟩)
  have hh:=((hA z hz).trans (card_le_card hsub)).trans (card_union_le _ _)
  omega
 have hj:J.card≤262144:=(card_le_card sdiff_subset).trans hN
 apply Nat.le_of_mul_le_mul_left _ (show 0<178304-S.card by omega)
 calc
  (178304-S.card)*Γ.card= ∑_z∈Γ,(178304-S.card):=by
   rw[Finset.sum_const,smul_eq_mul,mul_comm]
  _≤ ∑z∈Γ,(J.filter fun i=>hit i z).card:=sum_le_sum hlarge
  _= ∑i∈J,(Γ.filter (hit i)).card:=flip_count Γ J hit
  _≤ ∑_i∈J,(132163-S.card)*c:=sum_le_sum hsmall
  _=J.card*(132163-S.card)*c:=by rw[sum_const,smul_eq_mul,mul_assoc]
  _≤262144*(132163-S.card)*c:=Nat.mul_le_mul_right c (Nat.mul_le_mul_right _ hj)
  _≤(178304-S.card)*194310*c:=Nat.mul_le_mul_right c (by omega)
  _=_:=mul_assoc _ _ _

private def cost(g:MvPolynomial (Fin 2) K):ℕ:=
 g.degreeOf 0*65+g.degreeOf 1*888

private theorem cost_pos{g:MvPolynomial (Fin 2) K}(hg:Irreducible g):
  0<cost g:=by
 by_contra hn
 unfold cost at hn
 have he:g.vars= ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h:=MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · change g.degreeOf 0≠0 at h
    omega
  · change g.degreeOf 1≠0 at h
    omega
 have eq:=MvPolynomial.vars_eq_empty_iff_eq_C.mp he
 have hne:g.coeff 0≠0:=fun h=>hg.ne_zero (eq.trans (by rw[h,map_zero]))
 apply hg.not_isUnit
 rw[eq]
 exact(isUnit_iff_ne_zero.mpr hne).map _

private def zerosOn(Λ:Finset K)(x:K→K)(g:MvPolynomial (Fin 2) K):Finset K:=
 Λ.filter fun z=>eval ![z,x z] g=0

private theorem count_factors
  (hIr:∀g:MvPolynomial (Fin 2) K,Irreducible g →
   (zerosOn Λ x g).card≤194310*cost g)
  (F:MvPolynomial (Fin 2) K)(hF:F≠0):
  (zerosOn Λ x F).card≤194310*cost F:=by
 induction F using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact(hF rfl).elim
 | unit u hu=>
  have he:zerosOn Λ x u= ∅ := by
   refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz=> ?_
   exact(hu.map (eval ![z,x z])).ne_zero (mem_filter.mp hz).2
  rw[he,card_empty]
  exact Nat.zero_le _
 | mul f g hf hg ih=>
  have hsub:zerosOn Λ x (g*f)⊆zerosOn Λ x g ∪ zerosOn Λ x f:=by
   intro z hz
   obtain⟨hz,he⟩:=mem_filter.mp hz
   rw[map_mul,mul_eq_zero] at he
   exact he.elim (fun h=>mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
    (fun h=>mem_union_right _ (mem_filter.mpr ⟨hz,h⟩))
  apply((card_le_card hsub).trans (card_union_le _ _)).trans
  apply(Nat.add_le_add (hIr _ hg) (ih hf)).trans
  unfold cost
  rw[degreeOf_mul_eq hg.ne_zero hf,degreeOf_mul_eq hg.ne_zero hf]
  omega

private theorem relax_degree{m v:ℕ}(hm:m≤132162)
  (hv:v≤2*(132162-m)*444+1):v≤(132163-m)*888:=by
 rw[mul_comm 2,mul_assoc,show(2:ℕ)*444=888 by decide] at hv
 rw[show 132163-m=132162-m+1 by omega,add_mul,one_mul]
 exact hv.trans (Nat.add_le_add_left (by decide) _)

/-- The two incidence counts have the same loss. The second one is
applied on a single irreducible component, with a freshly chosen common set. -/
theorem greedy_bound(Λ:Finset K)(I:Finset ι)(x:K→K)(hit:ι→K→ Prop)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hpoly:∀Γ⊆Λ,1<Γ.card→ ∀S⊆I,S.card≤132162 →
   (∀i∈S, ∀z∈Γ,hit i z)→ ∀i∈I, ∃F:MvPolynomial (Fin 2) K,
    F.degreeOf 0≤2*(132162-S.card)*444+1 ∧
    F.degreeOf 1≤(132162-S.card)*65 ∧
    ∀z∈Γ,hit i z↔eval ![z,x z] F=0)
  (hb:∀{g F:MvPolynomial (Fin 2) K}{Γ:Finset K}{x:K→K},
   Irreducible g→ ¬ g∣F →
   (∀z∈Γ,eval ![z,x z] g=0∧eval ![z,x z] F=0) →
   Γ.card≤g.degreeOf 0*F.degreeOf 1+g.degreeOf 1*F.degreeOf 0):
  Λ.card≤4500000000000000:=by
 have hIr (g:MvPolynomial (Fin 2) K) (hg:Irreducible g):
   (zerosOn Λ x g).card≤194310*cost g:=by
  let Γ:=zerosOn Λ x g
  have hsub:Γ⊆Λ:=filter_subset _ _
  have hzero (z:K) (hz:z∈Γ):eval ![z,x z] g=0:=(mem_filter.mp hz).2
  by_cases ht:1<Γ.card
  · refine greedy_step (Γ:=Γ) (hit:=hit) (cost g) hN
     (fun z hz=>hA z (hsub hz))
     (fun z hz w hw=>hd z (hsub hz) w (hsub hw)) ht ?_
    rintro S hs hc hall i hi ⟨w,hw,hw'⟩
    obtain⟨F,h₀,h₁,test⟩:=hpoly Γ hsub ht S hs hc hall i hi
    have no:¬g∣F:=by
     rintro ⟨f,rfl⟩
     apply hw' ((test w hw).mpr ?_)
     rw[map_mul,hzero w hw,zero_mul]
    have hp:=hb (Γ:=Γ.filter (hit i)) (x:=x) hg no (by
     intro z hz
     obtain⟨hz,t⟩:=mem_filter.mp hz
     exact⟨hzero z hz,(test z hz).mp t⟩)
    refine hp.trans ?_
    have a:F.degreeOf 1≤(132163-S.card)*65:=by omega
    have b:=relax_degree hc h₀
    apply(Nat.add_le_add (Nat.mul_le_mul_left (g.degreeOf 0) a)
      (Nat.mul_le_mul_left (g.degreeOf 1) b)).trans
    unfold cost
    rw[Nat.mul_add (132163-S.card),mul_left_comm (g.degreeOf 0) (132163-S.card),
     mul_left_comm (g.degreeOf 1) (132163-S.card)]
  · have hpos:=cost_pos hg
    change Γ.card≤_
    omega
 by_cases ht:1<Λ.card
 · have final:194310*(22431146400:ℕ)≤4500000000000000:=by decide
   refine le_trans (greedy_step (hit:=hit) 22431146400 hN hA hd ht ?_) final
   rintro S hs hc hall i hi ⟨w,hw,hw'⟩
   obtain⟨F,h₀,h₁,test⟩:=hpoly Λ (Subset.refl _) ht S hs hc hall i hi
   have hn:F≠0:=by
    intro hf
    exact hw' ((test w hw).mpr (by rw[hf,map_zero]))
   have hsub:Λ.filter (hit i)⊆zerosOn Λ x F:=by
    intro z hz
    obtain⟨hz,h⟩:=mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,(test z hz).mp h⟩
   refine(card_le_card hsub).trans ((count_factors hIr F hn).trans ?_)
   have b:=relax_degree hc h₀
   have a:F.degreeOf 1≤(132163-S.card)*65:=by omega
   unfold cost
   clear h₀
   omega
 · omega

end
section
open MvPolynomial Finset
open scoped Classical
variable{K:Type} [Field K]{ι:Type*}
private theorem iter_value(α:K)(yr:Polynomial K)(j:ℕ):
  (((Polynomial.derivative)^[j+1] yr).eval α) =
   (j.factorial:K)*(Polynomial.taylor α yr.derivative).coeff j:=by
 rw[Function.iterate_succ_apply,←Polynomial.factorial_smul_hasseDeriv,
  LinearMap.smul_apply,Polynomial.taylor_coeff,Polynomial.eval_smul]
 exact nsmul_eq_mul _ _


def row(a b:K):Pair K:=C a+C b*X 0

private theorem row_bound(a b:K)(i:Fin 2):
  (row a b).degreeOf i≤degreeOf i (X 0:Pair K):=by
 refine(degreeOf_add_le ..).trans (max_le ?_ (degreeOf_C_mul_le ..))
 simp

theorem packet(n e:ℕ)(Λ:Finset K)(g:K→ Polynomial K)
  (P Q:Form K)(β a b c d:K)
  (hfac:∀j≤n+1,(j.factorial:K)≠0)
  (he:e≤2)(hP:narrow e P)(hQ:narrow e Q)
  (hpath:∀z∈Λ,
    path z (Polynomial.taylor β (g z)).divX (Polynomial.taylor β (g z).derivative) Q *
      (Polynomial.taylor β (g z).derivative).derivative =
    path z (Polynomial.taylor β (g z)).divX (Polynomial.taylor β (g z).derivative) P)
  (hβ:∀z∈Λ,(c+d*z)*(g z).eval β=a+b*z)
  (hden:∀z∈Λ,c+d*z≠0)
  (hr:∀z∈Λ,eval ![0,(g z).derivative.eval β,(g z).derivative.eval β,z] Q≠0):
  ∃W:Pair K, ∃T:ℕ→ Pair K,
   W.degreeOf 0≤2*n*444+1∧W.degreeOf 1≤n*65 ∧
   (∀j≤n,(T j).degreeOf 0≤2*n*444+1∧(T j).degreeOf 1≤n*65) ∧
   ∀z∈Λ,eval ![z,(g z).derivative.eval β] W≠0 ∧
    ∀j≤n,eval ![z,(g z).derivative.eval β] (T j) =
     eval ![z,(g z).derivative.eval β] W*(((Polynomial.derivative)^[j] (g z)).eval β):=by
 let U:=fun z=>(Polynomial.taylor β (g z)).divX
 let V:=fun z=>Polynomial.taylor β (g z).derivative
 have hu:∀z∈Λ, ∀j≤n,(V z).coeff j=(U z).coeff j*((j:K)+1):=by
  intro z _ j _
  unfold U V
  rw[Polynomial.taylor_derivative,Polynomial.coeff_derivative,Polynomial.coeff_divX]
 have h0 (z:K):(V z).coeff 0=(g z).derivative.eval β:=Polynomial.taylor_coeff_zero ..
 obtain⟨W,R,hW₀,hW₁,hR,hval⟩:=recurrence_packet n e Λ U V P Q hfac
  hP hQ hpath hu
  (fun z hz=>by rw[h0];exact hr z hz)
 let T:ℕ→ Pair K:=fun j=>match j with
  | 0=>W*row a b
  | l+1=>R l*C (l.factorial:K)*row c d
 have hscale:n*(61+2*e)≤n*65:=Nat.mul_le_mul_left _ (by omega)
 have bound (F:Pair K) (u w:K) (h₀:F.degreeOf 0≤2*n*444)
   (h₁:F.degreeOf 1≤n*(61+2*e)):
   (F*row u w).degreeOf 0≤2*n*444+1∧(F*row u w).degreeOf 1≤n*65:=by
  constructor
  · exact(degreeOf_mul_le ..).trans
     (Nat.add_le_add h₀ ((row_bound u w _).trans (by simp[degreeOf_X])))
  · refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (h₁.trans hscale)
      (row_bound u w _)).trans ?_)
    simp[degreeOf_X]
 have keep {F:Pair K} (a:K) (i:Fin 2):degreeOf i (F*C a)≤degreeOf i F:=
  (degreeOf_mul_le i _ _).trans (by simp)
 have hden':=bound W c d hW₀ hW₁
 refine⟨W*row c d,T,hden'.1,hden'.2,?_,?_⟩
 · rintro (_|l) hj
   · exact bound W a b hW₀ hW₁
   · obtain⟨h₀,h₁⟩:=hR l (by omega)
     exact bound (R l*C (l.factorial:K)) c d ((keep _ _).trans h₀) ((keep _ _).trans h₁)
 intro z hz
 have hs:=hval z hz
 rw[h0] at hs
 have ev (i j:K):eval ![z,(g z).derivative.eval β] (row i j)=i+j*z:=by simp[row]
 rw[map_mul,ev]
 refine⟨mul_ne_zero hs.1 (hden z hz),?_⟩
 rintro (_|l) hj
 · change eval ![z,(g z).derivative.eval β] (W*row a b) =
    eval ![z,(g z).derivative.eval β] W*(c+d*z)*(g z).eval β
   rw[map_mul,ev,mul_assoc,hβ z hz]
 · change eval ![z,(g z).derivative.eval β] (R l*C (l.factorial:K)*row c d)=_
   rw[map_mul,map_mul,eval_C,ev,hs.2 l (by omega),iter_value]
   unfold V
   ring

section
open Polynomial
open MvPolynomial in
theorem point_tests(d:ℕ)(β:K)(Λ:Finset K)(I:Finset ι)
  (g:K→K[X])(x:K→K)(site value:ι→K)
  (hinj:Set.InjOn site I)(hβ:∀i∈I,site i≠β)
  (hfac:∀j≤d,(j.factorial:K)≠0)
  (hdeg:∀z∈Λ,(g z).natDegree≤d)
  (hpacket:∀n≤d, ∃W:MvPolynomial (Fin 2) K, ∃P:ℕ→MvPolynomial (Fin 2) K,
   W.degreeOf 0≤2*n*444+1∧W.degreeOf 1≤n*65 ∧
   (∀j≤n,(P j).degreeOf 0≤2*n*444+1∧(P j).degreeOf 1≤n*65) ∧
   ∀z∈Λ,eval ![z,x z] W≠0 ∧
    ∀j≤n,eval ![z,x z] (P j)=eval ![z,x z] W*((derivative^[j]) (g z)).eval β):
  ∀Γ⊆Λ,1<Γ.card→ ∀S⊆I,S.card≤d →
   (∀i∈S, ∀z∈Γ,(g z).eval (site i)=value i)→ ∀i∈I,
   ∃F:MvPolynomial (Fin 2) K,
    F.degreeOf 0≤2*(d-S.card)*444+1∧F.degreeOf 1≤(d-S.card)*65 ∧
    ∀z∈Γ,(g z).eval (site i)=value i↔eval ![z,x z] F=0:=by
 intro Γ hΓ _ S hS hcard hhit i _
 let n:=d-S.card
 have hnd:n≤d:=Nat.sub_le ..
 have hnS:n+S.card=d:=Nat.sub_add_cancel hcard
 let b:Fin 2→ℕ:= ![2*n*444+1,n*65]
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
 obtain⟨F,hF,hFe⟩:=Aster71.Plane.RegularPoint.point_test β n S site value
  (hinj.mono fun _ hi=>hS hi) (fun q hq=>hβ q (hS hq))
  (fun j hj=>hfac j (hj.trans hnd)) W P b hW hPb Γ g x hf
  (fun z hz=>(he z (hΓ hz)).2) hhit (site i) (value i)
 refine⟨F,hF 0,hF 1,fun z hz=> ?_⟩
 simp[hFe z hz,(he z (hΓ hz)).1,sub_eq_zero]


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
 rw[mem_roots hn,IsRoot.def,Polynomial.eval_sub,h₁,h₂,sub_self]


end


end
end Aster71.Plane.QuadTaylor.Pole
end
