import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 950000
noncomputable section
namespace Aster71.Plane.QuadTaylor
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
  (hA:∀z∈Γ,178305≤(I.filter fun i=>hit i z).card)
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
   178305-S.card≤(J.filter fun i=>hit i z).card:=by
  have hsub:(I.filter fun i=>hit i z)⊆S ∪ (J.filter fun i=>hit i z):=by
   intro i hi
   obtain⟨a,b⟩:=mem_filter.mp hi
   by_cases t:i∈S
   · exact mem_union_left _ t
   · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,t⟩,b⟩)
  have hh:=((hA z hz).trans (card_le_card hsub)).trans (card_union_le _ _)
  omega
 have hj:J.card≤262144:=(card_le_card sdiff_subset).trans hN
 apply Nat.le_of_mul_le_mul_left _ (show 0<178305-S.card by omega)
 calc
  (178305-S.card)*Γ.card= ∑_z∈Γ,(178305-S.card):=by
   rw[Finset.sum_const,smul_eq_mul,mul_comm]
  _≤ ∑z∈Γ,(J.filter fun i=>hit i z).card:=sum_le_sum hlarge
  _= ∑i∈J,(Γ.filter (hit i)).card:=flip_count Γ J hit
  _≤ ∑_i∈J,(132163-S.card)*c:=sum_le_sum hsmall
  _=J.card*(132163-S.card)*c:=by rw[sum_const,smul_eq_mul,mul_assoc]
  _≤262144*(132163-S.card)*c:=Nat.mul_le_mul_right c (Nat.mul_le_mul_right _ hj)
  _≤(178305-S.card)*194310*c:=Nat.mul_le_mul_right c (by omega)
  _=_:=mul_assoc _ _ _

private def cost(g:MvPolynomial (Fin 2) K):ℕ:=
 g.degreeOf 0*61+g.degreeOf 1*888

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
  (hA:∀z∈Λ,178305≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hpoly:∀Γ⊆Λ,1<Γ.card→ ∀S⊆I,S.card≤132162 →
   (∀i∈S, ∀z∈Γ,hit i z)→ ∀i∈I, ∃F:MvPolynomial (Fin 2) K,
    F.degreeOf 0≤2*(132162-S.card)*444+1 ∧
    F.degreeOf 1≤(132162-S.card)*61 ∧
    ∀z∈Γ,hit i z↔eval ![z,x z] F=0)
  (hb:∀{g F:MvPolynomial (Fin 2) K}{Γ:Finset K}{x:K→K},
   Irreducible g→ ¬ g∣F →
   (∀z∈Γ,eval ![z,x z] g=0∧eval ![z,x z] F=0) →
   Γ.card≤g.degreeOf 0*F.degreeOf 1+g.degreeOf 1*F.degreeOf 0):
  Λ.card≤4100000000000000:=by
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
    have a:F.degreeOf 1≤(132163-S.card)*61:=by omega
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
 · have final:194310*(21050768160:ℕ)≤4100000000000000:=by decide
   refine le_trans (greedy_step (hit:=hit) 21050768160 hN hA hd ht ?_) final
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
   have a:F.degreeOf 1≤(132163-S.card)*61:=by omega
   unfold cost
   clear h₀
   omega
 · omega

end Aster71.Plane.QuadTaylor
