import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionLower.Bivariate
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Group.Even
import ProximityPrize.SubmissionLower.QuadFiberCount
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
set_option Elab.async false

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Branch
set_option Elab.async false
section
open Finset
open scoped Classical
variable{R K ι:Type*} [CommRing R][Field K]
variable{g A B C:R}{Γ:Finset ι}
set_option maxHeartbeats 700000
private theorem norm_opposite(A B C a b:R):
  A*(A*b-B*a)^2-B*(-A*a)*(A*b-B*a)+C*(-A*a)^2 =
  A^2*(A*b^2-B*a*b+C*a^2):=by ring

private theorem dichotomy(hp:Prime g){a b c d:R}
  (h₁:g∣A*b^2-B*a*b+C*a^2)(h₂:g∣A*d^2-B*c*d+C*c^2):
  g∣a*d-b*c∨g∣A*(a*d+b*c)-B*a*c:=by
 apply hp.dvd_or_dvd
 rw[show(a*d-b*c)*(A*(a*d+b*c)-B*a*c) =
  a^2*(A*d^2-B*c*d+C*c^2)-c^2*(A*b^2-B*a*b+C*a^2) by ring]
 exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)

private theorem vanishes(φ:R →+* K)(h:φ g=0){F:R}(hf:g∣F):φ F=0:=by
 obtain⟨q,rfl⟩:=hf
 rw[map_mul,h,zero_mul]


private theorem other{a b c d:R}{x:K}(φ:R →+* K)
  (hA:φ A≠0)(he:φ A*x^2+φ B*x+φ C=0)(hz:φ g=0)
  (hn:g∣A*b^2-B*a*b+C*a^2)(hm:φ a*x+φ b≠0):
  φ (A*(a*d+b*c)-B*a*c)=φ A*φ a*(φ c*x+φ d)∧φ a≠0:=by
 have h:=vanishes φ hz hn
 simp only[map_add,map_sub,map_mul,map_pow] at h ⊢
 have h₁:φ A*φ b-φ B*φ a-φ A*φ a*x=0:=by
  apply(mul_eq_zero.mp (show(φ a*x+φ b)*(φ A*φ b-φ B*φ a-φ A*φ a*x)=0 from
   by linear_combination h-(φ a)^2*he)).resolve_left hm
 constructor
 · linear_combination φ c*h₁
 · intro ha
   have hb:φ b=0:=(mul_eq_zero.mp (show φ A*φ b=0 by simpa[ha] using h₁)).resolve_left hA
   exact hm (by simp[ha,hb])

private theorem pair_agree(hp:Prime g){a b c d:R}{x:K}(φ:R →+* K)
  (hA:φ A≠0)(he:φ A*x^2+φ B*x+φ C=0)(hz:φ g=0)
  (hn:g∣A*b^2-B*a*b+C*a^2)(hm:φ a*x+φ b≠0)
  (hn':g∣A*d^2-B*c*d+C*c^2)(hm':φ c*x+φ d≠0):
  g∣a*d-b*c:=by
 refine(dichotomy hp hn hn').resolve_right fun h=> ?_
 obtain⟨h₁,h₂⟩:=other (c:=c) (d:=d) φ hA he hz hn hm
 exact(mul_ne_zero (mul_ne_zero hA h₂) hm') (h₁.symm.trans (vanishes φ hz h))

private theorem join_line(hp:Prime g){a b c d e f:R}(hn:¬g∣c)
  (h:g∣a*d-b*c)(h':g∣c*f-d*e):g∣a*f-b*e:=by
 refine(hp.dvd_or_dvd (a:=c) ?_).resolve_left hn
 rw[show c*(a*f-b*e)=a*(c*f-d*e)+e*(a*d-b*c) by ring]
 exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)

private theorem flip_line{a b c d:R}(h:g∣a*d-b*c):g∣c*b-d*a:=by
 rw[show c*b-d*a= -(a*d-b*c) by ring]
 exact dvd_neg.mpr h


private theorem opposite_misses{A B C a b:R}{x:K}(φ:R →+* K)
  (he:φ A*x^2+φ B*x+φ C=0)(hΔ:(φ B)^2-4*φ A*φ C≠0)
  (h:φ a*x+φ b=0)(hn:φ a≠0):
  φ (-A*a)*x+φ (A*b-B*a)≠0:=by
 intro hm
 simp only[map_neg,map_mul,map_sub] at hm
 have hz:φ a*(2*φ A*x+φ B)=0:=by
  linear_combination (φ A)*h-hm
 have h₀:=(mul_eq_zero.mp hz).resolve_left hn
 apply hΔ
 linear_combination (2*φ A*x+φ B)*h₀-(4*φ A)*he

private theorem killed{a b c d:R}{x:K}(φ:R →+* K)(hz:φ g=0)
  (hd:g∣a*d-b*c)(h:φ a*x+φ b=0)(hm:φ c*x+φ d≠0):φ a=0:=by
 have he:=vanishes φ hz hd
 simp only[map_mul,map_sub] at he
 exact(mul_eq_zero.mp (show φ a*(φ c*x+φ d)=0 from by linear_combination he+(φ c)*h)).resolve_right hm

theorem split(hp:Prime g)(ζ:ι→R →+* K)(v:ι→K)
  (hAA:∀z∈Γ,ζ z A≠0)
  (hΔ:∀z∈Γ,(ζ z B)^2-4*ζ z A*ζ z C≠0)
  (hEq:∀z∈Γ,ζ z A*v z^2+ζ z B*v z+ζ z C=0)
  (hG:∀z∈Γ,ζ z g=0):
  ∃Δ⊆Γ,Γ.card≤2*Δ.card ∧
   ∀a b:R,g∣A*b^2-B*a*b+C*a^2 →
   ∀z∈Δ,ζ z a*v z+ζ z b≠0 →
   ¬g∣a∧ ∀w∈Δ,ζ w a*v w+ζ w b=0→ζ w a=0:=by
 by_cases hex:∃c d:R,g∣A*d^2-B*c*d+C*c^2 ∧
   ∃z∈Γ,ζ z c*v z+ζ z d≠0
 case neg=>
  refine⟨Γ,Finset.Subset.refl _,by omega,?_⟩
  intro a b h z hz hm
  exact(hex ⟨a,b,h,z,hz,hm⟩).elim
 obtain⟨c,d,hn₀,u,hu,hu₀⟩:=hex
 have missing (a b:R) (hn:g∣A*b^2-B*a*b+C*a^2) (z:ι) (hz:z∈Γ)
   (hm:ζ z a*v z+ζ z b≠0):¬g∣a:=by
  have h:=(other (c:=a) (d:=b) (ζ z) (hAA z hz) (hEq z hz) (hG z hz) hn hm).2
  exact fun ha=>h (vanishes _ (hG z hz) ha)
 have hc:=missing c d hn₀ u hu hu₀
 let side (z:ι):= ∃e f:R,g∣A*f^2-B*e*f+C*e^2 ∧
   ζ z e*v z+ζ z f≠0∧g∣e*d-f*c
 have hside (z:ι) (hz:z∈Γ) (a b:R) (hn:g∣A*b^2-B*a*b+C*a^2)
   (hm:ζ z a*v z+ζ z b≠0)(hs:side z):g∣a*d-b*c:=by
  obtain⟨e,f,he,hf,h⟩:=hs
  exact join_line hp (missing e f he z hz hf)
   (pair_agree hp _ (hAA z hz) (hEq z hz) (hG z hz) hn hm he hf) h
 by_cases hlarge:Γ.card≤2*(Γ.filter side).card
 · refine⟨Γ.filter side,Finset.filter_subset ..,hlarge,?_⟩
   intro a b hn z hz hm
   obtain⟨hz,hz'⟩:=Finset.mem_filter.mp hz
   refine⟨missing a b hn z hz hm,?_⟩
   intro w hw h
   obtain⟨hw,e,f,he,hf,hd⟩:=Finset.mem_filter.mp hw
   exact killed _ (hG w hw) (join_line hp hc (hside z hz a b hn hm hz') (flip_line hd)) h hf
 · refine⟨Γ.filter fun z=> ¬side z,Finset.filter_subset ..,?_,?_⟩
   · have h:=Finset.card_filter_add_card_filter_not (s:=Γ) side
     omega
   intro a b hn z hz hm
   obtain⟨hz,hz'⟩:=Finset.mem_filter.mp hz
   refine⟨missing a b hn z hz hm,?_⟩
   intro w hw h
   obtain⟨hw,hw'⟩:=Finset.mem_filter.mp hw
   have hd:=(dichotomy hp hn hn₀).resolve_left (fun hh=>hz' ⟨a,b,hn,hm,hh⟩)
   by_contra ha
   refine hw' ⟨-A*a,A*b-B*a,?_,opposite_misses _ (hEq w hw) (hΔ w hw) h ha,?_⟩
   · rw[norm_opposite]
     exact dvd_mul_of_dvd_right hn _
   · rw[show -A*a*d-(A*b-B*a)*c= -(A*(a*d+b*c)-B*a*c) by ring]
     exact dvd_neg.mpr hd

end
section
open Finset MvPolynomial
open scoped Classical
variable{K:Type} [Field K]{ι:Type*}
variable{Λ Γ:Finset K}{I:Finset ι}{hit:ι→K→ Prop}{x:K→K}
set_option maxHeartbeats 950000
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
 g.degreeOf 0*8+g.degreeOf 1*27426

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

private theorem count_factors{C:ℕ}
  (hIr:∀g:MvPolynomial (Fin 2) K,Irreducible g →
   (zerosOn Λ x g).card≤C*cost g)
  (F:MvPolynomial (Fin 2) K)(hF:F≠0):
  (zerosOn Λ x F).card≤C*cost F:=by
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
  exact le_of_eq (by ring)

theorem greedy_aux(Λ:Finset K)(I:Finset ι)(x v:K→K)(hit:ι→K→ Prop)
  (A B C:MvPolynomial (Fin 2) K)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hpoly:∀Γ⊆Λ,1<Γ.card→ ∀S⊆I,S.card≤132162 →
   (∀i∈S, ∀z∈Γ,hit i z)→ ∀i∈I,(∃z∈Γ, ¬hit i z) →
    ∃a b N:MvPolynomial (Fin 2) K,
    (∀z∈Γ,hit i z↔eval ![z,x z] a*v z+eval ![z,x z] b=0) ∧
    (∀z∈Γ,hit i z→eval ![z,x z] N=0)∧N≠0∧N∣A*b^2-B*a*b+C*a^2 ∧
    ∀F:MvPolynomial (Fin 2) K,(F=a∨F=N) →
     F.degreeOf 0≤(132163-S.card)*27426∧F.degreeOf 1≤(132163-S.card)*8)
  (hbranch:∀(g:MvPolynomial (Fin 2) K),Irreducible g →
   ∀Γ⊆Λ,(∀z∈Γ,eval ![z,x z] g=0) →
    ∃Δ⊆Γ,Γ.card≤2*Δ.card ∧
     ∀a b:MvPolynomial (Fin 2) K,g∣A*b^2-B*a*b+C*a^2 →
     ∀z∈Δ,eval ![z,x z] a*v z+eval ![z,x z] b≠0 →
     ¬ g∣a∧ ∀w∈Δ,eval ![w,x w] a*v w+eval ![w,x w] b=0→eval ![w,x w] a=0):
  Λ.card≤34500000000000000:=by
 have hIr (g:MvPolynomial (Fin 2) K) (hg:Irreducible g):
   (zerosOn Λ x g).card≤388620*cost g:=by
  let Γ:=zerosOn Λ x g
  have hsub:Γ⊆Λ:=filter_subset _ _
  have hzero (z:K) (hz:z∈Γ):eval ![z,x z] g=0:=(mem_filter.mp hz).2
  obtain⟨Δ,hΔ,hlarge,hcut⟩:=hbranch g hg Γ hsub hzero
  have hδ:Δ⊆Λ:=hΔ.trans hsub
  suffices Δ.card≤194310*cost g by
   change Γ.card≤_
   omega
  by_cases ht:1<Δ.card
  · refine greedy_step (Γ:=Δ) (hit:=hit) (cost g) hN
     (fun z hz=>hA z (hδ hz))
     (fun z hz w hw=>hd z (hδ hz) w (hδ hw)) ht ?_
    rintro S hs hc hall i hi ⟨w,hw,hw'⟩
    obtain⟨a,b,N,test,kill,_,hdv,deg⟩:=hpoly Δ hδ ht S hs hc hall i hi ⟨w,hw,hw'⟩
    have choose:∃F:MvPolynomial (Fin 2) K,(F=a∨F=N) ∧
      ¬g∣F∧ ∀z∈Δ,hit i z→eval ![z,x z] F=0:=by
     by_cases hg':g∣N
     · obtain⟨hn,hf⟩:=hcut a b (dvd_trans hg' hdv) w hw (mt (test _ hw).mpr hw')
       exact⟨a,Or.inl rfl,hn,fun z hz t=>hf z hz ((test z hz).mp t)⟩
     · exact⟨N,Or.inr rfl,hg',kill⟩
    obtain⟨F,hF,hn,hf⟩:=choose
    have hp:=Koala29.Bivariate.bezout (Γ:=Δ.filter (hit i)) (x:=x) hg hn (by
     intro z hz
     obtain⟨hz,t⟩:=mem_filter.mp hz
     exact⟨hzero z (hΔ hz),hf z hz t⟩)
    obtain⟨dx,dy⟩:=deg F hF
    refine hp.trans ((Nat.add_le_add (Nat.mul_le_mul_left (g.degreeOf 0) dy)
      (Nat.mul_le_mul_left (g.degreeOf 1) dx)).trans ?_)
    unfold cost
    exact le_of_eq (by ring)
  · have hpos:=cost_pos hg
    omega
 by_cases ht:1<Λ.card
 · refine le_trans (greedy_step (hit:=hit) (388620*(2*27426*8)) hN hA hd ht ?_) (by decide)
   intro S hs hc hall i hi hmiss
   obtain⟨a,b,F,_,kill,hn,_,deg⟩:=hpoly Λ (Subset.refl _) ht S hs hc hall i hi hmiss
   have hsub:Λ.filter (hit i)⊆zerosOn Λ x F:=by
    intro z hz
    obtain⟨hz,h⟩:=mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,kill z hz h⟩
   refine(card_le_card hsub).trans ((count_factors (C:=388620) hIr F hn).trans ?_)
   obtain⟨dx,dy⟩:=deg F (Or.inr rfl)
   unfold cost
   rw[mul_left_comm (132163-S.card) 388620]
   apply Nat.mul_le_mul_left
   exact(Nat.add_le_add (Nat.mul_le_mul_right 8 dx) (Nat.mul_le_mul_right 27426 dy)).trans
    (le_of_eq (by ring))
 · omega

theorem greedy_bound(Λ:Finset K)(I:Finset ι)(x v:K→K)(hit:ι→K→ Prop)
  (A B C:MvPolynomial (Fin 2) K)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hAA:∀z∈Λ,eval ![z,x z] A≠0)
  (hΔ:∀z∈Λ,(eval ![z,x z] B)^2-4*eval ![z,x z] A*eval ![z,x z] C≠0)
  (hEq:∀z∈Λ,eval ![z,x z] A*v z^2+eval ![z,x z] B*v z+eval ![z,x z] C=0)
  (hpoly:∀Γ⊆Λ,1<Γ.card→ ∀S⊆I,S.card≤132162 →
   (∀i∈S, ∀z∈Γ,hit i z)→ ∀i∈I,(∃z∈Γ, ¬hit i z) →
    ∃a b N:MvPolynomial (Fin 2) K,
    (∀z∈Γ,hit i z↔eval ![z,x z] a*v z+eval ![z,x z] b=0) ∧
    (∀z∈Γ,hit i z→eval ![z,x z] N=0)∧N≠0∧N∣A*b^2-B*a*b+C*a^2 ∧
    ∀F:MvPolynomial (Fin 2) K,(F=a∨F=N) →
     F.degreeOf 0≤(132163-S.card)*27426∧F.degreeOf 1≤(132163-S.card)*8):
  Λ.card≤34500000000000000:=by
 refine greedy_aux Λ I x v hit A B C hN hA hd hpoly ?_
 intro g hg Γ hΓ hz
 exact Aster71.Plane.QuadTaylor.Branch.split hg.prime (fun z=>eval ![z,x z]) v
  (fun z h=>hAA z (hΓ h)) (fun z h=>hΔ z (hΓ h))
  (fun z h=>hEq z (hΓ h)) hz

theorem linear_bound(Λ:Finset K)(I:Finset ι)(x:K→K)(hit:ι→K→ Prop)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hpoly:∀Γ⊆Λ,1<Γ.card→ ∀S⊆I,S.card≤132162 →
   (∀i∈S, ∀z∈Γ,hit i z)→ ∀i∈I,(∃z∈Γ, ¬hit i z)→ ∃F:MvPolynomial (Fin 2) K,
    F.degreeOf 0≤(132163-S.card)*27426 ∧
    F.degreeOf 1≤(132163-S.card)*4 ∧
    ∀z∈Γ,hit i z↔eval ![z,x z] F=0):
  Λ.card≤17000000000000000:=by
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
    obtain⟨F,h₀,h₁,test⟩:=hpoly Γ hsub ht S hs hc hall i hi ⟨w,hw,hw'⟩
    have no:¬g∣F:=by
     rintro ⟨f,rfl⟩
     apply hw' ((test w hw).mpr ?_)
     rw[map_mul,hzero w hw,zero_mul]
    have hp:=Koala29.Bivariate.bezout (Γ:=Γ.filter (hit i)) (x:=x) hg no (by
     intro z hz
     obtain⟨hz,t⟩:=mem_filter.mp hz
     exact⟨hzero z hz,(test z hz).mp t⟩)
    refine hp.trans ?_
    have a:F.degreeOf 1≤(132163-S.card)*8:=by omega
    have b:=h₀
    apply(Nat.add_le_add (Nat.mul_le_mul_left (g.degreeOf 0) a)
      (Nat.mul_le_mul_left (g.degreeOf 1) b)).trans
    unfold cost
    rw[Nat.mul_add (132163-S.card),mul_left_comm (g.degreeOf 0) (132163-S.card),
     mul_left_comm (g.degreeOf 1) (132163-S.card)]
  · have hpos:=cost_pos hg
    change Γ.card≤_
    omega
 by_cases ht:1<Λ.card
 · have final:194310*(63949752720:ℕ)≤17000000000000000:=by decide
   refine le_trans (greedy_step (hit:=hit) 63949752720 hN hA hd ht ?_) final
   rintro S hs hc hall i hi ⟨w,hw,hw'⟩
   obtain⟨F,h₀,h₁,test⟩:=hpoly Λ (Subset.refl _) ht S hs hc hall i hi ⟨w,hw,hw'⟩
   have hn:F≠0:=by
    intro hf
    exact hw' ((test w hw).mpr (by rw[hf,map_zero]))
   have hsub:Λ.filter (hit i)⊆zerosOn Λ x F:=by
    intro z hz
    obtain⟨hz,h⟩:=mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,(test z hz).mp h⟩
   refine(card_le_card hsub).trans ((count_factors (C:=194310) hIr F hn).trans ?_)
   have b:=h₀
   have a:F.degreeOf 1≤(132163-S.card)*8:=by omega
   unfold cost
   clear h₀
   omega
 · omega

end
end Aster71.Plane.QuadTaylor.Branch
end
namespace Aster71.Plane.QuadTaylor.Branch
set_option Elab.async false
variable{R K:Type*} [CommRing R][IsDomain R][UniqueFactorizationMonoid R][Field K]
set_option maxHeartbeats 500000
theorem norm_ne{A B C a b N:R}{m:ℕ}
  (h:A^m*N=A*b^2-B*a*b+C*a^2)
  (hd:¬ IsSquare (B^2-4*A*C))(φ:R →+* K)
  (hA:φ A≠0){v:K}(hv:φ a*v+φ b≠0):N≠0:=by
 intro hn
 rw[hn,mul_zero] at h
 have hA₀:A≠0:=fun h=>hA (by rw[h,map_zero])
 have ha:a≠0:=by
  intro h₀
  have hb:b=0:=by
   have hbb:A*b^2=0:=by simpa[h₀] using h.symm
   exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hbb).resolve_left hA₀)
  exact hv (by simp[h₀,hb])
 have ht:(2*A*b-B*a)^2=a^2*(B^2-4*A*C):=by
  linear_combination -(4*A)*h
 have hdvd:a∣2*A*b-B*a:=
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,ht⟩
 obtain⟨d,hd'⟩:=hdvd
 rw[hd',mul_pow] at ht
 have he:=mul_left_cancel₀ (pow_ne_zero 2 ha) ht
 exact hd ⟨d,by rw[←pow_two];exact he.symm⟩

end Aster71.Plane.QuadTaylor.Branch
noncomputable section
namespace Aster71.Plane.QuadTaylor
open MvPolynomial Finset
variable{K:Type} [Field K]
set_option maxHeartbeats 1100000
namespace Reduction
abbrev Triple(K:Type) [Field K]:=MvPolynomial (Fin 3) K

def layer(F:Triple K)(j:ℕ):Pair K:=
 ∑x∈F.support,if x 2=j then
  MvPolynomial.C (F.coeff x)*(MvPolynomial.X 0)^x 0*(MvPolynomial.X 1)^x 1 else 0

theorem layer_degree(F:Triple K)(j:ℕ):
  (layer F j).degreeOf 0≤F.degreeOf 0∧(layer F j).degreeOf 1≤F.degreeOf 1:=by
 have h (i:Fin 2):
   (layer F j).degreeOf i≤F.degreeOf 0*degreeOf i (MvPolynomial.X 0:Pair K) +
     F.degreeOf 1*degreeOf i (MvPolynomial.X 1:Pair K):=by
  refine(degreeOf_sum_le ..).trans (Finset.sup_le fun x hx=> ?_)
  split
  · refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ ?_)
    · exact(degreeOf_C_mul_le ..).trans ((degreeOf_pow_le ..).trans
       (Nat.mul_le_mul_right _ (monomial_le_degreeOf 0 hx)))
    · exact(degreeOf_pow_le ..).trans
       (Nat.mul_le_mul_right _ (monomial_le_degreeOf 1 hx))
  · simp
 exact⟨by simpa[degreeOf_X] using h 0,by simpa[degreeOf_X] using h 1⟩

def read(f:ℕ→ Pair K)(m:ℕ)(z t v:K):=
 ∑j∈range (m+1),eval ![z,t] (f j)*v^j

theorem layer_read(F:Triple K){m:ℕ}(hm:F.degreeOf 2≤ m)(z t v:K):
  read (layer F) m z t v=eval ![z,t,v] F:=by
 conv_rhs=>rw[F.as_sum,map_sum]
 simp only[read,layer,map_sum,sum_mul]
 rw[sum_comm]
 refine sum_congr rfl fun x hx=> ?_
 have hi:x 2≤ m:=(monomial_le_degreeOf 2 hx).trans hm
 rw[sum_eq_single_of_mem (x 2) (mem_range.mpr (Nat.lt_succ_of_le hi))]
 · simp[eval_monomial,Finsupp.prod_pow,Fin.prod_univ_three]
  <;>ring
 · intro j _ h
   simp[Ne.symm h]

theorem read_succ(f:ℕ→ Pair K)(m:ℕ)(z t v:K):
  read f (m+1) z t v=read (fun i=>f (i+1)) m z t v*v+eval ![z,t] (f 0):=by
 unfold read
 rw[Finset.sum_range_succ',Finset.sum_mul]
 simp[pow_succ,mul_assoc]

private theorem step_degree{A B R a b N u:Pair K}{m h g:ℕ}{i:Fin 2}
  (hA:A.degreeOf i≤h)(hB:B.degreeOf i≤h)(hR:R.degreeOf i≤h)
  (ha:a.degreeOf i≤ m*h+g)(hb:b.degreeOf i≤ m*h+g)
  (hN:N.degreeOf i≤(m+1)*h+2*g)(hu:u.degreeOf i≤g):
  let a':=A*b-B*a
  let b':=A^(m+1)*u-R*a
  let N':=R*N+u*(A*(b'-R*a)-B*a')
  a'.degreeOf i≤(m+1)*h+g∧b'.degreeOf i≤(m+1)*h+g ∧
  N'.degreeOf i≤(m+1+1)*h+2*g:=by
 dsimp only
 have h₁:(A*b-B*a).degreeOf i≤(m+1)*h+g:=by
  rw[Nat.succ_mul]
  exact(degreeOf_sub_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans ((Nat.add_le_add hA hb).trans (by omega)))
   ((degreeOf_mul_le ..).trans ((Nat.add_le_add hB ha).trans (by omega))))
 have h₂:(R*a).degreeOf i≤(m+1)*h+g:=by
  rw[Nat.succ_mul]
  exact(degreeOf_mul_le ..).trans ((Nat.add_le_add hR ha).trans (by omega))
 have h₃:(A^(m+1)*u-R*a).degreeOf i≤(m+1)*h+g:=
  (degreeOf_sub_le ..).trans (max_le
   ((degreeOf_mul_le ..).trans (Nat.add_le_add
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hA)) hu)) h₂)
 refine⟨h₁,h₃,(degreeOf_add_le ..).trans (max_le ?_ ?_)⟩
 · rw[Nat.succ_mul]
   exact(degreeOf_mul_le ..).trans ((Nat.add_le_add hR hN).trans (by omega))
 · have hv:=(degreeOf_sub_le ..).trans (max_le h₃ h₂)
   have hw:=(degreeOf_sub_le ..).trans (max_le
    ((degreeOf_mul_le ..).trans (Nat.add_le_add hA hv))
    ((degreeOf_mul_le ..).trans (Nat.add_le_add hB h₁)))
   rw[Nat.succ_mul]
   exact(degreeOf_mul_le ..).trans ((Nat.add_le_add hu hw).trans (by omega))

private theorem norm_degree{A B R a b:Pair K}{h g:ℕ}{i:Fin 2}
  (hA:A.degreeOf i≤h)(hB:B.degreeOf i≤h)(hR:R.degreeOf i≤h)
  (ha:a.degreeOf i≤g)(hb:b.degreeOf i≤g):
  (A*b^2-B*a*b+R*a^2).degreeOf i≤h+2*g:=by
 refine(degreeOf_add_le ..).trans (max_le ((degreeOf_sub_le ..).trans
  (max_le ?_ ?_)) ?_)
 · exact(degreeOf_mul_le ..).trans
    (Nat.add_le_add hA ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left 2 hb)))
 · have h₀:=Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add hB ha)) hb
   exact(degreeOf_mul_le ..).trans (h₀.trans (by omega))
 · exact(degreeOf_mul_le ..).trans
    (Nat.add_le_add hR ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left 2 ha)))

private theorem norm_step(A B R a b N u:Pair K)(m:ℕ)
  (he:A^m*N=A*b^2-B*a*b+R*a^2):
  let a':=A*b-B*a
  let b':=A^(m+1)*u-R*a
  let N':=R*N+u*(A*(b'-R*a)-B*a')
  A^(m+1)*N'=A*b'^2-B*a'*b'+R*a'^2:=by
 dsimp only
 rw[pow_succ]
 linear_combination A*R*he

private theorem read_step(A B R a b u v G:K)(m:ℕ)
  (hr:A*v^2+B*v+R=0)(he:A^m*G=a*v+b):
  A^(m+1)*(G*v+u)=(A*b-B*a)*v+(A^(m+1)*u-R*a):=by
 rw[pow_succ]
 linear_combination A*v*he+a*hr

theorem reduce_many(A B R:Pair K)(h g:Fin 2→ℕ)
  (hA:∀i,degreeOf i A≤h i)(hB:∀i,degreeOf i B≤h i)
  (hR:∀i,degreeOf i R≤h i)(m:ℕ)(f:ℕ→ Pair K)
  (hf:∀j i,degreeOf i (f j)≤g i):
  ∃a b N:Pair K,(∀i,a.degreeOf i≤ m*h i+g i∧b.degreeOf i≤ m*h i+g i ∧
   N.degreeOf i≤(m+1)*h i+2*g i) ∧
   A^m*N=A*b^2-B*a*b+R*a^2 ∧
   ∀z t v:K,eval ![z,t] A*v^2+eval ![z,t] B*v+eval ![z,t] R=0 →
    eval ![z,t] A^m*read f (m+1) z t v=eval ![z,t] a*v+eval ![z,t] b:=by
 induction m generalizing f with
 | zero=>
  refine⟨f 1,f 0,A*(f 0)^2-B*(f 1)*(f 0)+R*(f 1)^2,?_,by simp,?_⟩
  · intro i
    simp only[Nat.zero_mul,Nat.zero_add,Nat.one_mul]
    exact⟨hf 1 i,hf 0 i,norm_degree (hA i) (hB i) (hR i) (hf 1 i) (hf 0 i)⟩
  · intro z t v _
    simp[read,Finset.sum_range_succ,add_comm]
 | succ m ih=>
  obtain⟨a,b,N,hdeg,hn,he⟩:=ih (fun j=>f (j+1)) (fun j=>hf (j+1))
  let a':=A*b-B*a
  let b':=A^(m+1)*(f 0)-R*a
  refine⟨a',b',R*N+f 0*(A*(b'-R*a)-B*a'),?_,
   norm_step A B R a b N (f 0) m hn,?_⟩
  · intro i
    exact step_degree (hA i) (hB i) (hR i) (hdeg i).1
     (hdeg i).2.1 (hdeg i).2.2 (hf 0 i)
  intro z t v hr
  rw[read_succ]
  simp only[a',b',map_sub,map_mul,map_pow]
  exact read_step _ _ _ _ _ _ _ _ _ hr (he z t v hr)

private theorem read_vanish{A B R a b N v:K}{m:ℕ}
  (hn:A≠0)(hr:A*v^2+B*v+R=0)
  (h:A^m*N=A*b^2-B*a*b+R*a^2)(hf:a*v+b=0):N=0:=by
 apply(mul_eq_zero.mp (show A^m*N=0 by
  rw[h]
  linear_combination (A*(b-a*v)-B*a)*hf+a^2*hr)).resolve_left (pow_ne_zero m hn)

end Reduction

open Reduction in
theorem reduce_three{n:ℕ}(A B R:Pair K)(F:MvPolynomial (Fin 3) K)
  (hA:A.degreeOf 0≤444∧A.degreeOf 1=0)
  (hB:B.degreeOf 0≤444∧B.degreeOf 1=0)
  (hR:R.degreeOf 0≤444∧R.degreeOf 1=0)
  (hF:F.degreeOf 0≤170*n+1∧F.degreeOf 1≤4*n∧F.degreeOf 2≤61*n):
  ∃a b N:Pair K,a.degreeOf 0≤27424*n+2∧a.degreeOf 1≤4*n ∧
   b.degreeOf 0≤27424*n+2∧b.degreeOf 1≤4*n ∧
   N.degreeOf 0≤27424*n+2∧N.degreeOf 1≤8*n ∧
   (∃m:ℕ,A^m*N=A*b^2-B*a*b+R*a^2) ∧
   ∀z t v:K,eval ![z,t] A≠0 →
    eval ![z,t] A*v^2+eval ![z,t] B*v+eval ![z,t] R=0 →
    (eval ![z,t,v] F=0↔eval ![z,t] a*v+eval ![z,t] b=0) ∧
    (eval ![z,t,v] F=0→eval ![z,t] N=0):=by
 let g:Fin 2→ℕ:= ![170*n+1,4*n]
 let h:Fin 2→ℕ:= ![444,0]
 have hf (j:ℕ) (i:Fin 2):degreeOf i (layer F j)≤g i:=by
  fin_cases i
  · exact(layer_degree F j).1.trans hF.1
  · exact(layer_degree F j).2.trans hF.2.1
 by_cases hn:n=0
 · subst n
   let b:=layer F 0
   have hb:b.degreeOf 0≤1:=(layer_degree F 0).1.trans hF.1
   have hb':b.degreeOf 1≤0:=(layer_degree F 0).2.trans hF.2.1
   refine⟨0,b,b^2,by simp,by simp,by omega,by omega,
    (degreeOf_pow_le ..).trans (by omega),(degreeOf_pow_le ..).trans (by omega),
    ⟨1,by simp⟩,?_⟩
   intro z t v _ _
   have he:eval ![z,t] b=eval ![z,t,v] F:=by
    simpa[Reduction.read,b] using layer_read F (m:=0) hF.2.2 z t v
   simp[he]
 let m:=61*n-1
 have hm:m+1=61*n:=by unfold m;omega
 obtain⟨a,b,N,hd,hN,hz⟩:=reduce_many A B R h g
  (by intro i;fin_cases i<;>simp[h,hA.1,hA.2])
  (by intro i;fin_cases i<;>simp[h,hB.1,hB.2])
  (by intro i;fin_cases i<;>simp[h,hR.1,hR.2])
  m (layer F) hf
 have h₀:=hd 0
 have h₁:=hd 1
 simp only[h,g,Matrix.cons_val_zero,Matrix.cons_val_one] at h₀ h₁
 refine⟨a,b,N,by omega,by omega,by omega,by omega,by omega,by omega,⟨m,hN⟩,?_⟩
 intro z t v hA' hr
 have he:=hz z t v hr
 rw[layer_read F (show F.degreeOf 2≤ m+1 by omega)] at he
 have hi:eval ![z,t,v] F=0↔eval ![z,t] a*v+eval ![z,t] b=0:=by
  rw[←he,mul_eq_zero]
  simp[pow_ne_zero m hA']
 refine⟨hi,fun hf'=>read_vanish (m:=m) hA' hr ?_ (hi.mp hf')⟩
 simpa only[map_mul,map_pow,map_add,map_sub] using congrArg (eval ![z,t]) hN

end Aster71.Plane.QuadTaylor
end
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 4500

noncomputable section
namespace Aster71.Plane.QuadTaylor.Branch
open Finset MvPolynomial
open scoped Classical
variable{K:Type} [Field K]{ι:Type*}
def Tests(Λ:Finset K)(I:Finset ι)(x v:K→K)(hit:ι→K→ Prop):Prop:=
 ∀Γ⊆Λ,1<Γ.card→ ∀S⊆I,S.card≤132162 →
  (∀i∈S, ∀z∈Γ,hit i z)→ ∀i∈I,(∃z∈Γ, ¬hit i z) →
  ∃F:MvPolynomial (Fin 3) K,F.degreeOf 0≤170*(132162-S.card)+1 ∧
   F.degreeOf 1≤4*(132162-S.card)∧F.degreeOf 2≤61*(132162-S.card) ∧
   ∀z∈Γ,hit i z↔eval ![z,x z,v z] F=0

theorem Tests.subset{Λ U:Finset K}{I:Finset ι}{x v:K→K}{hit:ι→K→ Prop}
  (hp:Tests Λ I x v hit)(hs:U⊆Λ):Tests U I x v hit:=
 fun Γ hΓ=>hp Γ (Subset.trans hΓ hs)

theorem project_nonsquare(Λ:Finset K)(I:Finset ι)(x v:K→K)(hit:ι→K→ Prop)
  (A B C:Pair K)
  (hdA:A.degreeOf 0≤444∧A.degreeOf 1=0)
  (hdB:B.degreeOf 0≤444∧B.degreeOf 1=0)
  (hdC:C.degreeOf 0≤444∧C.degreeOf 1=0)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hAA:∀z∈Λ,eval ![z,x z] A≠0)
  (hEq:∀z∈Λ,eval ![z,x z] A*v z^2+eval ![z,x z] B*v z+eval ![z,x z] C=0)
  (hpoly:Tests Λ I x v hit)
  (hn:¬ IsSquare (B^2-4*A*C))
  (hΔ:∀z∈Λ,(eval ![z,x z] B)^2-4*eval ![z,x z] A*eval ![z,x z] C≠0):
  Λ.card≤34500000000000000:=by
 refine greedy_bound Λ I x v hit A B C hN hA hd hAA hΔ hEq ?_
 rintro Γ hΓ hc S hs hcS hall i hi ⟨w,hw,hw'⟩
 obtain⟨F,h₀,h₁,h₂,test⟩:=hpoly Γ hΓ hc S hs hcS hall i hi ⟨w,hw,hw'⟩
 obtain⟨a,b,N,ha₀,ha₁,hb₀,hb₁,hN₀,hN₁,⟨m,hm⟩,ht⟩:=
  reduce_three (n:=132162-S.card) A B C F hdA hdB hdC ⟨h₀,h₁,h₂⟩
 have e (z:K) (hz:z∈Γ):=
  ht z (x z) (v z) (hAA z (hΓ hz)) (hEq z (hΓ hz))
 have hmiss:eval ![w,x w] a*v w+eval ![w,x w] b≠0:=
  fun h=>hw' ((test w hw).mpr ((e w hw).1.mpr h))
 refine⟨a,b,N,fun z hz=>(test z hz).trans (e z hz).1,
  fun z hz h=>(e z hz).2 ((test z hz).mp h),
  norm_ne hm hn (eval ![w,x w]) (hAA w (hΓ hw)) hmiss,?_,?_⟩
 · rw[←hm]
   exact dvd_mul_left _ _
 · rintro f (rfl|rfl)<;>constructor<;>omega

private theorem project_line(Λ:Finset K)(I:Finset ι)(x v:K→K)(hit:ι→K→ Prop)
  (A B C:Pair K)
  (hdA:A.degreeOf 0≤444∧A.degreeOf 1=0)
  (hdB:B.degreeOf 0≤444∧B.degreeOf 1=0)
  (hdC:C.degreeOf 0≤444∧C.degreeOf 1=0)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hAA:∀z∈Λ,eval ![z,x z] A≠0)
  (hEq:∀z∈Λ,eval ![z,x z] A*v z^2+eval ![z,x z] B*v z+eval ![z,x z] C=0)
  (hpoly:Tests Λ I x v hit)
  (D W:Pair K)
  (hdD:D.degreeOf 0≤444∧D.degreeOf 1=0)
  (hdW:W.degreeOf 0≤444∧W.degreeOf 1=0)
  (hn:∀z∈Λ,eval ![z,x z] D≠0)
  (he:∀z∈Λ,eval ![z,x z] D*v z=eval ![z,x z] W):
  Λ.card≤17000000000000000:=by
 refine linear_bound Λ I x hit hN hA hd ?_
 rintro Γ hΓ hc S hs hcS hall i hi ⟨w,hw,hw'⟩
 obtain⟨F,h₀,h₁,h₂,test⟩:=hpoly Γ hΓ hc S hs hcS hall i hi ⟨w,hw,hw'⟩
 obtain⟨a,b,N,ha₀,ha₁,hb₀,hb₁,hN₀,hN₁,⟨m,hm⟩,ht⟩:=
  reduce_three (n:=132162-S.card) A B C F hdA hdB hdC ⟨h₀,h₁,h₂⟩
 refine⟨a*W+D*b,?_,?_,?_⟩
 · refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))<;>omega
 · refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_))<;>omega
 · intro z hz
   rw[test z hz,(ht z (x z) (v z) (hAA z (hΓ hz)) (hEq z (hΓ hz))).1,
    map_add,map_mul,map_mul,←he z (hΓ hz)]
   rw[show eval ![z,x z] a*(eval ![z,x z] D*v z)+eval ![z,x z] D*eval ![z,x z] b =
      eval ![z,x z] D*(eval ![z,x z] a*v z+eval ![z,x z] b) by ring]
   simp only[mul_eq_zero,hn z (hΓ hz),false_or]

private theorem disc_width{A B C:Pair K}
  (hdA:A.degreeOf 0≤444∧A.degreeOf 1=0)
  (hdB:B.degreeOf 0≤444∧B.degreeOf 1=0)
  (hdC:C.degreeOf 0≤444∧C.degreeOf 1=0):
  (B^2-4*A*C).degreeOf 0≤888∧(B^2-4*A*C).degreeOf 1=0:=by
 have hd (i:Fin 2):
   (B^2-4*A*C).degreeOf i≤ max (2*B.degreeOf i) (A.degreeOf i+C.degreeOf i):=by
  have h₄:(4:Pair K).degreeOf i=0:=by
   rw[show(4:Pair K)=MvPolynomial.C (4:K) by rw[map_ofNat],degreeOf_C]
  refine(degreeOf_sub_le ..).trans (max_le_max ?_ ((degreeOf_mul_le ..).trans ?_))
  · exact degreeOf_pow_le ..
  · have h:=degreeOf_mul_le i (4:Pair K) A
    omega
 constructor
 · have:=hd 0;omega
 · have:=hd 1;omega

variable[NeZero (2:K)]

theorem project_square(Λ:Finset K)(I:Finset ι)(x v:K→K)(hit:ι→K→ Prop)
  (A B C:Pair K)
  (hdA:A.degreeOf 0≤444∧A.degreeOf 1=0)
  (hdB:B.degreeOf 0≤444∧B.degreeOf 1=0)
  (hdC:C.degreeOf 0≤444∧C.degreeOf 1=0)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hAA:∀z∈Λ,eval ![z,x z] A≠0)
  (hEq:∀z∈Λ,eval ![z,x z] A*v z^2+eval ![z,x z] B*v z+eval ![z,x z] C=0)
  (hpoly:Tests Λ I x v hit)
  (hn:IsSquare (B^2-4*A*C)):Λ.card≤34000000000000000:=by
 obtain⟨D,hD⟩:=hn
 obtain⟨h₀,h₁⟩:=disc_width hdA hdB hdC
 have hw:D.degreeOf 0≤444∧D.degreeOf 1=0:=by
  by_cases hz:D=0
  · simp[hz]
  · rw[hD,degreeOf_mul_eq hz hz] at h₀ h₁
    omega
 have hwA:(2*A).degreeOf 0≤444∧(2*A).degreeOf 1=0:=by
  have hz (i:Fin 2):(2:Pair K).degreeOf i=0:=by
   rw[show(2:Pair K)=MvPolynomial.C (2:K) by rw[map_ofNat],degreeOf_C]
  have h₀:=degreeOf_mul_le 0 (2:Pair K) A
  have h₁:=degreeOf_mul_le 1 (2:Pair K) A
  rw[hz] at h₀ h₁
  omega
 let S (W:Pair K):=Λ.filter (fun z=>eval ![z,x z] (2*A)*v z=eval ![z,x z] W)
 have bound (W:Pair K) (hwW:W.degreeOf 0≤444∧W.degreeOf 1=0):
   (S W).card≤17000000000000000:=by
  have hs:S W⊆Λ:=filter_subset .. 
  refine project_line (S W) I x v hit A B C hdA hdB hdC hN
   (fun z hz=>hA z (hs hz)) (fun z hz w hw=>hd z (hs hz) w (hs hw))
   (fun z hz=>hAA z (hs hz)) (fun z hz=>hEq z (hs hz))
   (hpoly.subset hs) (2*A) W hwA hwW ?_ (fun z hz=>(mem_filter.mp hz).2)
  intro z hz
  rw[map_mul,map_ofNat]
  exact mul_ne_zero (NeZero.ne _) (hAA z (hs hz))
 have hu:Λ⊆S (D-B) ∪ S (-D-B):=by
  intro z hz
  have hh:=congrArg (eval ![z,x z]) hD
  simp only[map_pow,map_mul,map_sub,map_ofNat] at hh
  let e:=eval ![z,x z]
  have hprod:(2*e A*v z+e B-e D)*(2*e A*v z+e B+e D)=0:=by
   unfold e
   linear_combination 4*eval ![z,x z] A*hEq z hz+hh
  rw[mem_union]
  rcases mul_eq_zero.mp hprod with h | h
  · left
    refine mem_filter.mpr ⟨hz,?_⟩
    rw[map_mul,map_ofNat,map_sub]
    unfold e at h
    linear_combination h
  · right
    refine mem_filter.mpr ⟨hz,?_⟩
    rw[map_mul,map_ofNat,map_sub,map_neg]
    unfold e at h
    linear_combination h
 have hsub (d:Pair K) (h:d.degreeOf 0≤444∧d.degreeOf 1=0):
   (d-B).degreeOf 0≤444∧(d-B).degreeOf 1=0:=by
  have h₀:=degreeOf_sub_le 0 d B
  have h₁:=degreeOf_sub_le 1 d B
  omega
 have hplus:=bound (D-B) (hsub D hw)
 have hminus:=bound (-D-B) (hsub (-D) (by simp only[degreeOf_neg];exact hw))
 exact(card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add hplus hminus))

private def line(i:Fin 2)(v:Fin 2→K):Pair K →+* Polynomial K:=
 eval₂Hom Polynomial.C (fun j=>if i=j then Polynomial.X else Polynomial.C (v j))

private theorem line_deg(i:Fin 2)(v:Fin 2→K)(P:Pair K):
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

theorem zero_count(Λ:Finset K)(x:K→K){P:Pair K}
  (hp:P≠0)(hw:P.degreeOf 1=0)
  (he:∀z∈Λ,eval ![z,x z] P=0):
  Λ.card≤P.degreeOf 0:=by
 let e:=line (K:=K) 0 0
 have hv {i:Fin 2} (hi:i∈P.vars):0=i:=by
  fin_cases i
  · rfl
  · exact False.elim ((mem_vars_iff_degreeOf_ne_zero.mp hi) hw)
 have hback:Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) (e P)=P:=by
  change ((Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)).comp e) P =
   (RingHom.id (Pair K)) P
  refine hom_congr_vars ?_ ?_ rfl
  · ext
    simp[e,line]
  · intro i hi _
    rw[←hv hi]
    simp[e,line]
 have hn:e P≠0:=by
  intro hz
  rw[hz,map_zero] at hback
  exact hp hback.symm
 refine le_trans ?_ (line_deg 0 0 P)
 change Λ.card≤(e P).natDegree
 apply Polynomial.card_le_degree_of_subset_roots
 intro z hz
 apply(Polynomial.mem_roots hn).mpr
 change (Polynomial.evalRingHom z).comp e P=0
 rw[←he z hz]
 refine hom_congr_vars ?_ ?_ rfl
 · ext
   simp[e,line]
 · intro i hi _
   rw[←hv hi]
   simp[e,line]

theorem project(Λ:Finset K)(I:Finset ι)(x v:K→K)(hit:ι→K→ Prop)
  (A B C:Pair K)
  (hdA:A.degreeOf 0≤444∧A.degreeOf 1=0)
  (hdB:B.degreeOf 0≤444∧B.degreeOf 1=0)
  (hdC:C.degreeOf 0≤444∧C.degreeOf 1=0)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178304≤(I.filter fun i=>hit i z).card)
  (hd:∀z∈Λ, ∀w∈Λ,z≠w→(I.filter fun i=>hit i z∧hit i w).card≤132162)
  (hAA:∀z∈Λ,eval ![z,x z] A≠0)
  (hEq:∀z∈Λ,eval ![z,x z] A*v z^2+eval ![z,x z] B*v z+eval ![z,x z] C=0)
  (hpoly:Tests Λ I x v hit):
  Λ.card≤34500000000000888:=by
 by_cases hs:IsSquare (B^2-4*A*C)
 · exact(project_square Λ I x v hit A B C hdA hdB hdC hN hA hd hAA hEq hpoly hs).trans
    (by decide)
 let Δ:=B^2-4*A*C
 have h₀:Δ≠0:=by
  intro hh
  exact hs ⟨0,by simpa using hh⟩
 let S:=Λ.filter fun z=>eval ![z,x z] Δ=0
 let U:=Λ.filter fun z=> ¬ eval ![z,x z] Δ=0
 have hS:S.card≤888:=by
  obtain⟨h₁,h₂⟩:=disc_width hdA hdB hdC
  exact(zero_count S x h₀ h₂ fun z hz=>(mem_filter.mp hz).2).trans h₁
 have hu:U⊆Λ:=filter_subset ..
 have hU:U.card≤34500000000000000:=by
  refine project_nonsquare U I x v hit A B C hdA hdB hdC hN
   (fun z h=>hA z (hu h)) (fun z h w k=>hd z (hu h) w (hu k))
   (fun z h=>hAA z (hu h)) (fun z h=>hEq z (hu h))
   (hpoly.subset hu) hs ?_
  intro z hz
  have:eval ![z,x z] Δ≠0:=(mem_filter.mp hz).2
  simpa only[Δ,map_pow,map_mul,map_sub,map_ofNat] using this
 have ht:S.card+U.card=Λ.card:=card_filter_add_card_filter_not ..
 omega

end Aster71.Plane.QuadTaylor.Branch
end
