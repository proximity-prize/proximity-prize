import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

section PackCramerForm
set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1300000
noncomputable section
namespace Koala29.Cramer
open scoped Classical

/-- A linear jet with seeds S and S^p has unique highest-jet coefficients
when the first seed has degree less than p. -/
theorem linear_form {E : Type} [Field E] {p a b : ℕ} (H : MvPolynomial (Fin 5) E)
    (hap : a < p)
    (h : ∀ d ∈ H.support, d 0 + d 1 + d 2 ≤ 1 ∧ d 3 ≤ a ∧ d 4 ≤ b)
    (hw : ∃ d ∈ H.support, d 2 = 1) :
    ∃ A B C D : Polynomial E, A ≠ 0 ∧ A.natDegree ≤ a+p*b ∧
      B.natDegree ≤ a+p*b ∧ C.natDegree ≤ a+p*b ∧ D.natDegree ≤ a+p*b ∧
      ∀ x : Fin 5 → E, x 4 = (x 3)^p → MvPolynomial.aeval x H =
        A.eval (x 3) * x 2 + B.eval (x 3) * x 1 + C.eval (x 3) * x 0 + D.eval (x 3) := by
  let q (P : (Fin 5 →₀ ℕ) → Prop) [DecidablePred P] : Polynomial E :=
    ∑ d ∈ H.support.filter P, Polynomial.monomial (d 3 + p*d 4) (H.coeff d)
  have hd (P : (Fin 5 →₀ ℕ) → Prop) [DecidablePred P] : (q P).natDegree ≤ a+p*b := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
    obtain ⟨_,hs,ht⟩ := h d (Finset.mem_filter.mp hd).1
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add hs (Nat.mul_le_mul_left p ht))
  refine ⟨q (fun d => d 2 = 1), q (fun d => d 1 = 1), q (fun d => d 0 = 1),
    q (fun d => d 0 + d 1 + d 2 = 0), ?_, hd _, hd _, hd _, hd _, ?_⟩
  · obtain ⟨m,hm,hm₂⟩ := hw
    have key : (q (fun d => d 2 = 1)).coeff (m 3 + p*m 4) = H.coeff m := by
      unfold q
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
      · exact Polynomial.coeff_monomial_same _ _
      · intro d hd hne
        obtain ⟨hd,hd₂⟩ := Finset.mem_filter.mp hd
        apply Polynomial.coeff_monomial_of_ne
        intro he
        have hd' := h d hd
        have hm' := h m hm
        have hs : m 3 = d 3 := by
          have he' := congrArg (fun t => t % p) he
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hm'.2.1.trans_lt hap), Nat.mod_eq_of_lt (hd'.2.1.trans_lt hap)] at he'
        rw [hs] at he
        have ht : m 4 = d 4 := Nat.mul_left_cancel (show 0 < p by omega) (Nat.add_left_cancel he)
        apply hne
        ext i
        fin_cases i
        · change d 0 = m 0
          omega
        · change d 1 = m 1
          omega
        · change d 2 = m 2
          omega
        · change d 3 = m 3
          omega
        · change d 4 = m 4
          omega
      · exact fun hn => False.elim (hn (Finset.mem_filter.mpr ⟨hm,hm₂⟩))
    intro he
    rw [he,Polynomial.coeff_zero] at key
    exact MvPolynomial.mem_support_iff.mp hm key.symm
  · intro x hx
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq']
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_filter,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Fin.prod_univ_five]
    have hh := (h d hd).1
    have hp : (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
        (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) := by omega
    rcases hp with ⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩ <;>
      simp [h₀,h₁,h₂,hx,pow_add,pow_mul] <;> ring

end Koala29.Cramer
end
end
#print axioms Koala29.Cramer.linear_form
end PackCramerForm

section PackCramer
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2700000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical

def price : ℕ → ℚ → ℚ
  | 0, _ => 0
  | k+1, x => (83839*x + (129842+x)*price k x) / (46003+x)

theorem price_mono {x y : ℚ} (hx : 0 ≤ x) (hy : x ≤ y) {k : ℕ} (hk : k ≤ 2) :
    price k x ≤ price k y := by
  have h₁ : 0 < 46003+x := by linarith
  have h₂ : 0 < 46003+y := by linarith
  have h₃ := hx.trans hy
  have h₄ := sub_nonneg.mpr hy
  interval_cases k
  · simp [price]
  · simp only [price,mul_zero,add_zero]
    rw [div_le_div_iff₀ h₁ h₂]
    linarith
  · simp only [price,mul_zero,add_zero]
    field_simp
    linarith only [h₄,mul_nonneg h₄ hx, mul_nonneg h₄ h₃,
      mul_nonneg (mul_nonneg h₄ hx) h₃]

theorem price_low {x : ℚ} (hx : 2 ≤ x) {k : ℕ} (hk : k < 3) :
    1 ≤ price (k+1) x := by
  have hp : 0 ≤ price k x := (show 0 ≤ price k 0 by
    interval_cases k <;> norm_num [price]).trans (price_mono (by norm_num) (by linarith) (by omega))
  rw [price,le_div_iff₀ (by linarith)]
  linarith only [hx,mul_nonneg (show 0 ≤ 129842+x by linarith) hp]

theorem price_high {x : ℚ} (hx : 0 ≤ x) (hy : x ≤ 132302) {k : ℕ} (hk : k ≤ 3) :
    price k x ≤ 300000 := by
  by_cases hk₂ : k ≤ 2
  · apply (price_mono hx hy hk₂).trans
    interval_cases k <;> norm_num [price]
  have h₁ : 0 < 46003+x := by linarith
  rw [show k = 3 by omega]
  simp only [price,mul_zero,add_zero]
  field_simp
  have hq := mul_nonneg (show 0 ≤ 48483*x + 3962313135 by linarith) (sq_nonneg (x-70000))
  linarith only [hx,hq]

def bonus (k j : ℕ) := price k (132302 - (j : ℚ))
theorem bonus_mono {k i j : ℕ} (hk : k < 3) (hi : i ≤ j) (hj : j ≤ 132300) :
    bonus k j ≤ bonus k i := by
  have h₁ : (i : ℚ) ≤ j := by exact_mod_cast hi
  have h₂ : (j : ℚ) ≤ 132300 := by exact_mod_cast hj
  exact price_mono (by linarith) (by linarith) (by omega)

theorem recurrence {k j : ℕ} (hj : j ≤ 132300) :
    (262144-(j:ℚ)) * bonus k j + 83839 * (132302-j) =
      (178305-(j:ℚ)) * bonus (k+1) j := by
  have h₂ : (j : ℚ) ≤ 132300 := by exact_mod_cast hj
  unfold bonus
  rw [price]
  have h₁ : 0 < 46003+(132302-(j:ℚ)) := by linarith
  field_simp
  ring

theorem charge {k j u s : ℕ} (hj : j ≤ 132300) (hu : u ≤ (132302-j)*s) :
    ((262144-j:ℕ):ℚ) * (u + bonus k j * s) ≤
    ((178305-j:ℕ):ℚ) * (u + bonus (k+1) j * s) := by
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  have h : (u : ℚ) ≤ (132302-j) * s := by
    have h₀ : (u:ℚ) ≤ ((132302-j:ℕ):ℚ) * (s:ℚ) := by exact_mod_cast hu
    rw [Nat.cast_sub (by omega)] at h₀
    exact h₀
  linarith only [h,congrArg (fun z : ℚ => z*s) (recurrence (k:=k) hj)]

variable {α ι : Type*} {T G : Finset α} {I J : Finset ι}
variable {k j₀ e t : ℕ} {hit : α → ι → Prop}

def Node (hit : α → ι → Prop) (I : Finset ι) (e : ℕ) :
    ℕ → Finset α → ℕ → ℕ → Prop
  | 0, T, t, _ => T.card ≤ t
  | k+1, T, t, j₀ => ∃ G : Finset α, G ⊆ T ∧ T.card ≤ G.card+t ∧
      (G.card ≤ 1 ∨ ∃ J : Finset ι, J ⊆ I ∧ j₀ ≤ J.card ∧ J.card ≤ 132300 ∧
        ∀ i ∈ I \ J, ∃ u : ℕ, u + T.card ≤ t + G.card ∧ u ≤ (132302-J.card)*e ∧
          Node hit I e k (G.filter fun z => hit z i) u J.card)

private theorem incidence (hn : I.card = 262144) (hJ : J ⊆ I)
    (hm : ∀ z ∈ G, 178305 ≤ (I.filter (hit z)).card)
    {c : ℚ} (hc : ∀ i ∈ I \ J, ((G.filter fun z => hit z i).card : ℚ) ≤ c) :
    ((178305-J.card:ℕ):ℚ)*G.card ≤ ((262144-J.card:ℕ):ℚ)*c := by
  have row (z : α) (hz : z ∈ G) :
      178305-J.card ≤ ((I \ J).filter (hit z)).card := by
    have hinc : I.filter (hit z) ⊆ ((I \ J).filter (hit z)) ∪ J := by
      intro i hi
      obtain ⟨hi,hh⟩ := mem_filter.mp hi
      by_cases h : i ∈ J
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,h⟩,hh⟩)
    have h := (hm z hz).trans ((card_le_card hinc).trans (card_union_le _ _))
    omega
  have hsum : (178305-J.card)*G.card ≤ ∑ i ∈ I \ J, (G.filter fun z => hit z i).card := calc
    _ = ∑ _ ∈ G, (178305-J.card) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ G, ((I \ J).filter (hit z)).card := sum_le_sum row
    _ = ∑ i ∈ I \ J, (G.filter fun z => hit z i).card := by
      simp only [card_filter]
      rw [sum_comm]
  have he : ((178305-J.card:ℕ):ℚ)*G.card ≤
      ∑ i ∈ I \ J, ((G.filter fun z => hit z i).card : ℚ) := by exact_mod_cast hsum
  apply he.trans
  simpa only [sum_const,nsmul_eq_mul,card_sdiff_of_subset hJ,hn] using
    (sum_le_sum hc : ∑ i ∈ I \ J, ((G.filter fun z => hit z i).card : ℚ) ≤ ∑ _ ∈ I \ J, c)

def limit (k j : ℕ) := if k=3 then (300000:ℚ) else bonus k j

private theorem basic {k j i : ℕ} (hk : k < 3) (hj : j ≤ 132300) (hi : i ≤ j) :
    bonus (k+1) j ≤ limit (k+1) i := by
  unfold limit
  split
  · have h : (j : ℚ) ≤ 132300 := by exact_mod_cast hj
    exact price_high (by linarith) (by linarith [(Nat.cast_nonneg (α:=ℚ) j)]) (by omega)
  · exact bonus_mono (by omega) hi hj

theorem count (hn : I.card = 262144) (he : 0 < e)
    (hk : k ≤ 3) (hj : j₀ ≤ 132300)
    (hm : ∀ z ∈ T, 178305 ≤ (I.filter (hit z)).card)
    (h : Node hit I e k T t j₀) :
    (T.card : ℚ) ≤ t + limit k j₀ * e := by
  induction k generalizing T t j₀ with
  | zero =>
    simp only [Node] at h
    simp [limit,bonus,price]
    exact_mod_cast h
  | succ k ih =>
    have hk' : k < 3 := by omega
    rw [Node] at h
    obtain ⟨G,hG,hgood,hr⟩ := h
    have he' : (1:ℚ) ≤ e := by exact_mod_cast he
    rcases hr with hsmall | ⟨J,hJ,hu,hv,hnodes⟩
    · have h : (j₀:ℚ) ≤ 132300 := by exact_mod_cast hj
      have h₁ : 1 ≤ limit (k+1) j₀ :=
        (price_low (by linarith : 2 ≤ 132302 - (j₀:ℚ)) hk').trans (basic hk' hj le_rfl)
      have ht : (T.card : ℚ) ≤ t + 1 := by exact_mod_cast (show T.card ≤ t+1 by omega)
      linarith only [ht,one_le_mul_of_one_le_of_one_le h₁ he']
    let u := min (t+G.card-T.card) ((132302-J.card)*e)
    have h₀ : u ≤ (132302-J.card)*e := min_le_right .. 
    have h₁ : u + T.card ≤ t + G.card := by unfold u;omega
    have h₂ (i : ι) (hi : i ∈ I \ J) :
        ((G.filter fun z => hit z i).card : ℚ) ≤ (u:ℚ) + bonus k J.card * e := by
      obtain ⟨v,hv₁,hv₂,hn'⟩ := hnodes i hi
      have hv₃ : v ≤ u := by unfold u;omega
      have hq := ih hk'.le hv (fun z hz => hm z (hG (mem_filter.mp hz).1)) hn'
      rw [limit,if_neg hk'.ne] at hq
      exact hq.trans (add_le_add (by exact_mod_cast hv₃) le_rfl)
    have hs := incidence hn hJ (fun z hz => hm z (hG hz)) h₂
    have hp : 0 < ((178305-J.card:ℕ):ℚ) := by exact_mod_cast (show 0 < 178305-J.card by omega)
    have hv' := le_of_mul_le_mul_left (hs.trans (charge hv h₀)) hp
    have hu' : (u:ℚ)+T.card ≤ (t:ℚ)+G.card := by exact_mod_cast h₁
    have hh := mul_le_mul_of_nonneg_right (basic hk' hv hu) (Nat.cast_nonneg (α:=ℚ) e)
    linarith only [hu',hh,hv']

theorem capped (hn : I.card = 262144) (he : 0 < e) (hk : k ≤ 3)
    (hm : ∀ z ∈ T, 178305 ≤ (I.filter (hit z)).card)
    (ht : t ≤ 132302*e) (h : Node hit I e k T t 0) :
    T.card ≤ 432302*e := by
  have h₁ := count hn he hk (by decide) hm h
  have h₂ : limit k 0 ≤ 300000 := by
    unfold limit
    split
    · exact le_rfl
    · exact price_high (by norm_num) (by norm_num) hk
  have h₃ : (t : ℚ) ≤ 132302*(e:ℚ) := by exact_mod_cast ht
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℚ) e)
  have h₅ : (T.card : ℚ) ≤ 432302*(e:ℚ) := by linarith only [h₁,h₃,h₄]
  exact_mod_cast h₅

theorem bill {a b : ℕ} (h : T.card ≤ 432302*(a+2130706433*b)) :
    T.card ≤ 500000*a + 1000000000000000*b := by omega

end Koala29.Cramer
end
end PackCramer

section PackCramerRank
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2700000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
variable {α ι : Type*} {T G : Finset α} {I J : Finset ι}
variable {k j₀ e t : ℕ} {hit : α → ι → Prop}

/-- The integer rank function records the original affine equations and the
constant hit rows indexed by the current node. -/
structure Rule (hit : α → ι → Prop) (I : Finset ι) (e D : ℕ)
    (rank : Finset ι → α → ℕ) (U : Finset α) : Prop where
  grow : ∀ S i z, rank S z ≤ rank (insert i S) z ∧ rank (insert i S) z ≤ rank S z + 1
  flat : ∀ S W i z, S ⊆ W → rank (insert i S) z = rank S z →
    rank (insert i W) z = rank W z
  proper : ∀ S ⊆ I, ∀ z ∈ U, (∀ i ∈ S, hit z i) → rank S z < D
  stable : ∀ S ⊆ I, ∀ z ∈ U, (∀ i ∈ S, hit z i) → ∀ i ∈ I,
    rank (insert i S) z = rank S z → hit z i
  unique : ∀ S ⊆ I, ∀ G ⊆ U, (∀ z ∈ G, ∀ i ∈ S, hit z i) →
    1 < G.card → S.card ≤ 132300
  minor : ∀ S ⊆ I, S.card ≤ 132301 → ∀ z ∈ U, ∀ B ⊆ U,
    (∀ x ∈ B, rank S x < rank S z) → B.card ≤ (132302-S.card)*e

variable {D : ℕ} {rank : Finset ι → α → ℕ} {U S₀ B : Finset α}
variable {S P : Finset ι}


private theorem rank_eq (h : Rule hit I e D rank U) (z : α)
    (hP : S ⊆ P) (hJ : S ⊆ J)
    (hs : ∀ i ∈ J, rank (insert i S) z = rank S z) :
    rank (P ∪ J) z = rank P z := by
  suffices ∀ A : Finset ι, A ⊆ J → rank (P ∪ A) z = rank P z from this J (Subset.refl _)
  intro A
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    intro hA
    rw [union_insert,h.flat S _ a z (hP.trans subset_union_left) (hs a (hA (mem_insert_self _ _)))]
    exact ih ((subset_insert ..).trans hA)

private theorem rank_enlarge (h : Rule hit I e D rank U)
    (hJ : S ⊆ J) (hG : ∀ z ∈ G, ∀ i ∈ J, rank (insert i S) z = rank S z)
    (a : ι) (z : α) (hz : z ∈ G) :
    rank (insert a J) z = rank (insert a S) z := by
  have e := rank_eq h z (subset_insert a S) hJ (hG z hz)
  rwa [insert_union,union_eq_right.mpr hJ] at e


private theorem drop_bound (h : Rule hit I e D rank U) {r : ℕ}
    (hs : S ⊆ I) (hn : S.card ≤ 132301)
    (hw : ∃ z ∈ U, rank S z = r)
    (hB : B ⊆ U) (hT : T ⊆ U) (hdis : Disjoint B T)
    (hrB : ∀ z ∈ B, rank S z < r) (hrT : ∀ z ∈ T, rank S z < r) :
    B.card + T.card ≤ (132302-S.card)*e := by
  obtain ⟨z,hz,hr⟩ := hw
  rw [← card_union_of_disjoint hdis]
  apply h.minor S hs hn z hz _ (union_subset hB hT)
  rw [hr]
  intro x hx
  exact (mem_union.mp hx).elim (hrB x) (hrT x)

private theorem assemble (h : Rule hit I e D rank U) (k r : ℕ)
    (hd : r+k = D) (hs : S ⊆ I) (hn : S.card ≤ 132301)
    (hw : ∃ z ∈ U, rank S z = r)
    (hB : B ⊆ U) (hT : T ⊆ U) (hdis : Disjoint B T)
    (hrB : ∀ z ∈ B, rank S z < r) (hrT : ∀ z ∈ T, rank S z ≤ r)
    (hh : ∀ z ∈ T, ∀ i ∈ S, hit z i)
    (hp : P ⊆ I)
    (hP : ∀ z ∈ T, ∀ i ∈ P, rank (insert i S) z = rank S z)
    (ht : (132302-S.card)*e ≤ t+B.card) :
    Node hit I e k T t P.card := by
  induction k generalizing r S T B P t with
  | zero =>
    rw [Node]
    have ha := drop_bound h hs hn hw hB hT hdis hrB
      (fun z hz => (h.proper S hs z (hT hz) (hh z hz)).trans_eq (by omega))
    omega
  | succ k ih =>
    let G := T.filter fun z => rank S z = r
    let E := T \ G
    have hGT : G ⊆ T := filter_subset _ _
    have hET : E ⊆ T := sdiff_subset
    have hrG (z : α) (hz : z ∈ G) : rank S z = r := (mem_filter.mp hz).2
    have hrE (z : α) (hz : z ∈ E) : rank S z < r :=
      lt_of_le_of_ne (hrT z (hET hz)) (fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hET hz,h⟩))
    have hBE : Disjoint B E := hdis.mono_right hET
    have hbound := drop_bound h hs hn hw hB (hET.trans hT) hBE hrB hrE
    have hcard : T.card = E.card + G.card := (card_sdiff_add_card_eq_card hGT).symm
    have hcost : E.card ≤ t := by omega
    rw [Node]
    refine ⟨G,hGT,by omega,?_⟩
    by_cases hsmall : G.card ≤ 1
    · exact Or.inl hsmall
    let J := I.filter fun i => ∀ z ∈ G, rank (insert i S) z = rank S z
    have hJI : J ⊆ I := filter_subset _ _
    have hPJ : P ⊆ J := fun i hi =>
      mem_filter.mpr ⟨hp hi,fun z hz => hP z (hGT hz) i hi⟩
    have hSJ : S ⊆ J := fun i hi =>
      mem_filter.mpr ⟨hs hi,fun _ _ => by rw [insert_eq_of_mem hi]⟩
    have hflat (z : α) (hz : z ∈ G) (i : ι) (hi : i ∈ J) :
        rank (insert i S) z = rank S z := (mem_filter.mp hi).2 z hz
    have hall (z : α) (hz : z ∈ G) (i : ι) (hi : i ∈ J) : hit z i :=
      h.stable S hs z (hT (hGT hz)) (hh z (hGT hz)) i (hJI hi) (hflat z hz i hi)
    have hJ := h.unique J hJI G (hGT.trans hT) hall (by omega)
    refine Or.inr ⟨J,hJI,card_le_card hPJ,hJ,?_⟩
    intro i hi
    obtain ⟨hiI,hiJ⟩ := mem_sdiff.mp hi
    have hfail : ¬ ∀ z ∈ G, rank (insert i S) z = rank S z :=
      fun he => hiJ (mem_filter.mpr ⟨hiI,he⟩)
    push Not at hfail
    obtain ⟨w,hwG,hwne⟩ := hfail
    have hwU : w ∈ U := hT (hGT hwG)
    have hwr : rank (insert i S) w = r+1 := by
      have := h.grow S i w
      have := hrG w hwG
      omega
    let V := G.filter fun z => hit z i
    have hVG : V ⊆ G := filter_subset _ _
    have hVU : V ⊆ U := (hVG.trans hGT).trans hT
    have hVI (z : α) (hz : z ∈ V) : hit z i := (mem_filter.mp hz).2
    have hnext (z : α) (hz : z ∈ V) : rank (insert i S) z ≤ r+1 :=
      (h.grow S i z).2.trans_eq (by rw [hrG z (hVG hz)])
    have hits (z : α) (hz : z ∈ V) (a : ι) (ha : a ∈ insert i J) : hit z a := by
      rcases mem_insert.mp ha with rfl|ha
      · exact hVI z hz
      exact hall z (hVG hz) a ha
    by_cases fresh : (132302-J.card)*e ≤ t-E.card
    · refine ⟨(132302-J.card)*e,by omega,le_rfl,?_⟩
      have hjcard := card_insert_le i J
      have hlarge := rank_enlarge h hSJ hflat i
      have hmono : J.card ≤ (insert i J).card := card_le_card (subset_insert ..)
      exact ih (B:=∅) (S:=insert i J) (T:=V) (P:=J) (r+1) (by omega)
        (insert_subset hiI hJI) (by omega)
        ⟨w,hwU,(hlarge w hwG).trans hwr⟩ (empty_subset _) hVU (by simp)
        (by simp) (fun z hz => (hlarge z (hVG hz)).trans_le (hnext z hz))
        hits hJI (fun z hz a ha => by rw [insert_eq_of_mem (mem_insert_of_mem ha)])
        (by rw [card_empty,add_zero]; exact Nat.mul_le_mul_right e (by omega))
    refine ⟨t-E.card,by omega,by omega,?_⟩
    have hscard := card_insert_le i S
    have hsmono : S.card ≤ J.card := card_le_card hSJ
    have hnew : Disjoint (B ∪ E) V := by
      rw [disjoint_union_left]
      exact ⟨hdis.mono_right (hVG.trans hGT),Finset.sdiff_disjoint.mono_right hVG⟩
    have hdrop (z : α) (hz : z ∈ B ∪ E) : rank (insert i S) z < r+1 := by
      have he := (mem_union.mp hz).elim (hrB z) (hrE z)
      exact lt_of_le_of_lt (h.grow _ _ _).2 (Nat.succ_lt_succ he)
    have hbnd : (132302-(insert i S).card)*e ≤ t-E.card+(B∪E).card := by
      rw [card_union_of_disjoint hBE]
      have hmono : S.card ≤ (insert i S).card := card_le_card (subset_insert ..)
      exact (Nat.mul_le_mul_right e (show 132302-(insert i S).card ≤ 132302-S.card by omega)).trans
        (by omega)
    exact ih (B:=B∪E) (S:=insert i S) (T:=V) (P:=J) (r+1) (by omega)
      (insert_subset hiI hs) (by omega)
      ⟨w,hwU,hwr⟩ (union_subset hB (hET.trans hT)) hVU hnew hdrop hnext
      (fun z hz a ha => hits z hz a ((insert_subset_insert i hSJ) ha)) hJI
      (fun z hz a ha => h.flat S _ a z (subset_insert ..) (hflat z (hVG hz) a ha))
      hbnd

theorem Rule.card (h : Rule hit I e D rank U)
    (hn : I.card = 262144) (he : 0 < e)
    (hm : ∀ z ∈ U, 178305 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3) :
    U.card ≤ 432302*e := by
  by_cases hz : U = ∅
  · rw [hz,card_empty]
    exact Nat.zero_le _
  obtain ⟨z,hz,hmax⟩ := exists_max_image U (rank ∅) (nonempty_iff_ne_empty.mpr hz)
  have hp := h.proper ∅ (empty_subset _) z hz (by simp)
  let r := rank ∅ z
  have hk : D-r ≤ 3 := by have := hbase z hz;unfold r;omega
  refine capped hn he hk hm (t:=132302*e) le_rfl ?_
  exact assemble h (S:=∅) (T:=U) (P:=∅) (B:=∅) (D-r) r
    (Nat.add_sub_of_le hp.le) (empty_subset _) (by simp)
    ⟨z,hz,rfl⟩ (empty_subset _) (Subset.refl _) (by simp) (by simp) hmax
    (by simp) (empty_subset _) (by simp) (by simp)


theorem Rule.total (h : Rule hit I e D rank U)
    (hn : I.card = 262144) (he : 0 < e)
    (hm : ∀ z ∈ U, 178305 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3)
    (ha : T.card ≤ U.card + e) :
    T.card ≤ 432303 * e := by
  have hq := h.card hn he hm hbase
  omega

theorem Rule.pay {a b : ℕ} (h : Rule hit I (a+2130706433*b) D rank U)
    (hn : I.card = 262144) (he : 0 < a+2130706433*b)
    (hm : ∀ z ∈ U, 178305 ≤ (I.filter (hit z)).card)
    (hbase : ∀ z ∈ U, D ≤ rank ∅ z + 3)
    (ha : T.card ≤ U.card + (a+2130706433*b)) :
    T.card ≤ 500000*a + 1000000000000000*b := by
  have hq := h.total hn he hm hbase ha
  omega

end Koala29.Cramer
end
end PackCramerRank

section PackRows
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1400000
noncomputable section
namespace Koala29.Cramer
open Finset
open scoped Classical
/-- Rank of the original affine equations together with the selected hit rows. -/
def rowRank (F : Type*) [Field F] {α κ ι V : Type*} [AddCommGroup V] [Module F V]
    (original : α → κ → V) (hitRow : ι → V) (S : Finset ι) (z : α) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range (original z) ∪ hitRow '' (S : Set ι)))

section
variable {F α κ ι V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [AddCommGroup W] [Module F W] {I : Finset ι} {U : Finset α}
  {e : ℕ} {hit : α → ι → Prop}
variable (original : α → κ → V) (hitRow : ι → V)

private def rowSpace (F : Type*) [Field F] [Module F V] (original : α → κ → V)
    (hitRow : ι → V) (S : Finset ι) (z : α) : Submodule F V :=
  Submodule.span F (Set.range (original z) ∪ hitRow '' (S : Set ι))

theorem rowRank_empty (F : Type*) [Field F] [Module F V] (z : α) :
    rowRank F original hitRow ∅ z =
    Module.finrank F (Submodule.span F (Set.range (original z))) := by
  have he : ((∅ : Finset ι) : Set ι) = ∅ := by ext; simp
  rw [rowRank,he,Set.image_empty,Set.union_empty]

private theorem rowRank_insert (F : Type*) [Field F] [Module F V] [FiniteDimensional F V]
    (S : Finset ι) (i : ι) (z : α) :
    rowRank F original hitRow (insert i S) z =
      if hitRow i ∈ rowSpace F original hitRow S z then rowRank F original hitRow S z
      else rowRank F original hitRow S z + 1 := by
  change Module.finrank F (rowSpace F original hitRow (insert i S) z) = _
  have he : rowSpace F original hitRow (insert i S) z =
      rowSpace F original hitRow S z ⊔ Submodule.span F {hitRow i} := by
    unfold rowSpace
    rw [coe_insert,Set.image_insert_eq,Set.union_insert,Submodule.span_insert,sup_comm]
  rw [he]
  split
  · next h => rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]; rfl
  · next h => exact Submodule.finrank_sup_span_singleton h

private theorem rowRank_flat (F : Type*) [Field F] [Module F V] [FiniteDimensional F V]
    (S : Finset ι) (i : ι) (z : α) :
    rowRank F original hitRow (insert i S) z = rowRank F original hitRow S z ↔
      hitRow i ∈ rowSpace F original hitRow S z := by
  rw [rowRank_insert]
  split <;> simp_all

/-- A nonzero solution functional annihilates every selected row. -/
theorem row_rule (test : α → V →ₗ[F] W) (hne : ∀ z ∈ U, test z ≠ 0)
    (horig : ∀ z ∈ U, ∀ r, test z (original z r) = 0)
    (hiff : ∀ z ∈ U, ∀ i ∈ I, hit z i ↔ test z (hitRow i) = 0)
    (hu : ∀ S ⊆ I, ∀ G ⊆ U, (∀ z ∈ G, ∀ i ∈ S, hit z i) →
      1 < G.card → S.card ≤ 132300)
    (hm : ∀ S ⊆ I, S.card ≤ 132301 → ∀ z ∈ U, ∀ B ⊆ U,
      (∀ x ∈ B, rowRank F original hitRow S x < rowRank F original hitRow S z) →
      B.card ≤ (132302-S.card)*e) :
    Rule hit I e (Module.finrank F V) (rowRank F original hitRow) U := by
  have hker : ∀ S ⊆ I, ∀ z ∈ U, (∀ i ∈ S, hit z i) →
      rowSpace F original hitRow S z ≤ LinearMap.ker (test z) := by
    intro S hS z hz hh
    apply Submodule.span_le.mpr
    rintro _ (⟨r,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact horig z hz r
    · exact (hiff z hz i (hS hi)).mp (hh i hi)
  refine ⟨?_,?_,?_,?_,hu,hm⟩
  · intro S i z
    rw [rowRank_insert]
    split <;> omega
  · intro S T i z hST heq
    apply (rowRank_flat ..).mpr
    have hle : rowSpace F original hitRow S z ≤ rowSpace F original hitRow T z :=
      Submodule.span_mono (Set.union_subset_union_right _ (Set.image_mono hST))
    exact hle ((rowRank_flat ..).mp heq)
  · intro S hS z hz hh
    apply Submodule.finrank_lt
    intro he
    apply hne z hz
    apply LinearMap.ker_eq_top.mp
    exact top_unique (he ▸ hker S hS z hz hh)
  · intro S hS z hz hh i hi heq
    apply (hiff z hz i hi).mpr
    exact hker S hS z hz hh ((rowRank_flat ..).mp heq)
end

end Koala29.Cramer
end
end PackRows
