import Mathlib.Tactic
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

