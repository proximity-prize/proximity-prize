import ProximityPrize.SubmissionLower.RelayProjection66

/-! Secants of the finite mixed counts for non-top factors. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 32000
namespace RelayCaps66
open Finset
open scoped BigOperators
open RelayCap66Quotient (jointSlots)
open Contact83TaperBudget (sumRange sumRange_eq)

def fee (y b j u n : ℕ) := jointSlots (n*j/2) (min 4550 (n*b)) (y+1-n*u)
def bill (y b j u l : ℕ) := 1338 * sumRange (fun k => fee y b j u (1+k)) l
def ceiling (y r : ℕ) : Prop :=
  (y ≤ 8400 → (8400-y)*11579496426801321984 + (y-6820)*14437516057857364992 < 1580*r) ∧
  (8400 ≤ y → y ≤ 10300 →
    (10300-y)*14437516057857364992 + (y-8400)*19874120932069401600 < 1900*r) ∧
  (10300 ≤ y →
    (13700-y)*19874120932069401600 + (y-10300)*30473046430469907456 < 3400*r)

instance (y r : ℕ) : Decidable (ceiling y r) := by unfold ceiling; infer_instance

private theorem convex_seed (x y z u : ℕ) (hx : x ≤ y) (hz : y ≤ z) :
    (z-x)*(y+1-u) ≤ (z-y)*(x+1-u) + (y-x)*(z+1-u) := by
  by_cases hu : y+1 ≤ u
  · rw [Nat.sub_eq_zero_of_le hu, Nat.mul_zero]
    exact Nat.zero_le _
  have e : (z-x)*(y+1) = (z-y)*(x+1) + (y-x)*(z+1) := by
    zify [hx,hz,hx.trans hz]
    ring
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,e]
  have h : (z-x)*u = (z-y)*u + (y-x)*u := by rw [← Nat.add_mul,show z-y+(y-x)=z-x by omega]
  rw [h]
  omega

private theorem convex_bill (x y z b j u l : ℕ) (hx : x ≤ y) (hz : y ≤ z) :
    (z-x)*bill y b j u l ≤ (z-y)*bill x b j u l + (y-x)*bill z b j u l := by
  unfold bill
  rw [Nat.mul_left_comm (z-x), Nat.mul_left_comm (z-y), Nat.mul_left_comm (y-x),
    ← Nat.mul_add]
  apply Nat.mul_le_mul_left
  rw [sumRange_eq,sumRange_eq,sumRange_eq,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  simp only [fee, jointSlots, ← Nat.mul_assoc]
  rw [← Nat.add_mul,← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (convex_seed x y z _ hx hz))

structure Test (b j u l : ℕ) : Prop where
  tail : 6820 < (1+l)*b ∨ 2270 < (1+l)*j ∨ 13700 < (1+l)*u
  p : bill 6820 b j u l ≤ 11579496426801321984
  q : bill 8400 b j u l ≤ 14437516057857364992
  v : bill 10300 b j u l ≤ 19874120932069401600
  w : bill 13700 b j u l ≤ 30473046430469907456

theorem Test.lt {y r b j u l : ℕ} (t : Test b j u l)
    (lo : 6820 ≤ y) (hi : y ≤ 13700) (hc : ceiling y r) : bill y b j u l < r := by
  by_cases h : y ≤ 8400
  · have hh := (convex_bill 6820 y 8400 b j u l lo h).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ t.p) (Nat.mul_le_mul_left _ t.q))
    exact Nat.lt_of_mul_lt_mul_left (hh.trans_lt (hc.1 h))
  have h' : 8400 ≤ y := by omega
  by_cases g : y ≤ 10300
  · have hh := (convex_bill 8400 y 10300 b j u l h' g).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ t.q) (Nat.mul_le_mul_left _ t.v))
    exact Nat.lt_of_mul_lt_mul_left (hh.trans_lt (hc.2.1 h' g))
  have g' : 10300 ≤ y := by omega
  have hh := (convex_bill 10300 y 13700 b j u l g' hi).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ t.v) (Nat.mul_le_mul_left _ t.w))
  exact Nat.lt_of_mul_lt_mul_left (hh.trans_lt (hc.2.2 g'))

private theorem test_1_0_170 : Test 1 0 170 80 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_2_0_85 : Test 2 0 85 161 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_3_0_57 : Test 3 0 57 240 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_4_0_43 : Test 4 0 43 318 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_5_0_34 : Test 5 0 34 402 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_6_0_29 : Test 6 0 29 472 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_7_0_25 : Test 7 0 25 548 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_8_0_22 : Test 8 0 22 622 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_9_0_19 : Test 9 0 19 721 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_10_0_17 : Test 10 0 17 682 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_11_0_16 : Test 11 0 16 620 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_12_0_15 : Test 12 0 15 568 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_13_0_14 : Test 13 0 14 524 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_14_0_13 : Test 14 0 13 487 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_15_0_12 : Test 15 0 12 454 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_16_0_11 : Test 16 0 11 426 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_17_0_10 : Test 17 0 10 401 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_18_0_1 : Test 18 0 1 378 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_0_0_102 : Test 0 0 102 134 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_0_1_34 : Test 0 1 34 402 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_0_2_21 : Test 0 2 21 652 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_0_3_15 : Test 0 3 15 756 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_0_4_12 : Test 0 4 12 567 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem test_0_5_1 : Test 0 5 1 454 :=
  ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem classify (t i s : ℕ) (hi : i ≤ 2*t) (empty : s = 0 → t = 0)
    (ex : ∀ b j u l, Test b j u l → 2*b+j ≤ 2*t → j ≤ i → u ≤ s → False) :
    t ≤ 17 ∧ i ≤ 4 ∧ s ≤ 101 ∧ t*s ≤ 169 ∧ (2*i+1)*s ≤ 101 := by
  by_cases hs : s = 0
  · have := empty hs
    subst s
    simp only [Nat.mul_zero]
    omega
  have ht : t ≤ 17 := by
    by_contra! bad
    exact ex _ _ _ _ test_18_0_1 (by omega) (by omega) (by omega)
  have hj : i ≤ 4 := by
    by_contra! bad
    exact ex _ _ _ _ test_0_5_1 (by omega) (by omega) (by omega)
  have hu : s ≤ 101 := by
    by_contra! bad
    exact ex _ _ _ _ test_0_0_102 (by omega) (by omega) (by omega)
  refine ⟨ht,hj,hu,?_,?_⟩
  · interval_cases t
    · omega
    · omega
    · by_contra! hbad
      exact ex _ _ _ _ test_2_0_85 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_3_0_57 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_4_0_43 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_5_0_34 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_6_0_29 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_7_0_25 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_8_0_22 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_9_0_19 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_10_0_17 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_11_0_16 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_12_0_15 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_13_0_14 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_14_0_13 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_15_0_12 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_16_0_11 (by decide) (by omega) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_17_0_10 (by decide) (by omega) (by omega)
  · interval_cases i
    · omega
    · by_contra! hbad
      exact ex _ _ _ _ test_0_1_34 (by omega) (by decide) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_0_2_21 (by omega) (by decide) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_0_3_15 (by omega) (by decide) (by omega)
    · by_contra! hbad
      exact ex _ _ _ _ test_0_4_12 (by omega) (by decide) (by omega)

end RelayCaps66
