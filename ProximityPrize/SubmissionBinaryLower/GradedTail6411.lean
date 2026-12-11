import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411GroupedAlphabet

open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2400000

abbrev mG : ℕ := 25000
abbrev sG : ℕ := 3500
abbrev chargeCap : ℕ := 43778
abbrev n3Cap : ℕ := 14593
abbrev dG : ℕ := 35480
abbrev WG : ℕ := 37203922999
abbrev seedG (q : ℕ) : ℕ := 1000000000 * q

private theorem affine_sum (n : ℕ) (A B C D : ℤ) :
    6 * (∑ j ∈ Finset.range n, (A - B * j) * (C - D * j)) =
      6 * n * A * C - 3 * n * (n - 1) * (A * D + B * C) + n * (n - 1) * (2 * n - 1) * B * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sum6 (n A B C D : ℕ) (hB : ∀ j < n, B * j ≤ A) (hD : ∀ j < n, D * j ≤ C) :
    6 * ((∑ j ∈ Finset.range n, (A - B * j) * (C - D * j) : ℕ) : ℤ) =
      6 * n * A * C - 3 * n * (n - 1) * (A * D + B * C) + n * (n - 1) * (2 * n - 1) * B * D := by
  have eq : ((∑ j ∈ Finset.range n, (A - B * j) * (C - D * j) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range n, ((A : ℤ) - B * j) * ((C : ℤ) - D * j) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have jn := Finset.mem_range.mp hj
    rw [Nat.cast_mul, Nat.cast_sub (hB j jn), Nat.cast_sub (hD j jn), Nat.cast_mul, Nat.cast_mul]
  rw [eq, affine_sum]

def ordinaryG (q k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (k - j) * (seedG q + 1 - q * j)

def colsG (q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (dG + 1), (WG + 1 - 1048575 * j) * (seedG q + 1 - q * j)

def tailFeeG (q : ℕ) : ℕ :=
  6126750 * (2 * (seedG q + 1) + 106 * q * (dG + 1))

def halfTailFeeG (q : ℕ) : ℕ :=
  1532125 * (4 * (seedG q + 1) + 106 * q * (dG + 1))

theorem select {I : Type*} [DecidableEq I] (E₀ F₀ B₀ : Finset I)
    (big : 87556 ≤ 2 * E₀.card + F₀.card + 6 * B₀.card) :
    ∃ (E F B : Finset I) (half : ℕ), E ⊆ E₀ ∧ F ⊆ F₀ ∧ B ⊆ B₀ ∧
      F.card = 2 * half ∧
      ((E.card + half + 3 * B.card = 43778) ∨ (E.card = 0 ∧ half = 0 ∧ B.card = 14593)) := by
  by_cases hB : 14593 ≤ B₀.card
  · obtain ⟨B, bs, bc⟩ := Finset.exists_subset_card_eq hB
    exact ⟨∅, ∅, B, 0, Finset.empty_subset _, Finset.empty_subset _, bs, rfl, Or.inr ⟨rfl, rfl, bc⟩⟩
  · let b := B₀.card
    let e := min E₀.card (43778 - 3 * b)
    let h := 43778 - 3 * b - e
    have f : 2 * h ≤ F₀.card := by
      unfold h e b
      omega
    obtain ⟨E, es, ec⟩ := Finset.exists_subset_card_eq (min_le_left E₀.card (43778 - 3 * b))
    obtain ⟨F, fs, fc⟩ := Finset.exists_subset_card_eq f
    refine ⟨E, F, B₀, h, es, fs, subset_rfl, fc, Or.inl ?_⟩
    rw [ec]
    unfold h e b
    omega

private theorem full_sum : (∑ l : Fin 3500, (3500 - l.val)) = 6126750 := by decide +kernel
private theorem half_sum : (∑ l : Fin 1750, (1750 - l.val)) = 1532125 := by decide +kernel

private theorem ord_exact (q k : ℕ) (hq : q = 1 ∨ q = 2) (hk : k ≤ 40000) (val : ℤ)
    (hval : 6 * val = 6 * (k : ℤ) * (k : ℤ) * ((seedG q + 1 : ℕ) : ℤ) -
        3 * (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) * (q : ℤ) + ((seedG q + 1 : ℕ) : ℤ)) +
        (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) * (q : ℤ)) :
    (ordinaryG q k : ℤ) = val := by
  have fit (j : ℕ) (h : j < k) : q * j ≤ seedG q + 1 := by
    unfold seedG; rcases hq with rfl | rfl <;> omega
  have a := sum6 k k 1 (seedG q + 1) q (by intro j hj; simpa using hj.le) fit
  simp only [one_mul] at a
  change 6 * (ordinaryG q k : ℤ) = _ at a
  have h6 : 6 * (ordinaryG q k : ℤ) = 6 * val := by
    rw [a, hval]
    ring
  omega

private theorem cols_exact (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (colsG q : ℤ) = if q = 1 then 660016941788725035996000 else 1320033882917425325089500 := by
  have w (j : ℕ) (h : j < dG + 1) : 1048575 * j ≤ WG + 1 := by unfold dG WG at *; omega
  have fit (j : ℕ) (h : j < dG + 1) : q * j ≤ seedG q + 1 := by unfold dG seedG at *; rcases hq with rfl | rfl <;> omega
  have a := sum6 (dG + 1) (WG + 1) 1048575 (seedG q + 1) q w fit
  change 6 * (colsG q : ℤ) = _ at a
  generalize (colsG q : ℤ) = v at a ⊢
  rcases hq with rfl | rfl <;> norm_num [dG, WG, seedG] at a ⊢ <;> omega

private theorem base_order (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (ordinaryG q mG : ℤ) = if q = 1 then 312509896145850000 else 625019791979187500 :=
  ord_exact q mG hq (by decide) _ (by rcases hq with rfl | rfl <;> norm_num [mG, seedG])

private theorem middle_order (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (ordinaryG q 26750 : ℤ) = if q = 1 then 357791435141653250 else 715582869925511875 :=
  ord_exact q 26750 hq (by decide) _ (by rcases hq with rfl | rfl <;> norm_num [seedG])

private theorem exc_order (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (ordinaryG q (mG + sG) : ℤ) = if q = 1 then 406135392218644000 else 812270784031148750 :=
  ord_exact q (mG + sG) hq (by decide) _ (by rcases hq with rfl | rfl <;> norm_num [mG, sG, seedG])

private theorem forced_order (q : ℕ) (hq : q = 1 ∨ q = 2) :
    (ordinaryG q (mG + 3 * sG) : ℤ) = if q = 1 then 630135294150982000 else 1260270587671821250 :=
  ord_exact q (mG + 3 * sG) hq (by decide) _ (by rcases hq with rfl | rfl <;> norm_num [mG, sG, seedG])

theorem paired_cost (q : ℕ) (hq : q = 1 ∨ q = 2) :
    2 * (ordinaryG q 26750 + halfTailFeeG q) ≤
      ordinaryG q (mG + sG) + tailFeeG q + ordinaryG q mG := by
  have base := base_order q hq
  have exception := exc_order q hq
  have mid := middle_order q hq
  apply (Int.ofNat_le).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [base, exception, mid]
  rcases hq with rfl | rfl <;> norm_num [seedG, dG, tailFeeG, halfTailFeeG]

theorem surplusG (q e b : ℕ) (hq : q = 1 ∨ q = 2) (both : e + b ≤ 2097152)
    (charge : e + 3 * b = 43778 ∨ (e = 0 ∧ b = 14593)) :
    (2097152 - e - b) * ordinaryG q mG + e * (ordinaryG q (mG + sG) + tailFeeG q) + b * ordinaryG q (mG + 3 * sG) < colsG q := by
  apply Int.ofNat_lt.mp
  have hsub : ((2097152 - e - b : ℕ) : ℤ) = (2097152 : ℤ) - (e : ℤ) - (b : ℤ) := by omega
  have hb0 : (0 : ℤ) ≤ (b : ℤ) := by positivity
  have he0 : (0 : ℤ) ≤ (e : ℤ) := by positivity
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hsub, base_order q hq, exc_order q hq, forced_order q hq, cols_exact q hq]
  unfold tailFeeG
  rcases charge with hch | ⟨rfl, rfl⟩
  · have hchZ : (e : ℤ) + 3 * (b : ℤ) = 43778 := by exact_mod_cast hch
    rcases hq with rfl | rfl <;> norm_num [seedG, dG] <;> linarith only [hchZ, hb0, he0]
  · rcases hq with rfl | rfl <;> norm_num [seedG, dG]

end ProximityPrize.SubmissionBinaryLower.B6411GroupedAlphabet
