import ProximityPrize.SubmissionLower.QuinticScene
import ProximityPrize.SubmissionLower.SummitKernel7114
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor.Auction.Peak
open Finset Iris71.Dual

def credit (α b y : ℚ) : ℚ :=
  if (100-α)*b < 100*y then b else if α*b < 100*y then y else 0

theorem credit_sum {ι : Type*} {I : Finset ι} {f : ι → ℚ} {α b : ℚ}
    (hb : 0 ≤ b) (ha : α ≤ 50)
    (h : ∀ i ∈ I, 0 ≤ f i) (cap : ∑ i ∈ I, f i ≤ b) :
    ∑ i ∈ I, credit α b (f i) ≤ b := by
  classical
  by_cases large : ∃ i ∈ I, (100-α)*b < 100*f i
  · obtain ⟨i,hi,hi'⟩ := large
    rw [sum_eq_single_of_mem i hi]
    · rw [credit,if_pos hi']
    intro j hj hj'
    have sub : ({j,i} : Finset ι) ⊆ I := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact hj
      exact hi
    have both := (sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => h a ha)).trans cap
    rw [sum_pair hj'] at both
    have small : 100*f j ≤ α*b := by linarith only [both,hi']
    have lo : α*b ≤ (100-α)*b := mul_le_mul_of_nonneg_right (by linarith only [ha]) hb
    rw [credit,if_neg (not_lt.mpr (small.trans lo)),if_neg (not_lt.mpr small)]
  push Not at large
  apply le_trans _ cap
  apply sum_le_sum
  intro i hi
  rw [credit,if_neg (not_lt.mpr (large i hi))]
  split
  · exact le_rfl
  exact h i hi

theorem credit_mono {α b y z : ℚ} (ha : 0 ≤ α) (hb : 0 ≤ b) (he : y ≤ z) :
    credit α b y ≤ credit α b z := by
  have pos := mul_nonneg ha hb
  unfold credit
  split_ifs <;> linarith

theorem credit_pct {t b y : ℕ} (ht : t ≤ 100) :
    budget (pct t b y) = credit t (budget b) (budget y) := by
  have hi : (100-t)*b < 100*y ↔ (100-(t:ℚ))*budget b < 100*budget y := by
    rw [← Nat.cast_lt (α:=ℚ)]
    unfold budget
    push_cast [Nat.cast_sub ht]
    constructor <;> intro h <;> linarith
  have lo : t*b < 100*y ↔ (t:ℚ)*budget b < 100*budget y := by
    rw [← Nat.cast_lt (α:=ℚ)]
    unfold budget
    push_cast
    constructor <;> intro h <;> linarith
  unfold pct credit
  simp only [← hi,← lo]
  split_ifs <;> simp [budget]

def collect (a : Lot) (r : Entry) :=
  if a.steps < 100 then a.collect r else
    value a.weight * credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay r) / budget a.denom

variable {ι : Type*} {I : Finset ι} {r : ι → Entry} {a : Lot}
theorem total (h : a.Full I r) (hd : 0 < a.denom) (ht : a.steps ≤ 150) :
    ∑ i ∈ I, collect a (r i) ≤ budget a.price := by
  by_cases hs : a.steps < 100
  · simpa only [collect,if_pos hs] using Lot.total h hd
  have hp : 0 < budget a.denom := by unfold budget; positivity
  have hh : (↑(a.steps-100 : ℕ) : ℚ) ≤ 50 := by exact_mod_cast (show a.steps-100 ≤ 50 by omega)
  have hu := credit_sum hp.le hh h.1 h.2
  simp only [collect,if_neg hs,← sum_div,← mul_sum]
  apply (div_le_iff₀ hp).mpr
  apply (mul_le_mul_of_nonneg_left hu (Dual.val_nn a.weight)).trans
  rw [Lot.price,if_neg (show a.steps ≠ 0 by omega)]
  change value a.weight * _ ≤ _
  unfold budget value rat
  push_cast
  exact le_of_eq (by ring)

variable {x : Quote} {e : Entry}
theorem lower (u : x.Applies e) (hd : 0 < a.denom) (ht : a.steps ≤ 150) :
    budget (earned x a)*e.N ≤ collect a e := by
  by_cases hs : a.steps < 100
  · simpa only [earned,collect,if_pos hs] using Quote.lower u hd
  have hp : 0 < budget a.denom := by unfold budget; positivity
  have hh : budget (x.one a.slot*(a.stop-x.time)) ≤ a.pay e := by
    have hx : value (x.one a.slot)*value (a.stop-x.time) ≤ a.pay e :=
      mul_le_mul (u.base _) (Quote.time_pay u) (Dual.val_nn _) ((Dual.val_nn _).trans (u.base _))
    rw [← show value (x.one a.slot)*value (a.stop-x.time) = budget (x.one a.slot*(a.stop-x.time)) by
      unfold budget value rat;push_cast;ring]
    exact hx
  let n := pct (a.steps-100) a.denom (x.one a.slot*(a.stop-x.time))
  have hm : budget n ≤ credit (↑(a.steps-100 : ℕ)) (budget a.denom) (a.pay e) := by
    unfold n
    rw [credit_pct (by omega)]
    exact credit_mono (Nat.cast_nonneg _) hp.le hh
  rw [earned,if_neg hs,collect,if_neg hs]
  apply (le_div_iff₀ hp).mpr
  have hu := Nat.cast_le (α:=ℚ) |>.mpr (Nat.div_mul_le_self (x.size*a.weight*n) a.denom)
  have hl : budget (x.size*a.weight*n/a.denom)*e.N*budget a.denom ≤
      (value x.size*e.N)*(value a.weight*budget n) := by
    have hy := mul_le_mul_of_nonneg_right hu u.nonneg
    unfold value rat budget
    push_cast at hy ⊢
    linarith only [hy]
  apply hl.trans
  apply le_trans (mul_le_mul_of_nonneg_right u.count
    (mul_nonneg (Dual.val_nn _) (by unfold budget;positivity)))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left hm (Dual.val_nn _)
end Iris71.Certificate.Corridor.Auction.Peak
