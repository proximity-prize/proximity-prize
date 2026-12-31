import ProximityPrize.SubmissionLower.BandBridge
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Iris71.Certificate.Ribbon.Store
open Finset Iris71.Certificate.Corridor Iris71.Dual

private theorem shortSum (k : ℕ) (R : ℚ) :
    8 * min (k:ℚ) (1024*R) ≤ ∑ j ∈ range (8*k), if strip 8192 j < R then (1:ℚ) else 0 := by
  let A := (range (8*k)).filter (fun j => strip 8192 j < R)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change 8 * min (k:ℚ) (1024*R) ≤ (A.card:ℚ)
  by_contra! h
  have hc : A.card < 8*k := by
    have hh := h.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℚ) ≤ 8))
    exact_mod_cast hh
  have hsub : range (A.card + 1) ⊆ A := by
    intro j hj
    have hj' : j ≤ A.card := Nat.le_of_lt_succ (mem_range.mp hj)
    refine mem_filter.mpr ⟨mem_range.mpr (hj'.trans_lt hc), ?_⟩
    have hh := h.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℚ) ≤ 8))
    unfold strip
    push_cast
    linarith only [hh,show (j:ℚ) ≤ A.card by exact_mod_cast hj']
  simpa using card_le_card hsub

theorem Band.fromReserve {M k fee s m : ℕ} {L : Layers (val M)}
    (h : Reserve L k fee s) (hm : m ≤ M)
    (hb : 1024*m ≤ k*(s+215100) + 1024*fee) :
    (Band.mk 0 (8*k) m).Covers L := by
  change 8192*val m ≤ segment 0 (8*k) (L.density 8192)
  rw [upperBandSum (Nat.zero_le _),Nat.sub_zero]
  simp only [Nat.zero_add]
  have hc : ∀ j, 0 ≤ L.count 8192 j := by
    intro j
    exact div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) L.pos.le
  by_cases hh : ∀ j ∈ range (8*k), L.count 8192 j ≤ (8192:ℕ) * val M
  · rw [sum_congr rfl (show ∀ j ∈ range (8*k), L.density 8192 j = L.count 8192 j from
       fun j hj => min_eq_right (hh j hj))]
    apply le_of_mul_le_mul_right _ L.pos
    rw [sum_mul]
    simp only [Layers.count,div_mul_cancel₀ _ L.pos.ne']
    rw [sum_comm]
    have e : 1024*val m ≤ (k:ℚ)*value (s+215100)+1024*value fee := by
      have hr : 1024*(m:ℚ) ≤ k*(↑(s+215100 : ℕ):ℚ)+1024*fee := by exact_mod_cast hb
      unfold val value rat S
      norm_num at hr ⊢
      linarith only [hr]
    refine le_trans ?_ (sum_le_sum (s:=range L.n) (fun i _ => shortSum k (L.R i)))
    rw [← mul_sum]
    unfold Reserve at h
    linarith only [h,mul_le_mul_of_nonneg_right e L.pos.le]
  push Not at hh
  obtain ⟨j,hj,hj'⟩ := hh
  have nn' : ∀ i ∈ range (8*k), 0 ≤ L.density 8192 i :=
    fun i _ => le_min (mul_nonneg (Nat.cast_nonneg _) (val_nn M)) (hc i)
  refine le_trans ?_ (single_le_sum nn' hj)
  have ht := mul_le_mul_of_nonneg_left (val_le.mpr hm) (by norm_num : (0:ℚ) ≤ 8192)
  norm_num at hj'
  unfold Layers.density
  push_cast
  exact le_min ht (ht.trans hj'.le)

end Iris71.Certificate.Ribbon.Store
