import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Koala6977.Shadow
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Discrete maximum principle on a finite interval. -/
theorem max_principle (h : ℕ → ℤ) (a b : ℕ) (ha : h a = 0) (hb : h b = 0)
    (hconv : ∀ i, a < i → i < b →
      (i : ℤ) * (h i - h (i+1)) ≤ ((i : ℤ)+1) * (h (i-1) - h i)) :
    ∀ i, a ≤ i → i ≤ b → h i ≤ 0 := by
  intro i hi hi' 
  by_contra! pos
  let s := Icc a b
  have hmem : i ∈ s := mem_Icc.mpr ⟨hi,hi'⟩
  obtain ⟨x,hx,hmax⟩ := exists_max_image s h ⟨i,hmem⟩
  let t := s.filter (fun j => h j = h x)
  have htx : x ∈ t := mem_filter.mpr ⟨hx,rfl⟩
  let y := t.min' ⟨x,htx⟩
  have hty : y ∈ t := min'_mem t _
  obtain ⟨hsy,hy⟩ := mem_filter.mp hty
  have hpos : 0 < h y := by rw [hy]; exact lt_of_lt_of_le pos (hmax i hmem)
  obtain ⟨hay,hyb⟩ := mem_Icc.mp hsy
  have al : a < y := lt_of_le_of_ne hay (by intro he; rw [← he, ha] at hpos; omega)
  have bl : y < b := lt_of_le_of_ne hyb (by intro he; rw [he, hb] at hpos; omega)
  have hprev : y - 1 ∈ s := mem_Icc.mpr ⟨by omega,by omega⟩
  have hp : h (y-1) < h y := by
    rw [hy]
    refine lt_of_le_of_ne (hmax _ hprev) ?_
    intro he
    have : y ≤ y-1 := min'_le t _ (mem_filter.mpr ⟨hprev,he⟩)
    omega
  have hn : h (y+1) ≤ h y := by
    rw [hy]
    exact hmax _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hn0 := mul_nonneg (Int.natCast_nonneg y) (sub_nonneg.mpr hn)
  have hp0 := mul_neg_of_pos_of_neg (by omega : 0 < (y:ℤ)+1) (sub_neg.mpr hp)
  exact (not_lt_of_ge (hn0.trans (hconv y al bl))) hp0

def t (i : ℕ) : ℤ := (i : ℤ) * (i + 1)

def Curved (u : ℕ → ℤ) (a b : ℕ) : Prop :=
  ∀ i, a < i → i < b →
      (i : ℤ) * (u i - u (i+1)) ≤ ((i : ℤ)+1) * (u (i-1) - u i)

theorem chord (u : ℕ → ℤ) {a b : ℕ} (hc : Curved u a b)
    (i : ℕ) (ha : a ≤ i) (hb : i ≤ b) :
    (t b - t a) * u i ≤ (t b - t i) * u a + (t i - t a) * u b := by
  let h (j : ℕ) := (t b - t a) * u j - ((t b - t j) * u a + (t j - t a) * u b)
  have hpos : 0 ≤ t b - t a := by
    unfold t
    have hab : (a : ℤ) ≤ b := by omega
    exact sub_nonneg.mpr (mul_le_mul hab (by omega) (by omega) (by omega))
  have hc' : Curved h a b := by
    intro j hj hj'
    have H := mul_le_mul_of_nonneg_left (hc j hj hj') hpos
    unfold h t at *
    rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_add, Nat.cast_one]
    linarith only [H]
  exact sub_nonpos.mp (max_principle h a b (by unfold h; ring) (by unfold h; ring) hc' i ha hb)

private theorem sum_t (a l : ℕ) :
    3 * (∑ i ∈ range l, (t (a+i) - t a)) =
      (l : ℤ) * (l-1) * (3 * a + l + 1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold t
    push_cast
    ring

def cost (a l : ℕ) : ℤ := (l : ℤ) * (l - 1) * (3 * a + l + 1)

/-- An interval of ranks is charged using only its two endpoint values.
The coefficient of each endpoint is integral and the endpoint on the right
is excluded from the sum, so adjacent bounds may be added. -/
theorem interval (u : ℕ → ℤ) (a l : ℕ) (hc : Curved u a (a+l)) :
    3 * (t (a+l) - t a) * (∑ i ∈ range l, u (a+i)) ≤
      (3 * (t (a+l) - t a) * l - cost a l) * u a + cost a l * u (a+l) := by
  let D := t (a+l) - t a
  have aux : ∀ i ∈ range l, D * u (a+i) ≤
      D * u a + (t (a+i) - t a) * (u (a+l) - u a) := by
    intro i hi
    have hil := mem_range.mp hi
    have hi' := chord u hc (a+i) (by omega) (by omega)
    unfold D
    linarith only [hi']
  have hh := Finset.sum_le_sum aux
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      card_range, nsmul_eq_mul, ← Finset.sum_mul] at hh
  have hi := mul_le_mul_of_nonneg_left hh (by decide : (0:ℤ) ≤ 3)
  rw [mul_add, ← mul_assoc 3 (∑ i ∈ range l, (t (a+i) - t a)), sum_t] at hi
  unfold cost
  unfold D at hi
  linarith only [hi]

theorem kill526 (u : ℕ → ℤ) (hc : Curved u 0 526)
    (h0 : u 0 ≤ 1911342284634230) (h1 : u 526 = 0) :
    ∑ i ∈ range 526, u i < 693715416538454622 := by
  have h := interval u 0 526 hc
  simp only [Nat.zero_add, t, cost, h1] at h
  push_cast at h
  linarith only [h,h0]

#print axioms interval
#print axioms kill526
end Koala6977.Shadow

