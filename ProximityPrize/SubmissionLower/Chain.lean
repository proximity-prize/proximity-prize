import ProximityPrize.SubmissionLower.ShadowBridge
import Mathlib.Tactic.Positivity

namespace Koala6977.Shadow
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

def rightWt (a l : ℕ) := l * (l - 1) * (3*a+l+1)
def den (a l : ℕ) := 3*l*(2*a+l+1)
def charge (a l x y : ℕ) :=
  ((l * den a l - rightWt a l) * x + rightWt a l * y) / den a l

def limit : ℕ := 693715416538454622

/-- The chain stops at a certified zero, regardless of unused suffix entries. -/
def bill (a x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => if x = 0 then 0 else limit
  | (b,y) :: tail =>
    if x = 0 then 0
    else if a < b ∧ b ≤ 12000 then charge a (b-a) x y + bill b y tail else limit

def Regular (u : ℕ → ℕ) := Curved (fun n => (u n : ℤ)) 0 12000

theorem upper_step (u : ℕ → ℕ) (hu : Regular u)
    {a l x y : ℕ} (hl : 0 < l) (hlt : a+l ≤ 12000) (ha : u a ≤ x) (hb : u (a+l) ≤ y) :
    ∑ i ∈ range l, u (a+i) ≤ charge a l x y := by
  have aux : Curved (fun n => (u n : ℤ)) a (a+l) :=
    fun i h1 h2 => hu i (by omega) (by omega)
  have main := interval (fun n => (u n : ℤ)) a l aux
  have hden : 0 < den a l := by unfold den; positivity
  have hr : (rightWt a l : ℤ) = cost a l := by
    unfold rightWt cost
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ l)]
    push_cast
    rfl
  have hd : (den a l : ℤ) = 3 * (t (a+l) - t a) := by
    unfold den t
    push_cast
    ring
  have hcoef : rightWt a l ≤ l * den a l := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul, hr, hd]
    unfold cost t
    push_cast
    have hx : 0 ≤ (l : ℤ) * (3*(a:ℤ)*l + 2*(l:ℤ)^2 + 3*a + 3*l + 1) := by positivity
    linarith only [hx]
  unfold charge
  apply (Nat.le_div_iff_mul_le hden).mpr
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_sub hcoef, Int.natCast_mul, Nat.cast_sum, mul_comm _ (den a l : ℤ)]
  have left := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ha)
    (sub_nonneg.mpr (show (rightWt a l : ℤ) ≤ (l : ℤ) * den a l by exact_mod_cast hcoef))
  have right := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hb) (Int.natCast_nonneg (rightWt a l))
  refine le_trans ?_ (add_le_add left right)
  rw [hr,hd,mul_comm (l : ℤ)]
  exact main

theorem chain_aux (u : ℕ → ℕ) (hu : Regular u) (hm : Antitone u) (N : ℕ)
    (xs : List (ℕ × ℕ)) {a x : ℕ} (ha : u a ≤ x)
    (hk : ∀ p ∈ xs, u p.1 ≤ p.2) (hc : bill a x xs < limit) :
    ∑ i ∈ range N, u i ≤ (∑ i ∈ range a, u i) + bill a x xs := by
  induction xs generalizing a x with
  | nil =>
    have hx : x = 0 := by by_contra h; simp [bill,h] at hc
    by_cases h : N ≤ a
    · exact (sum_le_sum_of_subset (Finset.range_mono h)).trans (Nat.le_add_right _ _)
    obtain ⟨m,hm'⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [hm',sum_range_add]
    exact Nat.add_le_add_left ((Finset.sum_eq_zero (fun i _ =>
      Nat.eq_zero_of_le_zero ((hm (Nat.le_add_right _ _)).trans (by omega : u a ≤ 0)))).le.trans (Nat.zero_le _)) _
  | cons p ps ih =>
    obtain ⟨b,y⟩ := p
    by_cases hx : x = 0
    · by_cases h : N ≤ a
      · exact (sum_le_sum_of_subset (Finset.range_mono h)).trans (Nat.le_add_right _ _)
      obtain ⟨m,hm'⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
      rw [hm',sum_range_add]
      exact Nat.add_le_add_left ((Finset.sum_eq_zero (fun i _ =>
        Nat.eq_zero_of_le_zero ((hm (Nat.le_add_right _ _)).trans (by omega : u a ≤ 0)))).le.trans (Nat.zero_le _)) _
    have h : a < b ∧ b ≤ 12000 := by by_contra hh; simp [bill,hx,hh] at hc
    rw [bill,if_neg hx,if_pos h] at hc ⊢
    have hb : u b ≤ y := hk (b,y) (List.mem_cons_self)
    have hp := ih hb (fun p hmem => hk p (List.mem_cons_of_mem _ hmem)) (by omega)
    have hs : (∑ i ∈ range b, u i) ≤ (∑ i ∈ range a, u i) + charge a (b-a) x y := by
      have heq : b = a + (b - a) := by omega
      conv_lhs => rw [heq, sum_range_add]
      exact Nat.add_le_add_left (upper_step u hu (by omega) (by omega) ha (by rwa [← heq])) _
    omega

theorem chain_sound {u : ℕ → ℕ} (hu : Regular u) (hm : Antitone u)
    {S : ℕ} (h0 : u 0 ≤ S) {xs : List (ℕ × ℕ)}
    (hk : ∀ p ∈ xs, u p.1 ≤ p.2) (hc : bill 0 S xs < limit) (N : ℕ) :
    ∑ i ∈ Icc 3 N, u i < limit := by
  have h := chain_aux u hu hm (N+1) xs h0 hk hc
  rw [range_zero,sum_empty,zero_add] at h
  have hs : Icc 3 N ⊆ range (N+1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  exact (sum_le_sum_of_subset hs).trans_lt (h.trans_lt hc)

/-- Start the interpolation at order three, the first order in the desired sum. -/
theorem chain_from_three {u : ℕ → ℕ} (hu : Regular u) (hm : Antitone u)
    {S : ℕ} (h0 : u 0 ≤ S) {xs : List (ℕ × ℕ)}
    (hk : ∀ p ∈ xs, u p.1 ≤ p.2) {L : ℕ} (hc : bill 3 S xs < L) (hL : L ≤ limit)
    (N : ℕ) : ∑ i ∈ Icc 3 N, u i < L := by
  have h := chain_aux u hu hm (max 3 (N + 1)) xs ((hm (Nat.zero_le 3)).trans h0)
    hk (hc.trans_le hL)
  have hsub : range 3 ∪ Icc 3 N ⊆ range (max 3 (N + 1)) := by
    intro i hi
    simp only [mem_union, mem_range, mem_Icc] at hi ⊢
    omega
  have hd : Disjoint (range 3) (Icc 3 N) := by
    rw [disjoint_left]
    intro i h1 h2
    exact (Nat.not_le_of_lt (mem_range.mp h1)) (mem_Icc.mp h2).1
  have hs := (sum_le_sum_of_subset (f := u) hsub).trans h
  rw [sum_union hd] at hs
  exact (Nat.le_of_add_le_add_left hs).trans_lt hc

#print axioms chain_sound
end Koala6977.Shadow
