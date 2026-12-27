import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.SeventhMeter
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 6200000
set_option maxRecDepth 38000
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aster71.Bevel
open Swell Finset Banner

section FastCardC

private def polySum60 (c0 c1 c2 c3 c4 : ℤ) (n : ℕ) : ℤ :=
  let N : ℤ := n
  60 * c0 * N
  + 30 * c1 * N * (N - 1)
  + 10 * c2 * N * (N - 1) * (2 * N - 1)
  + 15 * c3 * N * (N - 1) * N * (N - 1)
  + 2 * c4 * N * (N - 1) * (2 * N - 1) * (3 * N * N - 3 * N - 1)

private theorem polySum60_eq (c0 c1 c2 c3 c4 : ℤ) (n : ℕ) :
    60 * ∑ k ∈ range n, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) =
      polySum60 c0 c1 c2 c3 c4 n := by
  induction n with
  | zero => simp [polySum60]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [polySum60, Nat.cast_succ]
    ring

private theorem polySum60_Ico (c0 c1 c2 c3 c4 : ℤ) {k0 k1 : ℕ} (h : k0 ≤ k1) :
    60 * ∑ k ∈ Ico k0 k1, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) =
      polySum60 c0 c1 c2 c3 c4 k1 - polySum60 c0 c1 c2 c3 c4 k0 := by
  have h1 := polySum60_eq c0 c1 c2 c3 c4 k1
  have h0 := polySum60_eq c0 c1 c2 c3 c4 k0
  have hsplit : ∑ k ∈ range k1, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) =
      ∑ k ∈ range k0, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) +
      ∑ k ∈ Ico k0 k1, (c0 + c1 * (k : ℤ) + c2 * (k : ℤ) ^ 2 + c3 * (k : ℤ) ^ 3 + c4 * (k : ℤ) ^ 4) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (sum_Ico_consecutive _ (Nat.zero_le k0) h).symm
  linarith

private theorem vol_mul_two_nat {a w t : ℕ} (ha : w ≤ a) (ht : t ≤ w) :
    2 * vol a w t = (w + 1 - t) * ((t + 6 - 3 * (t % 2)) / 6) *
      (2 * a + 1 + t % 2 + (t + 6 - 3 * (t % 2)) / 6 - w) := by
  unfold vol
  set r := t % 2
  set m := (t + 6 - 3 * r) / 6
  have heven : 2 ∣ (w + 1 - t) * m * (2 * a + 1 + r + m - w) := by
    by_cases hm : m % 2 = 0
    · refine ⟨(w + 1 - t) * (m / 2) * (2 * a + 1 + r + m - w), ?_⟩
      have : m = 2 * (m / 2) := by omega
      calc (w + 1 - t) * m * (2 * a + 1 + r + m - w)
          = (w + 1 - t) * (2 * (m / 2)) * (2 * a + 1 + r + m - w) := by rw [← this]
        _ = 2 * ((w + 1 - t) * (m / 2) * (2 * a + 1 + r + m - w)) := by ring
    · by_cases hw : (w + 1 - t) % 2 = 0
      · refine ⟨((w + 1 - t) / 2) * m * (2 * a + 1 + r + m - w), ?_⟩
        have : w + 1 - t = 2 * ((w + 1 - t) / 2) := by omega
        calc (w + 1 - t) * m * (2 * a + 1 + r + m - w)
            = (2 * ((w + 1 - t) / 2)) * m * (2 * a + 1 + r + m - w) := by rw [← this]
          _ = 2 * (((w + 1 - t) / 2) * m * (2 * a + 1 + r + m - w)) := by ring
      · have h3 : (2 * a + 1 + r + m - w) % 2 = 0 := by omega
        refine ⟨(w + 1 - t) * m * ((2 * a + 1 + r + m - w) / 2), ?_⟩
        have : 2 * a + 1 + r + m - w = 2 * ((2 * a + 1 + r + m - w) / 2) := by omega
        calc (w + 1 - t) * m * (2 * a + 1 + r + m - w)
            = (w + 1 - t) * m * (2 * ((2 * a + 1 + r + m - w) / 2)) := by rw [← this]
          _ = 2 * ((w + 1 - t) * m * ((2 * a + 1 + r + m - w) / 2)) := by ring
  exact Nat.mul_div_cancel' heven

private theorem vol_mul_two_int {a w t : ℕ} (ha : w ≤ a) (ht : t ≤ w) :
    2 * (vol a w t : ℤ) =
      ((w : ℤ) + 1 - t) * (((t + 6 - 3 * (t % 2)) / 6 : ℕ) : ℤ) *
      (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (((t + 6 - 3 * (t % 2)) / 6 : ℕ) : ℤ) - w) := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (vol_mul_two_nat ha ht)
  set r : ℕ := t % 2
  set m : ℕ := (t + 6 - 3 * r) / 6
  have h1 : t ≤ w + 1 := by omega
  have h2 : w ≤ 2 * a + 1 + r + m := by omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub h1, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub h2, Nat.cast_add, Nat.cast_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

private def volRemSum120 (a w shift : ℕ) (A B : ℤ) (lo0 hi0 rem : ℕ) : ℤ :=
  let k0 := if lo0 > rem then (lo0 - rem + 5) / 6 else 0
  let k1 := if hi0 > rem then (hi0 - rem + 5) / 6 else 0
  if k0 < k1 then
    let r0 : ℕ := rem % 2
    let m0 : ℕ := (rem + 6 - 3 * r0) / 6
    let p0 : ℤ := (w : ℤ) + 1 - (rem : ℤ)
    let q0 : ℤ := 2 * (a : ℤ) + 1 + (r0 : ℤ) + (m0 : ℤ) - (w : ℤ)
    let d0 : ℤ := p0 * (m0 : ℤ) * q0
    let d1 : ℤ := p0 * ((m0 : ℤ) + q0) - 6 * (m0 : ℤ) * q0
    let d2 : ℤ := p0 - 6 * ((m0 : ℤ) + q0)
    let d3 : ℤ := -6
    let L0 : ℤ := A + B * ((shift : ℤ) + (rem : ℤ))
    let L1 : ℤ := 6 * B
    let c0 := d0 * L0
    let c1 := d0 * L1 + d1 * L0
    let c2 := d1 * L1 + d2 * L0
    let c3 := d2 * L1 + d3 * L0
    let c4 := d3 * L1
    polySum60 c0 c1 c2 c3 c4 k1 - polySum60 c0 c1 c2 c3 c4 k0
  else 0

private def volLinSum120 (a w shift : ℕ) (A B : ℤ) (r s : ℕ) : ℤ :=
  let lo := max r shift
  let hi := min s (w + 1 + shift)
  if lo < hi then
    let lo0 := lo - shift
    let hi0 := hi - shift
    volRemSum120 a w shift A B lo0 hi0 0
    + volRemSum120 a w shift A B lo0 hi0 1
    + volRemSum120 a w shift A B lo0 hi0 2
    + volRemSum120 a w shift A B lo0 hi0 3
    + volRemSum120 a w shift A B lo0 hi0 4
    + volRemSum120 a w shift A B lo0 hi0 5
  else 0

private theorem sum_Ico_mod6 (f : ℕ → ℤ) (lo0 hi0 : ℕ) :
    ∑ u ∈ Ico lo0 hi0, f u =
      ∑ rem ∈ range 6,
        ∑ k ∈ Ico (if lo0 > rem then (lo0 - rem + 5) / 6 else 0)
                  (if hi0 > rem then (hi0 - rem + 5) / 6 else 0),
          f (6 * k + rem) := by
  have hbij : ∑ u ∈ Ico lo0 hi0, f u =
      ∑ rem ∈ range 6, ∑ u ∈ (Ico lo0 hi0).filter (fun u => u % 6 = rem), f u := by
    rw [← sum_fiberwise_of_maps_to (g := fun u => u % 6) (t := range 6)]
    intro u _; exact mem_range.mpr (Nat.mod_lt u (by decide))
  rw [hbij]
  refine sum_congr rfl fun rem hrem => ?_
  rw [mem_range] at hrem
  refine sum_nbij' (fun u => u / 6) (fun k => 6 * k + rem) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_filter, mem_Ico] at hu
    rw [mem_Ico]
    split_ifs <;> omega
  · intro k hk
    rw [mem_Ico] at hk
    rw [mem_filter, mem_Ico]
    split_ifs at hk <;> omega
  · intro u hu
    rw [mem_filter] at hu
    omega
  · intro k _; omega
  · intro u hu
    rw [mem_filter] at hu
    congr 1; omega

private theorem volRemSum120_eq {a w shift : ℕ} (ha : w ≤ a) (A B : ℤ)
    {lo0 hi0 rem : ℕ} (hhi : hi0 ≤ w + 1) (hrem : rem < 6) :
    120 * ∑ k ∈ Ico (if lo0 > rem then (lo0 - rem + 5) / 6 else 0)
                    (if hi0 > rem then (hi0 - rem + 5) / 6 else 0),
        (vol a w (6 * k + rem) : ℤ) * (A + B * ((shift : ℤ) + (6 * k + rem : ℕ))) =
      volRemSum120 a w shift A B lo0 hi0 rem := by
  set k0 := if lo0 > rem then (lo0 - rem + 5) / 6 else 0
  set k1 := if hi0 > rem then (hi0 - rem + 5) / 6 else 0
  unfold volRemSum120
  change 120 * ∑ k ∈ Ico k0 k1, _ = if k0 < k1 then _ else 0
  by_cases hlt : k0 < k1
  · rw [if_pos hlt]
    dsimp only
    rw [← polySum60_Ico _ _ _ _ _ (le_of_lt hlt)]
    rw [show (120 : ℤ) = 60 * 2 by norm_num, mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    have hu : 6 * k + rem ≤ w := by
      have hk1 : k < k1 := hk.2
      dsimp only [k1] at hk1
      split_ifs at hk1 <;> omega
    have hmod2 : (6 * k + rem) % 2 = rem % 2 := by omega
    have hdiv6 : (6 * k + rem + 6 - 3 * (rem % 2)) / 6 =
        k + (rem + 6 - 3 * (rem % 2)) / 6 := by omega
    have hv := vol_mul_two_int ha hu
    rw [hmod2, hdiv6] at hv
    have hcast1 : ((6 * k + rem : ℕ) : ℤ) = 6 * (k : ℤ) + (rem : ℤ) := by push_cast; ring
    have hcast2 : ((k + (rem + 6 - 3 * (rem % 2)) / 6 : ℕ) : ℤ) =
        (k : ℤ) + (((rem + 6 - 3 * (rem % 2)) / 6 : ℕ) : ℤ) := Nat.cast_add _ _
    rw [hcast1, hcast2] at hv
    rw [hcast1]
    calc 2 * ((vol a w (6 * k + rem) : ℤ) * (A + B * ((shift : ℤ) + (6 * (k : ℤ) + (rem : ℤ)))))
        = (2 * (vol a w (6 * k + rem) : ℤ)) * (A + B * ((shift : ℤ) + (6 * (k : ℤ) + (rem : ℤ)))) := by ring
      _ = _ := by rw [hv]; ring
  · rw [if_neg hlt]
    have hempty : Ico k0 k1 = ∅ := Ico_eq_empty hlt
    rw [hempty, sum_empty, mul_zero]

private theorem volLinSum120_eq {a w shift : ℕ} (ha : w ≤ a) (A B : ℤ) {r s : ℕ}
    (hs : s ≤ w + 1 + shift) :
    120 * ∑ t ∈ Ico r s, (if shift ≤ t then (vol a w (t - shift) : ℤ) else 0) * (A + B * (t : ℤ)) =
      volLinSum120 a w shift A B r s := by
  unfold volLinSum120
  set lo := max r shift
  set hi := min s (w + 1 + shift)
  have hhi_eq : hi = s := min_eq_left hs
  by_cases hlt : lo < hi
  · rw [if_pos hlt]
    have hsplit : ∑ t ∈ Ico r s,
        (if shift ≤ t then (vol a w (t - shift) : ℤ) else 0) * (A + B * (t : ℤ)) =
        ∑ t ∈ Ico lo s, (vol a w (t - shift) : ℤ) * (A + B * (t : ℤ)) := by
      have hsub : Ico lo s ⊆ Ico r s := Ico_subset_Ico (le_max_left _ _) le_rfl
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun t ht => ?_
        rw [mem_Ico] at ht
        have : shift ≤ t := le_trans (le_max_right _ _) ht.1
        rw [if_pos this]
      · intro t ht hnot
        rw [mem_Ico] at ht hnot
        have : ¬ shift ≤ t := by omega
        rw [if_neg this, zero_mul]
    rw [hsplit]
    have hshift : ∑ t ∈ Ico lo s, (vol a w (t - shift) : ℤ) * (A + B * (t : ℤ)) =
        ∑ u ∈ Ico (lo - shift) (hi - shift),
          (vol a w u : ℤ) * (A + B * ((shift : ℤ) + (u : ℤ))) := by
      refine sum_nbij' (fun t => t - shift) (fun u => u + shift) ?_ ?_ ?_ ?_ ?_
      · intro t ht; rw [mem_Ico] at ht ⊢; omega
      · intro u hu; rw [mem_Ico] at hu ⊢; omega
      · intro t ht; rw [mem_Ico] at ht; omega
      · intro u _; omega
      · intro t ht
        rw [mem_Ico] at ht
        have hst : shift ≤ t := le_trans (le_max_right _ _) ht.1
        have : (shift : ℤ) + ((t - shift : ℕ) : ℤ) = (t : ℤ) := by omega
        rw [this]
    rw [hshift, sum_Ico_mod6]
    have hhi0 : hi - shift ≤ w + 1 := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [mul_add, mul_add, mul_add, mul_add, mul_add]
    rw [volRemSum120_eq ha A B hhi0 (by decide : 0 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 1 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 2 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 3 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 4 < 6),
        volRemSum120_eq ha A B hhi0 (by decide : 5 < 6)]
  · rw [if_neg hlt]
    have hzero : ∑ t ∈ Ico r s,
        (if shift ≤ t then (vol a w (t - shift) : ℤ) else 0) * (A + B * (t : ℤ)) = 0 := by
      refine sum_eq_zero fun t ht => ?_
      rw [mem_Ico] at ht
      have : ¬ shift ≤ t := by omega
      rw [if_neg this, zero_mul]
    rw [hzero, mul_zero]

private theorem countC_le_int {a w z t : ℕ}
    (ha : Clipped.Fits a w z) (hfits : Clipped.Fits (a - 16) (w - 6) (z - 2))
    (hz : 2 ≤ z) (hwt : t ≤ w) (h27 : w + 27 ≤ 2 * a) :
    (countC a w z 16 6 6 t : ℤ) ≤
      (vol a w t : ℤ)
      - (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0)
      - (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0)
      + (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0) := by
  have h12 : (if 3 * (z + 1) ≤ t then vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) else 0) ≤ vol a w t := by
    have hsz := row_size ha 0 t
    rw [slices, slices, Aster71.Swell.volume ha.tall, Aster71.Swell.volume ha.small] at hsz
    simp only [Nat.zero_le, if_true, Nat.sub_zero, Nat.zero_add] at hsz ⊢
    omega
  have hc1_eq : (volumeC a w z 0 t : ℤ) = (vol a w t : ℤ) -
      (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0) := by
    unfold volumeC
    simp only [Nat.zero_le, if_true, Nat.sub_zero, Nat.zero_add]
    have := Nat.cast_sub (R := ℤ) h12
    split_ifs at this ⊢ <;> omega
  have hc2_le_c1 : volumeC (a - 16) (w - 6) (z - 2) 6 t ≤ volumeC a w z 0 t := by
    have h34 : (if 3 * (z + 1) ≤ t then vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) else 0) ≤
        (if 6 ≤ t then vol (a - 16) (w - 6) (t - 6) else 0) := by
      have hsz := row_size hfits 6 t
      rw [slices, slices, Aster71.Swell.volume hfits.tall, Aster71.Swell.volume hfits.small] at hsz
      rw [show z - 2 + 1 = z - 1 by omega, show 6 + 3 * (z - 1) = 3 * (z + 1) by omega] at hsz
      omega
    have hc2_eq : (volumeC (a - 16) (w - 6) (z - 2) 6 t : ℤ) =
        (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0) -
        (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0) := by
      unfold volumeC
      rw [show z - 2 + 1 = z - 1 by omega, show 6 + 3 * (z - 1) = 3 * (z + 1) by omega]
      have := Nat.cast_sub (R := ℤ) h34
      split_ifs at this ⊢ <;> omega
    suffices h2 : 2 * (volumeC (a - 16) (w - 6) (z - 2) 6 t : ℤ) ≤ 2 * (volumeC a w z 0 t : ℤ) by omega
    rw [hc1_eq, hc2_eq]
    by_cases h6 : 6 ≤ t
    · by_cases h3z : 3 * (z + 1) ≤ t
      · rw [if_pos h6, if_pos h3z, if_pos h3z]
        have hv1 := vol_mul_two_int (t := t) ha.tall hwt
        have hv2 := vol_mul_two_int (t := t - 3 * (z + 1)) ha.small (by have := ha.deep; omega)
        have hv3 := vol_mul_two_int (t := t - 6) hfits.tall (by omega)
        have hv4 := vol_mul_two_int (t := t - 3 * (z + 1)) hfits.small (by have := hfits.deep; omega)
        rw [show z - 2 + 1 = z - 1 by omega] at hv4
        have hmod3 : (t - 6) % 2 = t % 2 := by omega
        set m1n : ℕ := (t + 6 - 3 * (t % 2)) / 6
        set m2n : ℕ := (t - 3 * (z + 1) + 6 - 3 * ((t - 3 * (z + 1)) % 2)) / 6
        have hm3_eq : (((t - 6 + 6 - 3 * (t % 2)) / 6 : ℕ) : ℤ) = (m1n : ℤ) - 1 := by omega
        have hm_ge : (m2n : ℤ) ≤ (m1n : ℤ) := by
          have : m2n ≤ m1n := by omega
          exact_mod_cast this
        have hwf : (0 : ℤ) ≤ (w : ℤ) + 1 - t := by omega
        have ha1 : ((a - (z + 1) : ℕ) : ℤ) = (a : ℤ) - (z + 1) := by have := ha.tall; have := ha.deep; omega
        have hw1 : ((w - 3 * (z + 1) : ℕ) : ℤ) = (w : ℤ) - 3 * (z + 1) := by have := ha.deep; omega
        have ha3 : ((a - 16 : ℕ) : ℤ) = (a : ℤ) - 16 := by have := hfits.tall; omega
        have hw3 : ((w - 6 : ℕ) : ℤ) = (w : ℤ) - 6 := by omega
        have ha4 : ((a - 16 - (z - 1) : ℕ) : ℤ) = (a : ℤ) - (z + 1) - 14 := by have := hfits.tall; have := hfits.deep; omega
        have hw4 : ((w - 6 - 3 * (z - 1) : ℕ) : ℤ) = (w : ℤ) - 3 * (z + 1) := by have := ha.deep; omega
        have ht3 : ((t - 6 : ℕ) : ℤ) = (t : ℤ) - 6 := by omega
        have ht2 : ((t - 3 * (z + 1) : ℕ) : ℤ) = (t : ℤ) - 3 * (z + 1) := by omega
        have hdiff : 2 * (vol a w t : ℤ) - 2 * (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) -
            (2 * (vol (a - 16) (w - 6) (t - 6) : ℤ) - 2 * (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ)) =
            ((w : ℤ) + 1 - t) * (27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27) - 28 * (m2n : ℤ)) := by
          rw [hv1, hv2, hv3, hv4, ha1, hw1, ha3, hw3, ha4, hw4, ht3, ht2, hmod3, hm3_eq]
          ring
        have hY : (28 : ℤ) * (m2n : ℤ) ≤ 27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27) := by
          have : (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) - w - 27) ≥ 0 := by omega
          nlinarith
        have hprod : 0 ≤ ((w : ℤ) + 1 - t) * (27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27) - 28 * (m2n : ℤ)) :=
          mul_nonneg hwf (by linarith)
        linarith
      · rw [if_pos h6, if_neg h3z, if_neg h3z]
        have hv1 := vol_mul_two_int (t := t) ha.tall hwt
        have hv3 := vol_mul_two_int (t := t - 6) hfits.tall (by omega)
        have hmod3 : (t - 6) % 2 = t % 2 := by omega
        set m1n : ℕ := (t + 6 - 3 * (t % 2)) / 6
        have hm3_eq : (((t - 6 + 6 - 3 * (t % 2)) / 6 : ℕ) : ℤ) = (m1n : ℤ) - 1 := by omega
        have hwf : (0 : ℤ) ≤ (w : ℤ) + 1 - t := by omega
        have ha3 : ((a - 16 : ℕ) : ℤ) = (a : ℤ) - 16 := by have := hfits.tall; omega
        have hw3 : ((w - 6 : ℕ) : ℤ) = (w : ℤ) - 6 := by omega
        have ht3 : ((t - 6 : ℕ) : ℤ) = (t : ℤ) - 6 := by omega
        have hdiff : 2 * (vol a w t : ℤ) - 2 * (vol (a - 16) (w - 6) (t - 6) : ℤ) =
            ((w : ℤ) + 1 - t) * (27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27)) := by
          rw [hv1, hv3, ha3, hw3, ht3, hmod3, hm3_eq]
          ring
        have hinner : 0 ≤ 27 * (m1n : ℤ) + (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) + (m1n : ℤ) - w - 27) := by
          have : (0 : ℤ) ≤ (m1n : ℤ) := Nat.cast_nonneg _
          have : (2 * (a : ℤ) + 1 + ((t % 2 : ℕ) : ℤ) - w - 27) ≥ 0 := by omega
          nlinarith
        have hprod := mul_nonneg hwf hinner
        linarith
    · have h3z : ¬ 3 * (z + 1) ≤ t := by omega
      rw [if_neg h6, if_neg h3z, if_neg h3z]
      omega
  have hc2_ge : (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0) -
      (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0) ≤
      (volumeC (a - 16) (w - 6) (z - 2) 6 t : ℤ) := by
    unfold volumeC
    rw [show z - 2 + 1 = z - 1 by omega, show 6 + 3 * (z - 1) = 3 * (z + 1) by omega]
    split_ifs <;> omega
  unfold countC
  rw [Nat.cast_sub hc2_le_c1, hc1_eq]
  linarith

private def countCLinSum120 (a w z : ℕ) (A B : ℤ) (r s : ℕ) : ℤ :=
  volLinSum120 a w 0 A B r s
  - volLinSum120 (a - (z + 1)) (w - 3 * (z + 1)) (3 * (z + 1)) A B r s
  - volLinSum120 (a - 16) (w - 6) 6 A B r s
  + volLinSum120 (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (3 * (z + 1)) A B r s

private def rowSeriesUB (a w z r i x : ℕ) : List Node → ℤ
  | [] => 0
  | ⟨j, y⟩ :: xs =>
    let s := max r (min (w + 1) (j + 1))
    let A : ℤ := (x : ℤ) * ((j : ℤ) - (i : ℤ)) - (i : ℤ) * ((y : ℤ) - (x : ℤ))
    let B : ℤ := (y : ℤ) - (x : ℤ)
    let num := countCLinSum120 a w z A B r s
    (num / 120) / ((j : ℤ) - (i : ℤ)) + rowSeriesUB a w z s j y xs

private theorem rowSeriesUB_ok {a w z : ℕ}
    (ha : Clipped.Fits a w z) (hfits : Clipped.Fits (a - 16) (w - 6) (z - 2))
    (hz : 2 ≤ z) (h27 : w + 27 ≤ 2 * a) :
    ∀ (r i x : ℕ) (xs : List Node),
      r ≤ w + 1 →
      (xs = [] → r = w + 1) →
      (∀ p ∈ xs, p.1 ≤ w) →
      (match xs with | [] => True | ⟨j, y⟩ :: _ => i < j ∧ x ≤ y ∧ i ≤ r) →
      (∀ k, ∀ (p q : Node), xs[k]? = some p → xs[k+1]? = some q → p.1 < q.1 ∧ p.2 ≤ q.2) →
      (match xs.getLast? with | none => True | some p => p.1 = w) →
      ((∑ t ∈ Ico r (w + 1), countC a w z 16 6 6 t * bdr 6 6 i x xs t : ℕ) : ℤ) ≤
        rowSeriesUB a w z r i x xs := by
  intro r i x xs
  induction xs generalizing r i x with
  | nil =>
    intro hr hnil _ _ _ _
    have hrew := hnil rfl
    subst hrew
    simp [rowSeriesUB]
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    intro hr _ hmem hhead hchain hlast
    obtain ⟨hij, hxy, hir⟩ := hhead
    have hjw : j ≤ w := hmem ⟨j, y⟩ (by simp)
    set s := max r (min (w + 1) (j + 1))
    have hstop : stop w 6 6 j = min (w + 1) (j + 1) := by
      unfold stop radius; simp; omega
    have hrs : r ≤ s := le_max_left _ _
    have hsw : s ≤ w + 1 := max_le hr (min_le_left _ _)
    have hsplit : ∑ t ∈ Ico r (w + 1), countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t =
        ∑ t ∈ Ico r s, countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t +
        ∑ t ∈ Ico s (w + 1), countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t :=
      (sum_Ico_consecutive _ hrs hsw).symm
    have htail_eq : ∑ t ∈ Ico s (w + 1), countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t =
        ∑ t ∈ Ico s (w + 1), countC a w z 16 6 6 t * bdr 6 6 j y xs t := by
      refine sum_congr rfl fun t ht => ?_
      rw [mem_Ico] at ht
      have hgt : ¬ t < stop w 6 6 j := by omega
      have hnot : ¬ 6 * t / (6 * radius 6) ≤ j := by
        rw [← stop_iff (w := w) (by decide) ht.2]; exact hgt
      unfold bdr
      rw [march, if_neg hnot]
    have hhead_bound : ((∑ t ∈ Ico r s, countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t : ℕ) : ℤ) ≤
        (countCLinSum120 a w z ((x : ℤ) * ((j : ℤ) - (i : ℤ)) - (i : ℤ) * ((y : ℤ) - (x : ℤ)))
          ((y : ℤ) - (x : ℤ)) r s / 120) / ((j : ℤ) - (i : ℤ)) := by
      set A : ℤ := (x : ℤ) * ((j : ℤ) - (i : ℤ)) - (i : ℤ) * ((y : ℤ) - (x : ℤ))
      set B : ℤ := (y : ℤ) - (x : ℤ)
      set S : ℤ := ((∑ t ∈ Ico r s, countC a w z 16 6 6 t * bdr 6 6 i x (⟨j, y⟩ :: xs) t : ℕ) : ℤ)
      have hji_pos : (0 : ℤ) < (j : ℤ) - (i : ℤ) := by omega
      suffices hmul : 120 * (((j : ℤ) - (i : ℤ)) * S) ≤ countCLinSum120 a w z A B r s by
        have h1 : ((j : ℤ) - (i : ℤ)) * S ≤ countCLinSum120 a w z A B r s / 120 :=
          Int.le_ediv_of_mul_le (by decide) (by linarith)
        exact Int.le_ediv_of_mul_le hji_pos (by linarith)
      have hpoint : ((j : ℤ) - (i : ℤ)) * S ≤
          ∑ t ∈ Ico r s, (countC a w z 16 6 6 t : ℤ) * (A + B * (t : ℤ)) := by
        dsimp only [S]
        push_cast
        rw [mul_sum]
        refine sum_le_sum fun t ht => ?_
        rw [mem_Ico] at ht
        have hts : t < stop w 6 6 j := by omega
        have hle : 6 * t / (6 * radius 6) ≤ j := (stop_iff (w := w) (by decide) (by omega)).mp hts
        have hrad : 6 * t / (6 * radius 6) = t := by unfold radius; simp
        have hbdr : bdr 6 6 i x (⟨j, y⟩ :: xs) t = x + (t - i) * (y - x) / (j - i) := by
          unfold bdr march; rw [if_pos hle, hrad]
        rw [hbdr]
        set q := (t - i) * (y - x) / (j - i)
        have hdiv : (j - i) * (x + q) ≤ (j - i) * x + (t - i) * (y - x) := by
          rw [Nat.mul_add]
          exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
        have hdivZ : ((j : ℤ) - (i : ℤ)) * ((x + q : ℕ) : ℤ) ≤ A + B * (t : ℤ) := by
          have hcast := Nat.cast_le (α := ℤ).mpr hdiv
          have hti : i ≤ t := by omega
          push_cast [le_of_lt hij, hxy, hti] at hcast
          rw [Nat.cast_add]
          dsimp only [A, B]; linarith
        have hc0 : (0 : ℤ) ≤ (countC a w z 16 6 6 t : ℤ) := Nat.cast_nonneg _
        nlinarith
      have hterm : ∑ t ∈ Ico r s, (countC a w z 16 6 6 t : ℤ) * (A + B * (t : ℤ)) ≤
          ∑ t ∈ Ico r s, ((if 0 ≤ t then (vol a w (t - 0) : ℤ) else 0)
            - (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0)
            - (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0)
            + (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0)) *
            (A + B * (t : ℤ)) := by
        refine sum_le_sum fun t ht => ?_
        rw [mem_Ico] at ht
        have hL0 : 0 ≤ A + B * (t : ℤ) := by
          dsimp only [A, B]
          have : (0 : ℤ) ≤ (t : ℤ) - (i : ℤ) := by omega
          have : (0 : ℤ) ≤ (y : ℤ) - (x : ℤ) := by omega
          have : (0 : ℤ) ≤ (x : ℤ) * ((j : ℤ) - (i : ℤ)) := by positivity
          nlinarith
        have hcc := countC_le_int (t := t) ha hfits (by omega) (by omega) h27
        simp only [Nat.zero_le, if_true, Nat.sub_zero]
        exact mul_le_mul_of_nonneg_right hcc hL0
      have h120 : 120 * ∑ t ∈ Ico r s, ((if 0 ≤ t then (vol a w (t - 0) : ℤ) else 0)
            - (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0)
            - (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0)
            + (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0)) *
            (A + B * (t : ℤ)) = countCLinSum120 a w z A B r s := by
        have h1 := volLinSum120_eq (shift := 0) (r := r) (s := s) ha.tall A B (by omega)
        have h2 := volLinSum120_eq (shift := 3 * (z + 1)) (r := r) (s := s) ha.small A B (by have := ha.deep; omega)
        have h3 := volLinSum120_eq (shift := 6) (r := r) (s := s) hfits.tall A B (by have := hfits.deep; omega)
        have h4 := volLinSum120_eq (shift := 3 * (z + 1)) (r := r) (s := s) hfits.small A B (by have := ha.deep; have := hfits.deep; omega)
        rw [show z - 2 + 1 = z - 1 by omega] at h4
        have hsplit4 : ∑ t ∈ Ico r s, ((if 0 ≤ t then (vol a w (t - 0) : ℤ) else 0)
            - (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0)
            - (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0)
            + (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0)) *
            (A + B * (t : ℤ)) =
            (∑ t ∈ Ico r s, (if 0 ≤ t then (vol a w (t - 0) : ℤ) else 0) * (A + B * (t : ℤ)))
            - (∑ t ∈ Ico r s, (if 3 * (z + 1) ≤ t then (vol (a - (z + 1)) (w - 3 * (z + 1)) (t - 3 * (z + 1)) : ℤ) else 0) * (A + B * (t : ℤ)))
            - (∑ t ∈ Ico r s, (if 6 ≤ t then (vol (a - 16) (w - 6) (t - 6) : ℤ) else 0) * (A + B * (t : ℤ)))
            + (∑ t ∈ Ico r s, (if 3 * (z + 1) ≤ t then (vol (a - 16 - (z - 1)) (w - 6 - 3 * (z - 1)) (t - 3 * (z + 1)) : ℤ) else 0) * (A + B * (t : ℤ))) := by
          rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun t _ => by ring
        rw [hsplit4]
        unfold countCLinSum120
        linarith
      linarith
    have htail_bound : ((∑ t ∈ Ico s (w + 1), countC a w z 16 6 6 t * bdr 6 6 j y xs t : ℕ) : ℤ) ≤
        rowSeriesUB a w z s j y xs := by
      apply ih s j y hsw
      · intro hnil
        subst hnil
        simp at hlast
        omega
      · intro q hq; exact hmem q (by simp [hq])
      · cases xs with
        | nil => trivial
        | cons q qs =>
          have hc := hchain 0 ⟨j, y⟩ q rfl rfl
          exact ⟨hc.1, hc.2, by omega⟩
      · intro k p1 p2 hp1 hp2
        exact hchain (k + 1) p1 p2 hp1 hp2
      · cases xs with
        | nil => trivial
        | cons q qs => simpa using hlast
    rw [hsplit, htail_eq, Nat.cast_add]
    unfold rowSeriesUB
    exact add_le_add hhead_bound htail_bound

private def nodesOk (w i x : ℕ) : List Node → Bool
  | [] => false
  | [⟨j, y⟩] => decide (i < j ∧ x ≤ y ∧ j = w)
  | ⟨j, y⟩ :: q :: qs => decide (i < j ∧ x ≤ y ∧ j ≤ w) && nodesOk w j y (q :: qs)

private theorem nodesOk_sound {w i x : ℕ} {xs : List Node} (h : nodesOk w i x xs = true) :
    xs ≠ [] ∧
    (∀ p ∈ xs, p.1 ≤ w) ∧
    (match xs with | [] => True | ⟨j, y⟩ :: _ => i < j ∧ x ≤ y) ∧
    (∀ k (p q : Node), xs[k]? = some p → xs[k+1]? = some q → p.1 < q.1 ∧ p.2 ≤ q.2) ∧
    (match xs.getLast? with | none => True | some p => p.1 = w) := by
  induction xs generalizing i x with
  | nil => simp [nodesOk] at h
  | cons p xs ih =>
    rcases p with ⟨j, y⟩
    cases xs with
    | nil =>
      simp [nodesOk] at h
      refine ⟨by simp, by intro q hq; simp at hq; subst hq; exact le_of_eq h.2.2, ⟨h.1, h.2.1⟩, ?_, by simp [h.2.2]⟩
      intro k p1 p2 hp1 hp2
      cases k <;> simp at hp1 hp2
    | cons q qs =>
      simp only [nodesOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hij, hxy, hjw⟩, hrest⟩ := h
      obtain ⟨_, hmem, hhead, hch, hlast⟩ := ih hrest
      refine ⟨by simp, ?_, ⟨hij, hxy⟩, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hjw
        · exact hmem r hr
      · intro k p1 p2 hp1 hp2
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp1
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp2
          subst hp1; subst hp2
          exact hhead
        | succ k =>
          exact hch k p1 p2 hp1 hp2
      · simpa using hlast

private theorem cardC_fast {χ a w z l e c x : ℕ} {xs : List Node}
    (hp : Affine.pageMix (Affine.lane χ) 16 6 a w l e 0 x xs = true)
    (hf₁ : fitsTest a w z = true)
    (hf₂ : fitsTest (a - 16) (w - 6) (z - 2) = true)
    (hz : 2 ≤ z) (h27 : w + 27 ≤ 2 * a)
    (hn : nodesOk w 0 x xs = true)
    (hub : rowSeriesUB a w z 0 0 x xs ≤ c) :
    Affine.CardC χ 16 6 a w z l e c := by
  obtain ⟨ha, hc⟩ := Affine.page_basic hp
  obtain ⟨hne, hmem, hhead, hchain, hlast⟩ := nodesOk_sound hn
  refine ⟨ha, bdr 6 6 0 x xs, ?_, ?_⟩
  · rw [totalC_eq (fits_sound hf₁) (fits_sound hf₂), totalC, Contact.loop_eq]
    have hle := rowSeriesUB_ok (fits_sound hf₁) (fits_sound hf₂) hz h27 0 0 x xs
      (Nat.zero_le _) (fun h => absurd h hne) hmem
      (by cases xs with | nil => exact absurd rfl hne | cons p ps => exact ⟨hhead.1, hhead.2, Nat.zero_le _⟩)
      hchain hlast
    rw [Nat.Ico_zero_eq_range] at hle
    exact_mod_cast le_trans hle hub
  · intro t ht
    simpa only [bdr, radius, if_neg (by decide : (6 : ℕ) ≠ 5), Affine.laneStride] using
      Affine.bdr_mix ha.positive le_rfl ht hc

end FastCardC

private def ns_crop6_16_31 : List Node := [⟨1,36171520⟩,⟨359,36341196⟩,⟨719,36621383⟩,⟨1078,36621383⟩,⟨1438,36623913⟩,⟨1797,36630266⟩,⟨2157,36640037⟩,⟨4314,36769547⟩,⟨6472,37019458⟩,⟨8629,37386832⟩,⟨10786,37868146⟩,⟨12944,38459308⟩,⟨15101,39154757⟩,⟨17258,39949260⟩,⟨19416,40837469⟩,⟨21573,41812618⟩,⟨23730,42869134⟩,⟨25888,44001683⟩,⟨28045,45203517⟩,⟨30202,46469691⟩,⟨32360,47795674⟩,⟨34517,49175398⟩,⟨36674,50604961⟩,⟨38832,52080895⟩,⟨40989,53597999⟩,⟨43146,55153436⟩,⟨45304,56744744⟩,⟨47461,58367523⟩,⟨49618,60019841⟩,⟨51776,61700065⟩,⟨53933,63404440⟩,⟨56090,65131745⟩,⟨58248,66880984⟩,⟨60405,68648892⟩,⟨62562,70434779⟩,⟨64720,72238126⟩,⟨66877,74056027⟩,⟨69035,75889040⟩,⟨71192,77734439⟩,⟨73349,79592134⟩,⟨75507,81462139⟩,⟨77664,83341938⟩,⟨79821,85231678⟩,⟨81979,87131585⟩,⟨84136,89039294⟩,⟨86293,90955129⟩,⟨88451,92879473⟩,⟨90608,94810072⟩,⟨92765,96747383⟩,⟨94923,98691908⟩,⟨97080,100641473⟩,⟨99237,102596635⟩,⟨101395,104557987⟩,⟨103552,106523415⟩,⟨105709,108493553⟩,⟨107867,110469062⟩,⟨110024,112447874⟩,⟨112181,114430683⟩,⟨114339,116418203⟩,⟨116496,118408400⟩,⟨118653,120402013⟩,⟨120811,122399802⟩,⟨122968,124399755⟩,⟨125125,126402650⟩,⟨127283,128409278⟩,⟨129440,130417650⟩,⟨131598,132429504⟩,⟨133755,134442861⟩,⟨135912,136458544⟩,⟨138070,138514726⟩,⟨140227,140603234⟩,⟨142384,142691795⟩,⟨144542,144781373⟩,⟨146699,146870031⟩,⟨148856,148958733⟩,⟨151014,151048447⟩,⟨153171,153137234⟩,⟨155328,155226060⟩,⟨157486,157315893⟩,⟨159643,159404793⟩,⟨161800,161493727⟩,⟨163958,163583663⟩,⟨166115,165672663⟩,⟨168272,167761693⟩,⟨170430,169851721⟩,⟨172587,171940808⟩,⟨174744,174029923⟩,⟨176902,176120032⟩,⟨179059,178209197⟩,⟨181216,180298387⟩,⟨183374,182388568⟩,⟨185531,184477804⟩,⟨187688,186567061⟩,⟨189846,188657307⟩,⟨192003,190746605⟩,⟨194161,192836890⟩]
theorem card_crop6_16_31 : Affine.CardC 31 16 6 465000 194161 34755 2790000 5812 779043722468764332830619 := by
  have hp : Affine.pageMix (Affine.lane 31) 16 6 465000 194161 2790000 5812 0 36171048 ns_crop6_16_31=true := by decide +kernel
  exact cardC_fast hp (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pass_crop6_16_31_0_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 6 6 :=
  Tilt.agree (xs:=[⟨425891,6714,2188466,1138013298071710689885,38832,11,8669459868689419403,5649052116433389609,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_1_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 5 5 :=
  Tilt.agree (xs:=[⟨425733,6826,2147640,1131184598515528112783,38832,12,4216181375680038312,1295827931431446101,0,0,0⟩,⟨429978,7040,2188466,1142115258153223070825,0,13,27691189914462928,13745348759611738,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_2_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 4 4 :=
  Tilt.agree (xs:=[⟨428650,7035,2117640,1133743931066081119630,0,12,1559229169533730251,134400719889771151,0,0,0⟩,⟨428805,7036,2122767,1134700320858096083239,0,12,1559219030735487614,103904713622734959,0,0,0⟩,⟨429034,7038,2127575,1136057074702590139829,0,12,1555540856641006590,75129328864791047,0,0,0⟩,⟨426250,6919,2131482,1127435428563839909539,36660,13,708920943188386870,505996974629018791,0,0,0⟩,⟨426642,6934,2136855,1128847393231719255141,30144,13,620895668147800426,430442250652970743,0,0,0⟩,⟨426980,6959,2137653,1129118056972402032541,0,13,456453327471662517,315051419294024388,0,0,0⟩,⟨426847,6939,2140529,1129857855564313713525,0,13,592067095473837802,402158611374174343,0,0,0⟩,⟨427210,6939,2149877,1132232283157356918977,0,13,610413527434091775,392853115236131635,0,0,0⟩,⟨430078,7048,2188466,1142127298511395992320,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_3_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 3 3 :=
  Tilt.agree (xs:=[⟨428650,7035,2117640,1133743931066081119630,0,12,1559229169533730251,134400719889771151,0,0,0⟩,⟨428805,7036,2122767,1134700320858096083239,0,12,1559219030735487614,103904713622734959,0,0,0⟩,⟨425855,6900,2127255,1126292502567759398852,38832,13,832582171225998865,607686146352215831,0,0,0⟩,⟨425061,6827,2129780,1126963315697360365681,38832,13,1311434181352149104,944559388530418091,0,0,0⟩,⟨425303,6827,2136093,1128560187774989967816,38832,13,1324172394808391899,921845113231476928,0,0,0⟩,⟨426890,6953,2137227,1129012801008411230781,0,13,494607194877608548,342189598378726354,0,0,0⟩,⟨426786,6939,2138978,1129459254705439944422,0,13,588982138181348757,403547938617287565,0,0,0⟩,⟨427020,6939,2144979,1130988996893864965981,0,13,600813195543974237,397900310052449673,0,0,0⟩,⟨430141,7053,2188466,1142146788351481422460,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_4_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 2 2 :=
  Tilt.agree (xs:=[⟨428650,7035,2117640,1133743931066081119630,0,12,1559229169533730251,134400719889771151,0,0,0⟩,⟨425243,6880,2117736,1123828609600423100217,38832,13,951727107262600546,729207018566189222,0,0,0⟩,⟨425256,6880,2118049,1123913631950696280720,38832,13,952401271020627700,728586391031176296,0,0,0⟩,⟨425314,6881,2119237,1124213254227749258845,38832,13,948287754603719266,721142045805971691,0,0,0⟩,⟨425558,6886,2123988,1125410074769670736055,38832,13,925323740632618112,686908436778442829,0,0,0⟩,⟨425010,6827,2128444,1126564814868096719776,38832,13,1317075922950987507,955335240819990232,0,0,0⟩,⟨425437,6827,2139585,1129382786213731672836,38832,13,1339550559007961702,914706833895344453,0,0,0⟩,⟨427094,6939,2146897,1131473127594432653897,0,13,604552923004217785,395953752351532592,0,0,0⟩,⟨430204,7058,2188466,1142166278354928794565,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_5_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 1 1 :=
  Tilt.agree (xs:=[⟨428650,7035,2117640,1133743931066081119630,0,12,1559229169533730251,134400719889771151,0,0,0⟩,⟨425396,6887,2119482,1124256364632146668253,36660,13,914019098846518421,694227602821478817,0,0,0⟩,⟨424873,6829,2124233,1125438155570146754877,38832,13,1303931755015512243,966747132025889959,0,0,0⟩,⟨425328,6829,2136111,1128438258004509840691,38832,13,1327871264192520937,924328966321269361,0,0,0⟩,⟨426954,6958,2137317,1129028829230412994763,0,13,462259861086183908,319651678233393590,0,0,0⟩,⟨426799,6939,2139318,1129544214984786337910,0,13,589639634829475582,403233669187602680,0,0,0⟩,⟨427053,6939,2145822,1131204845665424698748,0,13,602481014206124429,397067403340719220,0,0,0⟩,⟨430254,7062,2188466,1142179271781316755776,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_6_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2097136 2188467 0 0 :=
  Tilt.agree (xs:=[⟨423980,6791,2112932,1122491126271113505838,41004,13,1541699815045410518,1209493098689247096,0,0,0⟩,⟨423979,6788,2113858,1122726416185980646527,41004,13,1563030494363726486,1220706162039108609,0,0,0⟩,⟨424572,6829,2116359,1123394684771375493199,38832,13,1296405610325987126,1000107218079469209,0,0,0⟩,⟨424835,6829,2123237,1125125776690386016791,38832,13,1310260646355910778,976417685649566201,0,0,0⟩,⟨425494,6829,2140433,1129471889330555986154,38832,13,1344927644770438890,914027898718728297,0,0,0⟩,⟨427198,6939,2149569,1132153732974394768497,0,13,609807352863091526,393179469226530951,0,0,0⟩,⟨430291,7065,2188466,1142185768521737593033,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_7_p0 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 2188467 3823741 0 6 :=
  Tilt.agree (xs:=[⟨433578,7074,2268467,1162930549940632947641,0,0,0,0,0,0,0⟩,⟨436355,7074,2338469,1181289347910063850078,0,0,0,0,0,0,0⟩,⟨437250,6864,2434722,1205600880102023890013,0,14,109694048197152351,26035933223063733,0,0,0⟩,⟨441418,6896,2530976,1230930162823597467346,0,0,0,0,0,0,0⟩,⟨442653,6700,2639262,1258347470172581039319,0,15,98181109462173332,13495483082773176,0,0,0⟩,⟨444107,6549,2740782,1284373206146668997075,0,0,0,0,0,0,0⟩,⟨448068,6549,2848648,1312406137740532348390,0,16,69461478332250220,1324872557301525,0,0,0⟩,⟨449256,6370,2963256,1341598036070785254667,0,17,70320588194369912,18440966931999052,0,0,0⟩,⟨454051,6410,3077865,1371771148113242747964,0,0,0,0,0,0,0⟩,⟨455351,6241,3199638,1402692470107084552418,0,18,59772204951486369,2443385880508910,0,0,0⟩,⟨456534,6078,3321412,1433766003300408890887,0,19,58817907372125015,15099148088863956,0,0,0⟩,⟨461546,6122,3443187,1465854568043129824351,0,0,0,0,0,0,0⟩,⟨462608,5968,3564963,1496766482155461145538,0,20,26207775712913603,209647009544295,0,0,0⟩,⟨463854,5821,3694351,1529804752492347356276,0,21,14257068467962851,2777078361935116,0,0,0⟩,⟨467904,5813,3823740,1563719415854249929764,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_31_7_p1 : Tilt.Coverage 16 6 465000 194161 34755 194161 2 6 2790000 5812 779043722468764332830619 31 3823741 3923767 0 6 :=
  Tilt.agree (xs:=[⟨471142,5812,3923766,1590104219569598405739,0,0,0,0,0,0,0⟩]) (by decide +kernel)

theorem plan_crop6_16_31 : GapC 16 6 31 :=
  ⟨465000,194161,34755,2790000,5812,779043722468764332830619,card_crop6_16_31,(Tilt.Coverage.join (Tilt.Coverage.stack (Tilt.Coverage.stack pass_crop6_16_31_6_p0 (Tilt.Coverage.stack pass_crop6_16_31_5_p0 pass_crop6_16_31_4_p0)) (Tilt.Coverage.stack (Tilt.Coverage.stack pass_crop6_16_31_3_p0 pass_crop6_16_31_2_p0) (Tilt.Coverage.stack pass_crop6_16_31_1_p0 pass_crop6_16_31_0_p0))) (Tilt.Coverage.join pass_crop6_16_31_7_p0 pass_crop6_16_31_7_p1))⟩

private def ns_crop6_16_30 : List Node := [⟨1,59422236⟩,⟨605,59708555⟩,⟨1211,60161488⟩,⟨1817,60161488⟩,⟨2423,60166632⟩,⟨3029,60178024⟩,⟨3635,60195289⟩,⟨7270,60421472⟩,⟨10906,60855507⟩,⟨14541,61492248⟩,⟨18176,62325246⟩,⟨21812,63346876⟩,⟨25447,64547548⟩,⟨29082,65917690⟩,⟨32718,67447414⟩,⟨36353,69125313⟩,⟨39988,70941231⟩,⟨43624,72885373⟩,⟨47259,74946681⟩,⟨50894,77116165⟩,⟨54530,79385505⟩,⟨58165,81745094⟩,⟨61801,84188482⟩,⟨65436,86707194⟩,⟨69071,89295356⟩,⟨72707,91947742⟩,⟨76342,94657459⟩,⟨79977,97420296⟩,⟨83613,100232556⟩,⟨87248,103088637⟩,⟨90883,105985631⟩,⟨94519,108921024⟩,⟨98154,111890186⟩,⟨101789,114891189⟩,⟨105425,117922394⟩,⟨109060,120979886⟩,⟨112696,124063305⟩,⟨116331,127169099⟩,⟨119966,130296422⟩,⟨123602,133444605⟩,⟨127237,136610510⟩,⟨130872,139793718⟩,⟨134508,142993936⟩,⟨138143,146208329⟩,⟨141778,149436789⟩,⟨145414,152679305⟩,⟨149049,155933259⟩,⟨152684,159198775⟩,⟨156320,162476050⟩,⟨159955,165762628⟩,⟨163591,169059714⟩,⟨167226,172364937⟩,⟨170861,175678687⟩,⟨174497,179001398⟩,⟨178132,182330798⟩,⟨181767,185667386⟩,⟨185403,189011698⟩,⟨189038,192361536⟩,⟨192673,195717484⟩,⟨196309,199080155⟩,⟨199944,202447409⟩,⟨203579,205819896⟩,⟨207215,209198291⟩,⟨210850,212580496⟩,⟨214485,215967214⟩,⟨218121,219359169⟩,⟨221756,222754295⟩,⟨225392,226156905⟩,⟨229027,229676461⟩,⟨232662,233196109⟩,⟨236298,236716811⟩,⟨239933,240236627⟩,⟨243568,243756523⟩,⟨247204,247277461⟩,⟨250839,250797503⟩,⟨254474,254317614⟩,⟨258110,257838758⟩,⟨261745,261358996⟩,⟨265380,264879295⟩,⟨269016,268400618⟩,⟨272651,271921029⟩,⟨276287,275442460⟩,⟨279922,278962974⟩,⟨283557,282483536⟩,⟨287193,286005113⟩,⟨290828,289525766⟩,⟨294463,293046462⟩,⟨298099,296568168⟩,⟨301734,300088945⟩,⟨305369,303609761⟩,⟨309005,307131582⟩,⟨312640,310652470⟩,⟨316275,314173392⟩,⟨319911,317695316⟩,⟨323546,321216303⟩,⟨327182,324738290⟩]
theorem card_crop6_16_30 : Affine.CardC 30 16 6 790078 327182 51786 6347657 9563 6152042079760813666928093 := by
  have hp : Affine.pageMix (Affine.lane 30) 16 6 790078 327182 6347657 9563 0 59421763 ns_crop6_16_30=true := by decide +kernel
  exact cardC_fast hp (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem pass_crop6_16_30_0_p0 : Tilt.Coverage 16 6 790078 327182 51786 327182 2 6 6347657 9563 6152042079760813666928093 30 2097136 3707649 0 6 :=
  Tilt.agree (xs:=[⟨719931,11417,2128890,9029338166659333087470,0,0,0,0,0,0,0⟩,⟨725836,11543,2196370,9164457033206015353596,0,0,0,0,0,0,0⟩,⟨732114,11543,2293373,9359581358451134051289,0,0,0,0,0,0,0⟩,⟨733771,11177,2396439,9560832493254907671679,0,0,0,0,0,0,0⟩,⟨740634,11177,2505947,9781615324638161144741,0,0,0,0,0,0,0⟩,⟨744750,10993,2615456,9999183561679245752510,0,0,0,0,0,0,0⟩,⟨748656,10810,2724966,10216992980424448251993,0,0,0,0,0,0,0⟩,⟨753312,10662,2841321,10447659102526956171336,0,0,0,0,0,0,0⟩,⟨757185,10479,2957677,10679092195979053493770,0,0,0,0,0,0,0⟩,⟨760820,10296,3074034,10910444202369559621374,0,0,0,0,0,0,0⟩,⟨764609,10112,3197664,11155593342653774919005,0,0,0,0,0,0,0⟩,⟨768163,9929,3321295,11400243257514163738476,0,0,0,0,0,0,0⟩,⟨775047,9929,3444927,11649892650649400630329,0,0,0,0,0,0,0⟩,⟨778642,9746,3576287,11909677586070458469914,0,0,0,0,0,0,0⟩,⟨781968,9563,3707648,12169906026387402606535,0,0,0,0,0,0,0⟩]) (by decide +kernel)

private theorem pass_crop6_16_30_0_p1 : Tilt.Coverage 16 6 790078 327182 51786 327182 2 6 6347657 9563 6152042079760813666928093 30 3707649 3923767 0 6 :=
  Tilt.agree (xs:=[⟨789013,9563,3839010,12436420667308329313592,0,0,0,0,0,0,0⟩,⟨793558,9563,3923766,12609955057005848269433,0,0,0,0,0,0,0⟩]) (by decide +kernel)

theorem plan_crop6_16_30 : GapC 16 6 30 :=
  ⟨790078,327182,51786,6347657,9563,6152042079760813666928093,card_crop6_16_30,(Tilt.Coverage.join pass_crop6_16_30_0_p0 pass_crop6_16_30_0_p1)⟩


end Aster71.Bevel
