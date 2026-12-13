import ProximityPrize.SubmissionBinaryLower.H16TotalMomentReceipts6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412H16Moments
open B6407TotalDegree
open scoped BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

private theorem moments_proj_eq (w s n : ℕ) (m0 m1 m2 m3 : ℕ)
    (h0 : ((∑ d ∈ Finset.range n, gradeCount s d : ℕ) : ℤ) = m0)
    (h1 : ((∑ d ∈ Finset.range n, d * gradeCount s d : ℕ) : ℤ) = m1)
    (h2 : ((∑ d ∈ Finset.range n, gradeCharge w s d : ℕ) : ℤ) = m2)
    (h3 : ((∑ d ∈ Finset.range n, d * gradeCharge w s d : ℕ) : ℤ) = m3) :
    moments w s n = (m0, m1, m2, m3) := by
  have p1 : (moments w s n).1 = ∑ d ∈ Finset.range n, gradeCount s d :=
    map_sum (AddMonoidHom.fst ℕ (ℕ×ℕ×ℕ)) _ _
  have p2 : (moments w s n).2.1 = ∑ d ∈ Finset.range n, d * gradeCount s d :=
    map_sum ((AddMonoidHom.fst ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ))) _ _
  have p3 : (moments w s n).2.2.1 = ∑ d ∈ Finset.range n, gradeCharge w s d :=
    map_sum ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  have p4 : (moments w s n).2.2.2 = ∑ d ∈ Finset.range n, d * gradeCharge w s d :=
    map_sum ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ×ℕ)).comp (AddMonoidHom.snd ℕ (ℕ×ℕ×ℕ)))) _ _
  apply Prod.ext
  · rw [p1]; exact Int.ofNat.inj h0
  apply Prod.ext
  · rw [p2]; exact Int.ofNat.inj h1
  apply Prod.ext
  · rw [p3]; exact Int.ofNat.inj h2
  · rw [p4]; exact Int.ofNat.inj h3

private theorem diag_lt (s d : ℕ) (h : d < s) : diagonalTop s d = d := by
  unfold diagonalTop; rw [min_eq_right (Nat.le_of_lt h), ite_eq_right (by omega), Nat.sub_zero]

private theorem diag_even (s k : ℕ) : diagonalTop s (s + 2 * k) = s := by
  unfold diagonalTop; rw [min_eq_left (by omega), ite_eq_right (by omega), Nat.sub_zero]

private theorem diag_odd (s k : ℕ) (_hs : 1 ≤ s) : diagonalTop s (s + 2 * k + 1) = s - 1 := by
  unfold diagonalTop; rw [min_eq_left (by omega), ite_eq_left (by omega)]

private theorem two_mul_tri (a : ℕ) : 2 * (a * (a + 1) / 2) = a * (a + 1) := by
  have h : 2 ∣ a * (a + 1) := by
    rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' h

private theorem charge_lt_int (w s d : ℕ) (hw : 1 ≤ w) (hd : d < s) :
    2 * (gradeCharge w s d : ℤ) = (2 * (w : ℤ) - 1) * (d : ℤ) * ((d : ℤ) + 1) := by
  unfold gradeCharge gradeCount
  rw [diag_lt s d hd]
  have hle : d * (d + 1) / 2 ≤ w * d * (d + 1) := by
    have h1 : d * (d + 1) / 2 ≤ d * (d + 1) := Nat.div_le_self _ _
    have h2 : d * (d + 1) ≤ w * d * (d + 1) := Nat.mul_le_mul_right (d + 1) (by nlinarith)
    exact h1.trans h2
  have ht := two_mul_tri d
  zify [hle] at *
  linarith

private theorem charge_even_int (w s k : ℕ) (hw : 1 ≤ w) :
    2 * (gradeCharge w s (s + 2 * k) : ℤ) =
      2 * (w : ℤ) * ((s : ℤ) + 2 * k) * ((s : ℤ) + 1) - (s : ℤ) * ((s : ℤ) + 1) := by
  unfold gradeCharge gradeCount
  rw [diag_even s k]
  have hle : s * (s + 1) / 2 ≤ w * (s + 2 * k) * (s + 1) := by
    have h1 : s * (s + 1) / 2 ≤ s * (s + 1) := Nat.div_le_self _ _
    have h2 : s * (s + 1) ≤ w * (s + 2 * k) * (s + 1) := Nat.mul_le_mul_right (s + 1) (by nlinarith)
    exact h1.trans h2
  have ht := two_mul_tri s
  zify [hle] at *
  linarith

private theorem charge_odd_int (w s k : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    2 * (gradeCharge w s (s + 2 * k + 1) : ℤ) =
      2 * (w : ℤ) * ((s : ℤ) + 2 * k + 1) * (s : ℤ) - ((s : ℤ) - 1) * (s : ℤ) := by
  unfold gradeCharge gradeCount
  rw [diag_odd s k hs, Nat.sub_add_cancel hs]
  have hle : (s - 1) * s / 2 ≤ w * (s + 2 * k + 1) * s := by
    have h1 : (s - 1) * s / 2 ≤ (s - 1) * s := Nat.div_le_self _ _
    have h2a : s - 1 ≤ w * (s + 2 * k + 1) := by
      calc s - 1 ≤ s + 2 * k + 1 := by omega
        _ = 1 * (s + 2 * k + 1) := by ring
        _ ≤ w * (s + 2 * k + 1) := Nat.mul_le_mul_right _ hw
    have h2 : (s - 1) * s ≤ w * (s + 2 * k + 1) * s := Nat.mul_le_mul_right s h2a
    exact h1.trans h2
  have ht : 2 * ((s - 1) * s / 2) = (s - 1) * s := by
    simpa [Nat.sub_add_cancel hs] using two_mul_tri (s - 1)
  zify [hle, hs] at *
  linarith

private theorem prefix_sums_int (w s L : ℕ) (hw : 1 ≤ w) (hL : L ≤ s) :
    2 * ((∑ d ∈ Finset.range L, gradeCount s d : ℕ) : ℤ) = (L : ℤ) * ((L : ℤ) + 1) ∧
    3 * ((∑ d ∈ Finset.range L, d * gradeCount s d : ℕ) : ℤ) = ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) ∧
    6 * ((∑ d ∈ Finset.range L, gradeCharge w s d : ℕ) : ℤ) = (2 * (w : ℤ) - 1) * ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) ∧
    24 * ((∑ d ∈ Finset.range L, d * gradeCharge w s d : ℕ) : ℤ) =
      (2 * (w : ℤ) - 1) * ((L : ℤ) - 1) * (L : ℤ) * ((L : ℤ) + 1) * (3 * (L : ℤ) - 2) := by
  induction L with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih (by omega)
    have hk : k < s := by omega
    have hgc : (gradeCount s k : ℤ) = (k : ℤ) + 1 := by
      unfold gradeCount; rw [diag_lt s k hk]; push_cast; ring
    have hch := charge_lt_int w s k hw hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h0, hgc]; push_cast; ring
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h1, Nat.cast_mul, hgc]; push_cast; ring
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h2]; push_cast; linarith
    · rw [Finset.sum_range_succ, Nat.cast_add, mul_add, h3, Nat.cast_mul]
      have hmul : 24 * ((k : ℤ) * (gradeCharge w s k : ℤ)) = 12 * (k : ℤ) * (2 * (gradeCharge w s k : ℤ)) := by ring
      rw [hmul, hch]; push_cast; ring

private theorem tail_pairs_sums_int (w s p : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s) :
    ((∑ d ∈ Finset.range (2 * p), gradeCount s (s + d) : ℕ) : ℤ) = (p : ℤ) * (2 * (s : ℤ) + 1) ∧
    ((∑ d ∈ Finset.range (2 * p), (s + d) * gradeCount s (s + d) : ℕ) : ℤ) =
      (p : ℤ) * (2 * (s : ℤ) * s + 2 * s) + (2 * (s : ℤ) + 1) * p * ((p : ℤ) - 1) ∧
    ((∑ d ∈ Finset.range (2 * p), gradeCharge w s (s + d) : ℕ) : ℤ) =
      (w : ℤ) * ((p : ℤ) * (2 * (s : ℤ) * s + 2 * s) + (2 * (s : ℤ) + 1) * p * ((p : ℤ) - 1)) - (p : ℤ) * s * s ∧
    6 * ((∑ d ∈ Finset.range (2 * p), (s + d) * gradeCharge w s (s + d) : ℕ) : ℤ) =
      3 * (2 * (w : ℤ) * ((2 * (s : ℤ) ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * ((p : ℤ) - 1)) -
        (2 * (s : ℤ) ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * ((p : ℤ) - 1)) +
      2 * (w : ℤ) * (4 * (s : ℤ) + 2) * ((p : ℤ) - 1) * p * (2 * p - 1) := by
  induction p with
  | zero => simp
  | succ k ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have step : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have gce : (gradeCount s (s + 2 * k) : ℤ) = (s : ℤ) + 1 := by
      unfold gradeCount; rw [diag_even s k]; push_cast; ring
    have gco : (gradeCount s (s + 2 * k + 1) : ℤ) = (s : ℤ) := by
      unfold gradeCount; rw [diag_odd s k hs, Nat.sub_add_cancel hs]
    have che := charge_even_int w s k hw
    have cho := charge_odd_int w s k hw hs
    have ha : s + (2 * k + 1) = s + 2 * k + 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h0, ha, gce, gco]
      push_cast; ring
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h1, ha,
          Nat.cast_mul, Nat.cast_mul, gce, gco]
      push_cast; ring
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, h2, ha]
      have h2sum : 2 * ((gradeCharge w s (s + 2 * k) : ℤ) + (gradeCharge w s (s + 2 * k + 1) : ℤ)) =
          2 * ((w : ℤ) * (((s : ℤ) + 2 * k) * ((s : ℤ) + 1) + ((s : ℤ) + 2 * k + 1) * (s : ℤ)) - (s : ℤ) * s) := by
        linarith
      push_cast; linarith
    · rw [step, Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add, mul_add, mul_add, h3, ha,
          Nat.cast_mul, Nat.cast_mul]
      have hm1 : 6 * (((s + 2 * k : ℕ) : ℤ) * (gradeCharge w s (s + 2 * k) : ℤ)) =
          3 * ((s : ℤ) + 2 * k) * (2 * (gradeCharge w s (s + 2 * k) : ℤ)) := by push_cast; ring
      have hm2 : 6 * (((s + 2 * k + 1 : ℕ) : ℤ) * (gradeCharge w s (s + 2 * k + 1) : ℤ)) =
          3 * ((s : ℤ) + 2 * k + 1) * (2 * (gradeCharge w s (s + 2 * k + 1) : ℤ)) := by push_cast; ring
      rw [hm1, hm2, che, cho]; push_cast; ring

private theorem moments_closed_even (w s p m0 m1 m2 m3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (e0 : 2 * (m0 : ℤ) = (s : ℤ) * (s + 1) + 2 * ((p : ℤ) * (2 * s + 1)))
    (e1 : 3 * (m1 : ℤ) = ((s : ℤ) - 1) * s * (s + 1) + 3 * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)))
    (e2 : 6 * (m2 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) +
      6 * ((w : ℤ) * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) - p * s * s))
    (e3 : 24 * (m3 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) * (3 * s - 2) +
      4 * (3 * (2 * (w : ℤ) * ((2 * s ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * (p - 1)) -
        (2 * s ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * (p - 1)) +
      2 * (w : ℤ) * (4 * s + 2) * (p - 1) * p * (2 * p - 1))) :
    moments w s (s + 2 * p) = (m0, m1, m2, m3) := by
  obtain ⟨p0, p1, p2, p3⟩ := prefix_sums_int w s s hw le_rfl
  obtain ⟨t0, t1, t2, t3⟩ := tail_pairs_sums_int w s p hw hs
  apply moments_proj_eq
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_add, Nat.cast_add]; linarith

private theorem moments_closed_odd (w s p m0 m1 m2 m3 : ℕ) (hw : 1 ≤ w) (hs : 1 ≤ s)
    (e0 : 2 * (m0 : ℤ) = (s : ℤ) * (s + 1) + 2 * ((p : ℤ) * (2 * s + 1)) + 2 * (s + 1))
    (e1 : 3 * (m1 : ℤ) = ((s : ℤ) - 1) * s * (s + 1) + 3 * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) +
      3 * ((s : ℤ) + 2 * p) * (s + 1))
    (e2 : 6 * (m2 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) +
      6 * ((w : ℤ) * ((p : ℤ) * (2 * s * s + 2 * s) + (2 * s + 1) * p * (p - 1)) - p * s * s) +
      3 * (2 * (w : ℤ) * (s + 2 * p) * (s + 1) - s * (s + 1)))
    (e3 : 24 * (m3 : ℤ) = (2 * (w : ℤ) - 1) * (s - 1) * s * (s + 1) * (3 * s - 2) +
      4 * (3 * (2 * (w : ℤ) * ((2 * s ^ 3 + 3 * s ^ 2 + s) * p + (4 * s ^ 2 + 4 * s) * p * (p - 1)) -
        (2 * s ^ 3 + s ^ 2 - s) * p - 2 * s ^ 2 * p * (p - 1)) +
      2 * (w : ℤ) * (4 * s + 2) * (p - 1) * p * (2 * p - 1)) +
      12 * ((s : ℤ) + 2 * p) * (2 * (w : ℤ) * (s + 2 * p) * (s + 1) - s * (s + 1))) :
    moments w s (s + 2 * p + 1) = (m0, m1, m2, m3) := by
  obtain ⟨p0, p1, p2, p3⟩ := prefix_sums_int w s s hw le_rfl
  obtain ⟨t0, t1, t2, t3⟩ := tail_pairs_sums_int w s p hw hs
  have gce : (gradeCount s (s + 2 * p) : ℤ) = (s : ℤ) + 1 := by
    unfold gradeCount; rw [diag_even s p]; push_cast; ring
  have che := charge_even_int w s p hw
  have hs2 : ((s + 2 * p : ℕ) : ℤ) = (s : ℤ) + 2 * (p : ℤ) := by push_cast; ring
  apply moments_proj_eq
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, gce]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hs2, gce]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add]; linarith
  · rw [Finset.sum_range_succ, Finset.sum_range_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    have hm : 24 * (((s + 2 * p : ℕ) : ℤ) * (gradeCharge w s (s + 2 * p) : ℤ)) =
        12 * ((s : ℤ) + 2 * p) * (2 * (gradeCharge w s (s + 2 * p) : ℤ)) := by rw [hs2]; ring
    rw [che] at hm
    linarith


theorem source_moments : moments 1048575 4100 46201 = (181042201, 4364747712950, 4576764967760806550, 141312057593092642801325) :=
  moments_closed_odd 1048575 4100 21050 181042201 4364747712950 4576764967760806550 141312057593092642801325 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cofactor_moments : moments 1048575 4099 46196 = (180979602, 4362741927244, 4574661751228737202, 141231741596096831933869) :=
  moments_closed_odd 1048575 4099 21048 180979602 4362741927244 4574661751228737202 141231741596096831933869 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem source_moments_40500 : moments 1048575 4200 40501 = (161304451, 3432676543450, 3599418474025262350, 97507793243788489904650) :=
  moments_closed_odd 1048575 4200 18150 161304451 3432676543450 3599418474025262350 97507793243788489904650 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem cofactor_moments_40495 : moments 1048575 4199 40496 = (161247152, 3431014857244, 3597676071608333052, 97448488715068096443994) :=
  moments_closed_odd 1048575 4199 18148 161247152 3431014857244 3597676071608333052 97448488715068096443994 (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ProximityPrize.SubmissionBinaryLower.B6412H16Moments
