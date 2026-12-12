import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleCases
import ProximityPrize.SubmissionBinaryLower.H16TotalDecision6407
import ProximityPrize.SubmissionBinaryLower.H16Total6410
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle

open Polynomial B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407NativePlace
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

private theorem rat_pos {n : ℤ} (h : 0 < (n : ℚ)) : 0 < n := by exact_mod_cast h

theorem encoded_rooms_pos {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d) :
    0 ≤ (207561319 : ℤ) - 160 * ((d.D.n0 : ℤ) + d.D.n1 + exceptional d.D) + 1940 * d.D.n3 ∧
    0 ≤ (212804194 : ℤ) - d.D.W_F - 160 * ((d.D.n0 : ℤ) + d.D.n1 + exceptional d.D) + 1940 * d.D.n3 := by
  have hsum := d.D.n_sum_eq_N
  have hacard : 1481627 ≤ d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 := by
    rw [d.D.a_sum_eq_card]; exact d.D.hAz_card
  have hshl : d.D.a0 + d.D.a1 + d.D.a2 + d.D.a3 ≤ 1482999 := by
    rw [d.D.a_sum_eq_card]; exact low.shell
  have hle := d.D.a_le_n
  have hgap := low.gapHi
  rw [gap_native] at hgap
  have hwlo : 5242874 ≤ d.D.W_F := by have := d.D.hWF_lo; change 5242875 ≤ d.D.W_F + 1 at this; omega
  have hwhi : d.D.W_F ≤ 5543000 := low.degreeHi
  have hn3 : d.D.n3 ≤ 21119 := low.n3Cap
  have hchg : exceptional d.D + 3 * d.D.n3 ≤ 63358 := native_charge d window low
  change d.D.n0 + d.D.n1 + d.D.n2 + d.D.n3 = 2097152 at hsum
  omega

theorem failure_of_encoded {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (no : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) := by
  obtain ⟨hr1, hr2⟩ := encoded_rooms_pos d window low
  by_contra bad
  apply no
  unfold PriceFailure at bad
  push Not at bad
  obtain ⟨h₁, h₂, h₃, h₄⟩ := bad
  refine ⟨hr1, hr2, ?_⟩
  intro qp hq upper
  apply rat_pos
  rcases hq with rfl | rfl <;> cases upper <;>
    simp only [B6407H16Total.encodedMargin, ↓reduceIte, OfNat.ofNat_ne_one, Bool.false_eq_true] <;>
    push_cast <;>
    linarith only [h₁, h₂, h₃, h₄]

private theorem rat_nonneg {n : ℤ} (h : (0 : ℚ) ≤ n) : 0 ≤ n := by exact_mod_cast h

theorem extFailure_of_encoded {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (no : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ExtPriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) := by
  by_contra bad
  apply no
  left
  unfold ExtPriceFailure at bad
  push Not at bad
  obtain ⟨hr1, hr2, h₁, h₂, h₃, h₄⟩ := bad
  refine ⟨rat_nonneg (by push_cast; linarith only [hr1]),
    rat_nonneg (by push_cast; linarith only [hr2]), ?_⟩
  intro qp hq upper
  apply rat_pos
  rcases hq with rfl | rfl <;> cases upper <;>
    simp only [B6412H16Total.encodedMargin, ↓reduceIte, OfNat.ofNat_ne_one, Bool.false_eq_true] <;>
    push_cast <;>
    linarith only [h₁, h₂, h₃, h₄]

/-- When the scored D2 ticket fails, the native witness lands in one of
the five listed branch patterns. -/
theorem native_remaining {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d) (mi : MarkedMiddleInputs d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) (m21 : s.M21 = 0)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaid6410 : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ∃ w : Witness d.D s, Remaining w := by
  obtain ⟨w⟩ := realize s p0 m21 (nativeWindow low)
  exact ⟨w, remaining_of_failure d window low mi w (failure_of_encoded d window low unpaid)
    (extFailure_of_encoded d unpaid6410)⟩

theorem remaining_of_middle_zero {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d) (mi : MarkedMiddleInputs d)
    (s : KerD45Syzygy d.D) (middle : d.D.gj 1 = 0)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (unpaid6410 : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ∃ w : Witness d.D s, Remaining w := by
  let delta := s.p.comp ((Polynomial.X : K[X]) ^ 2)
  have hd : delta ≠ 0 := fun h => s.hp ((comp_X_sq_eq_zero_iff _).mp h)
  have wr := (native_Wronskians s).1
  change (d.D.gj 2 * d.D.gj 1).derivative = delta * s.M21.comp (Polynomial.X ^ 2) at wr
  rw [middle, mul_zero, derivative_zero] at wr
  have m21 := (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp wr.symm).resolve_left hd)
  exact native_remaining d window low mi s (native_P0_zero_of_middle_zero s middle) m21 unpaid unpaid6410

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
