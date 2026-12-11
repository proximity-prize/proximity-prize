import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleCases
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

theorem failure_of_encoded {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (no : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D) := by
  have h := B6410H16Total.conservative_of_not_encodedPass
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _) no
  unfold PriceFailure
  obtain ⟨hmain, h2520, h2150, h1750⟩ := h
  have h2520' : ((-5516007071693 : ℚ) + 1000000 * d.D.W_F + 2732539 * d.D.n0 + 1366210 * d.D.n1 - 982379 * d.D.n3 + exceptional d.D ≤ 0) := by
    unfold B6410H16Total.row_u2520 at h2520
    have hq : ((-5516007071693 + 1000000 * (d.D.W_F : ℤ) + 2732539 * d.D.n0 + 1366210 * d.D.n1 - 982379 * d.D.n3 + 1 * exceptional d.D : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h2520
    push_cast at hq; linarith only [hq]
  have h2150' : ((-5516401470995 : ℚ) + 1000000 * d.D.W_F + 2739543 * d.D.n0 + 1369712 * d.D.n1 - 879121 * d.D.n3 + exceptional d.D ≤ 0) := by
    unfold B6410H16Total.row_u2150 at h2150
    have hq : ((-5516401470995 + 1000000 * (d.D.W_F : ℤ) + 2739543 * d.D.n0 + 1369712 * d.D.n1 - 879121 * d.D.n3 + 1 * exceptional d.D : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h2150
    push_cast at hq; linarith only [hq]
  have h1750' : ((-5517723157763 : ℚ) + 1000000 * d.D.W_F + 2747029 * d.D.n0 + 1373455 * d.D.n1 - 717267 * d.D.n3 + exceptional d.D ≤ 0) := by
    unfold B6410H16Total.row_u1750 at h1750
    have hq : ((-5517723157763 + 1000000 * (d.D.W_F : ℤ) + 2747029 * d.D.n0 + 1373455 * d.D.n1 - 717267 * d.D.n3 + 1 * exceptional d.D : ℤ) : ℚ) ≤ 0 := by exact_mod_cast h1750
    push_cast at hq; linarith only [hq]
  rcases hmain with hw | hc
  · refine ⟨Or.inl ?_, h2520', h2150', h1750'⟩
    unfold B6410H16Total.row_Wfl at hw
    have hq : ((-5487588728946 + 1000000 * (d.D.W_F : ℤ) - 72015 * d.D.n0 - 72015 * d.D.n1 - 1572315 * d.D.n3 - 72015 * exceptional d.D : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hw
    push_cast at hq; linarith only [hq]
  · refine ⟨Or.inr ?_, h2520', h2150', h1750'⟩
    unfold B6410H16Total.row_cor at hc
    have hq : ((-5516487024718 + 1000000 * (d.D.W_F : ℤ) + 1359185 * d.D.n0 + 1037101 * d.D.n1 - 1782624 * d.D.n3 + 0 * exceptional d.D : ℤ) : ℚ) ≤ 0 := by exact_mod_cast hc
    push_cast at hq; linarith only [hq]

/-- When the scored D2 ticket fails, the native witness lands in one of
the five listed branch patterns. -/
theorem native_remaining {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0 = 0) (m21 : s.M21 = 0)
    (unpaid : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ∃ w : Witness d.D s, Remaining w := by
  obtain ⟨w⟩ := realize s p0 m21 (nativeWindow low)
  exact ⟨w, remaining_of_failure d window low w (failure_of_encoded d unpaid)⟩

theorem remaining_of_middle_zero {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (middle : d.D.gj 1 = 0)
    (unpaid : ¬B6410H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ∃ w : Witness d.D s, Remaining w := by
  let delta := s.p.comp ((Polynomial.X : K[X]) ^ 2)
  have hd : delta ≠ 0 := fun h => s.hp ((comp_X_sq_eq_zero_iff _).mp h)
  have wr := (native_Wronskians s).1
  change (d.D.gj 2 * d.D.gj 1).derivative = delta * s.M21.comp (Polynomial.X ^ 2) at wr
  rw [middle, mul_zero, derivative_zero] at wr
  have m21 := (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp wr.symm).resolve_left hd)
  exact native_remaining d window low s (native_P0_zero_of_middle_zero s middle) m21 unpaid

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
