import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleCases
import ProximityPrize.SubmissionBinaryLower.H16TotalDecision6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle

open Polynomial B6402HardFactor B6407Table4Common B6407NativeLabelAssembly B6407NativePlace
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

private theorem rat_nonneg {n : ℤ} (h : 0 ≤ (n : ℚ)) : 0 ≤ n := by exact_mod_cast h
private theorem rat_pos {n : ℤ} (h : 0 < (n : ℚ)) : 0 < n := by exact_mod_cast h

private theorem failure_of_affine (x : ℕ → ℚ) (wf n0 n1 n3 E : ℤ)
    (a : x 1=wf) (b : x 2=n0) (c : x 3=n1) (d : x 4=n3) (e : x 5=E)
    (no : ¬B6407H16Total.EncodedPass wf n0 n1 n3 E) : PriceFailure x := by
  by_contra bad
  apply no
  unfold PriceFailure at bad
  push_neg at bad
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := bad
  rw [b,c,d,e] at h₁
  rw [a,b,c,d,e] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply rat_nonneg
    push_cast
    linarith only [h₁]
  · apply rat_nonneg
    push_cast
    linarith only [h₂]
  · intro q hq upper
    apply rat_pos
    rcases hq with rfl|rfl <;> cases upper <;>
      norm_num [B6407H16Total.encodedMargin] <;> push_cast <;>
      linarith only [h₃,h₄,h₅,h₆]

theorem failure_of_encoded (D : KerD45Data) (x : Fin 21 → ℚ)
    (no : ¬B6407H16Total.EncodedPass D.W_F D.n0 D.n1 D.n3 (exceptional D)) :
    PriceFailure (sample D x) := by
  apply failure_of_affine _ _ _ _ _ _ _ _ _ _ _ no <;>
    simp only [sample,Int.cast_natCast]

/-- When the scored D2 ticket fails, the native witness lands in one of
the five listed branch patterns. -/
theorem native_remaining {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (p0 : s.P0=0) (m21 : s.M21=0)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ∃ w : Witness d.D s, Remaining w := by
  obtain ⟨w⟩ := realize s p0 m21 (nativeWindow low)
  exact ⟨w,remaining_of_failure d window low w (failure_of_encoded d.D w.point unpaid)⟩

theorem remaining_of_middle_zero {u₀ u₁ : I → K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    (s : KerD45Syzygy d.D) (middle : d.D.gj 1=0)
    (unpaid : ¬B6407H16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) :
    ∃ w : Witness d.D s, Remaining w := by
  let delta := s.p.comp ((Polynomial.X : K[X])^2)
  have hd : delta ≠ 0 := fun h => s.hp ((comp_X_sq_eq_zero_iff _).mp h)
  have wr := (native_Wronskians s).1
  change (d.D.gj 2*d.D.gj 1).derivative=delta*s.M21.comp (Polynomial.X^2) at wr
  rw [middle,mul_zero,derivative_zero] at wr
  have m21 := (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp wr.symm).resolve_left hd)
  exact native_remaining d window low s (native_P0_zero_of_middle_zero s middle) m21 unpaid



end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
