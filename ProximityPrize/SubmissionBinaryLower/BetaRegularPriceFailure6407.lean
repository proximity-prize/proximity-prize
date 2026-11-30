import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407
import ProximityPrize.SubmissionBinaryLower.BetaMarkedRegularOnly6407
import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegularRows
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked

open BetaKernel.Table.pureRegular
set_option autoImplicit false
set_option maxHeartbeats 2300000

private theorem rat_nonneg {n : ℤ} (h : 0≤(n:ℚ)) : 0≤n := by exact_mod_cast h
private theorem rat_pos {n : ℤ} (h : 0<(n:ℚ)) : 0<n := by exact_mod_cast h

/-- The two integer room comparisons and four integer positivity tests
are the same D2 price used in the corrected rational core. -/
theorem total_failure_of_encoded {x : ℕ→ℚ} {WF n₀ n₁ n₃ E : ℤ}
    (a : x 1=WF) (b : x 3=n₀) (c : x 4=n₁) (d : x 5=n₃) (e : x 6=E)
    (no : ¬B6407H16Total.EncodedPass WF n₀ n₁ n₃ E) : TotalFailure x := by
  by_contra bad
  apply no
  unfold TotalFailure at bad
  push_neg at bad
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := bad
  unfold Predicate31 at h₁
  unfold Predicate35 at h₂
  unfold Predicate36 at h₃
  unfold Predicate37 at h₄
  unfold Predicate38 at h₅
  unfold Predicate39 at h₆
  rw [b,c,d,e] at h₁
  rw [a,b,c,d,e] at h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_⟩
  · apply rat_nonneg
    push_cast
    linarith only [le_of_not_gt h₁]
  · apply rat_nonneg
    push_cast
    linarith only [le_of_not_gt h₂]
  · intro q hq upper
    apply rat_pos
    rcases hq with rfl|rfl <;> cases upper <;>
      norm_num [B6407H16Total.encodedMargin] <;> push_cast <;>
      linarith only [lt_of_not_ge h₃,lt_of_not_ge h₄,lt_of_not_ge h₅,lt_of_not_ge h₆]

/-- Failure of the actual-τ test becomes the same three rational alternatives
in the corrected core, with zero finite-one marks. -/
theorem shear_failure_of_unmarked {x : ℕ→ℚ} {t n₀ n₁ n₃ E tau : ℤ}
    (a : x 8=t) (b : x 3=n₀) (c : x 4=n₁) (d : x 5=n₃) (e : x 6=E)
    (f : x 9=0) (r : x 2=tau) (no : ¬AffinePass t n₀ n₁ n₃ E 0 tau) :
    ShearFailure x := by
  by_contra bad
  apply no
  unfold ShearFailure at bad
  push_neg at bad
  obtain ⟨h₁,h₂,h₃⟩ := bad
  unfold Predicate32 at h₁
  unfold Predicate33 at h₂
  unfold Predicate34 at h₃
  rw [b,c,e,f,r] at h₁
  rw [a,b,c,e,f,r] at h₂
  rw [a,b,c,d,e,f,r] at h₃
  refine ⟨?_,?_,?_⟩
  · apply rat_nonneg
    push_cast
    linarith only [le_of_not_gt h₁]
  · apply rat_nonneg
    push_cast
    linarith only [le_of_not_gt h₂]
  · apply rat_pos
    unfold affineMargin
    push_cast
    linarith only [lt_of_not_ge h₃]

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
