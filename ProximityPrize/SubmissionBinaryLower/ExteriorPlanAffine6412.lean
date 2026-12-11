import ProximityPrize.SubmissionBinaryLower.ExteriorVerifiedrect06412
import ProximityPrize.SubmissionBinaryLower.ExteriorVerifiedrect16412
import ProximityPrize.SubmissionBinaryLower.ExteriorVerifiedcorner106412
import ProximityPrize.SubmissionBinaryLower.ExteriorVerifiedcorner116412
import ProximityPrize.SubmissionBinaryLower.ExteriorVerifiedcorner126412
import ProximityPrize.SubmissionBinaryLower.ExteriorVerifiedcorner206412
import ProximityPrize.SubmissionBinaryLower.ExteriorVerifiedcorner216412
import ProximityPrize.SubmissionBinaryLower.ExteriorVerifiedcorner226412
namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1100000
theorem nativeRows_pass6412 (tag : Bool) (a : Profile) (r : ℤ) (x : Fin 21→ℚ) (s2e : ℚ)
    (rows : ExteriorShapes6412.NativeRows x a.wf a.tau a.n0 a.n1 a.n3 a.e2 a.e1
      ((a.wf-5242874:ℤ):ℚ) s2e r) : ExteriorLowerPass6412 tag a r := by
  refine ⟨rect0_6412 tag a r x s2e rows,rect1_6412 tag a r x s2e rows,?_⟩
  intro q hq c
  rcases hq with rfl|rfl <;> fin_cases c
  · exact corner10_6412 tag a r x s2e rows
  · exact corner11_6412 tag a r x s2e rows
  · exact corner12_6412 tag a r x s2e rows
  · exact corner20_6412 tag a r x s2e rows
  · exact corner21_6412 tag a r x s2e rows
  · exact corner22_6412 tag a r x s2e rows
private theorem moments_line (M : Fin 8→ℕ) (q H h W T tau a k : ℤ) :
    35*q*momentFormula M W (T-k*H) q h tau a =
      (40*q-H)*momentFormula M W (T-k*(5*q)) q 0 tau a+
      (H-5*q-h)*momentFormula M W (T-k*(40*q)) q 0 tau a+
      h*momentFormula M W (T-k*(40*q)) q (35*q) tau a := by
  unfold momentFormula
  ring

theorem exterior_positive6412 (tag : Bool) (q H h : ℕ) (hq : q=1 ∨ q=2) (hi : H≤40*q) (room : h+5*q≤H)
    (a : Profile) (r : ℤ) (positive : ∀ c : Fin 3, 0<exteriorRaw6412 tag q (cornerHeight q c) (cornerSpectral q c) a r) :
    0<exteriorRaw6412 tag q H h a r := by
  have p₀ : 0<exteriorRaw6412 tag q (5*q) 0 a r := positive 0
  have p₁ : 0<exteriorRaw6412 tag q (40*q) 0 a r := positive 1
  have p₂ : 0<exteriorRaw6412 tag q (40*q) (35*q) a r := positive 2
  have debtLine : 35*(q:ℤ)*debtFormula12 tag q H a.counts =
      (40*(q:ℤ)-H)*debtFormula12 tag q (5*q) a.counts+
      ((H:ℤ)-5*q-h)*debtFormula12 tag q (40*q) a.counts+
      h*debtFormula12 tag q (40*q) a.counts := by
    unfold debtFormula12
    push_cast
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have eq : 35*(q:ℤ)*rawMargin12 tag q H h a =
      (40*(q:ℤ)-H)*rawMargin12 tag q (5*q) 0 a +
      ((H:ℤ)-5*q-h)*rawMargin12 tag q (40*q) 0 a +
      h*rawMargin12 tag q (40*q) (35*q) a := by
    unfold rawMargin12
    push_cast
    have lhs := moments_line (sourceMoments12 tag) q H h (planWidth12 tag a.counts)
      (q*(selectedPlan12 tag).seed) a.tau 1 0
    have rhs := moments_line (cofactorMoments12 tag) q H h (planWidth12 tag a.counts-a.wf)
      (q*(selectedPlan12 tag).seed) a.tau 2 1
    simp only [zero_mul,sub_zero,one_mul] at lhs rhs
    linear_combination lhs-rhs-2*debtLine
  have delta : 35*(q:ℤ)*exteriorDelta6412 tag q H h =
      (40*(q:ℤ)-H)*exteriorDelta6412 tag q (5*q) 0 +
      ((H:ℤ)-5*q-h)*exteriorDelta6412 tag q (40*q) 0 +
      h*exteriorDelta6412 tag q (40*q) (35*q) := by
    unfold exteriorDelta6412 exteriorSlope6412
    push_cast
    ring
  have eq' : 35*(q:ℤ)*exteriorRaw6412 tag q H h a r =
      (40*(q:ℤ)-H)*exteriorRaw6412 tag q (5*q) 0 a r +
      ((H:ℤ)-5*q-h)*exteriorRaw6412 tag q (40*q) 0 a r +
      h*exteriorRaw6412 tag q (40*q) (35*q) a r := by
    unfold exteriorRaw6412
    linear_combination eq+r*delta
  have qp : 0<q := by omega
  have z₀ : 0≤40*(q:ℤ)-H := by omega
  have z₁ : 0≤(H:ℤ)-5*q-h := by omega
  have z₂ : 0≤(h:ℤ) := by omega
  by_contra! bad
  have left := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤35*(q:ℤ)) bad
  rcases (show 0<40*(q:ℤ)-H ∨ 0<(H:ℤ)-5*q-h ∨ 0<(h:ℤ) by omega) with e|e|e
  · have a := mul_pos e p₀
    have b := mul_nonneg z₁ p₁.le
    have c := mul_nonneg z₂ p₂.le
    omega
  · have a := mul_nonneg z₀ p₀.le
    have b := mul_pos e p₁
    have c := mul_nonneg z₂ p₂.le
    omega
  · have a := mul_nonneg z₀ p₀.le
    have b := mul_nonneg z₁ p₁.le
    have c := mul_pos e p₂
    omega


#print axioms nativeRows_pass6412
end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
