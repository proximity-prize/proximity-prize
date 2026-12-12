import ProximityPrize.SubmissionBinaryLower.JointCrossCuts6413_0
import ProximityPrize.SubmissionBinaryLower.JointCrossCuts6413_1
import ProximityPrize.SubmissionBinaryLower.BandFullShear6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
set_option autoImplicit false
set_option maxHeartbeats 1200000
theorem allPass1 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : alphaNonzeroCrossJoint6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P800 x ∧ ¬P801 x ∧ ¬P802 x ∧ ¬P803 x ∧ ¬P804 x :=
  ⟨close_0 x src p0 p1 p2 p3 p4 a102 a107 a701, close_1 x src p0 p1 p2 p3 p4 a102 a107 a701,
   close_2 x src p0 p1 p2 p3 p4 a102 a107 a701, close_3 x src p0 p1 p2 p3 p4 a102 a107 a701,
   close_4 x src p0 p1 p2 p3 p4 a102 a107 a701⟩
theorem allPass2 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : alphaNonzeroCrossJoint6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P800 x ∧ ¬P801 x ∧ ¬P805 x ∧ ¬P806 x ∧ ¬P807 x :=
  ⟨close_0 x src p0 p1 p2 p3 p4 a102 a107 a701, close_1 x src p0 p1 p2 p3 p4 a102 a107 a701,
   close_5 x src p0 p1 p2 p3 p4 a102 a107 a701, close_6 x src p0 p1 p2 p3 p4 a102 a107 a701,
   close_7 x src p0 p1 p2 p3 p4 a102 a107 a701⟩
theorem nativePass (q : ℕ) (hq : q=1 ∨ q=2) (x : ℕ→ℚ) (t n₀ n₁ n₃ e tau : ℤ)
    (_e1 : x 1 = ((t : ℤ):ℚ)) (e2 : x 2 = (((t+5242874) : ℤ):ℚ))
    (e4 : x 4 = ((n₀ : ℤ):ℚ)) (e5 : x 5 = ((n₁ : ℤ):ℚ)) (e6 : x 6 = ((n₃ : ℤ):ℚ))
    (e7 : x 7 = ((e : ℤ):ℚ)) (e23 : x 23 = ((tau : ℤ):ℚ))
    (ok1 : q=1 → ¬P800 x ∧ ¬P801 x ∧ ¬P802 x ∧ ¬P803 x ∧ ¬P804 x)
    (ok2 : q=2 → ¬P800 x ∧ ¬P801 x ∧ ¬P805 x ∧ ¬P806 x ∧ ¬P807 x) :
    B6411FullBandShear.AffinePass q t n₀ n₁ n₃ e e tau := by
  by_contra fail
  rw [B6411FullBandShear.affine_failure q hq] at fail
  rcases hq with rfl|rfl
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok1 rfl
    rcases fail with f|f|f|f|f
    · apply z0
      unfold P800
      rw [e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 253580589-670*n₀-670*n₁-510*e-933*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 258823464-(t+5242874)-670*n₀-670*n₁-510*e-932*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P802
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -4709932125173308631258+854626025387954*(t+5242874)+2245901366940016*n₀+1122820679571348*n₁-1004594435800888*n₃+28360458019840*e-34814476948572*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P803
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -4709850106415919114457+854624946339001*(t+5242874)+2245928121854358*n₀+1122848852450344*n₁-1004336307234104*n₃+28232412922600*e-34828126465100*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P804
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -4709818339154051076963+854611296822473*(t+5242874)+2245957574883508*n₀+1122878305479494*n₁-1004336307234104*n₃+28254832392550*e-34800783472299*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases fail with f|f|f|f|f
    · apply z0
      unfold P800
      rw [e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 253580589-670*n₀-670*n₁-510*e-933*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 258823464-(t+5242874)-670*n₀-670*n₁-510*e-932*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P805
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -9419864191470642421265+1709252040092255*(t+5242874)+4491802705805254*n₀+2245641345107172*n₁-2009188859043312*n₃+56720915685440*e-69628953461899*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P806
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -9419700153955863387663+1709249881994349*(t+5242874)+4491856215633938*n₀+2245697690865164*n₁-2008672601909744*n₃+56464825490960*e-69656252494955*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P807
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -9419636619432127312675+1709222582961293*(t+5242874)+4491915121692238*n₀+2245756596923464*n₁-2008672601909744*n₃+56509664430860*e-69601566509353*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
