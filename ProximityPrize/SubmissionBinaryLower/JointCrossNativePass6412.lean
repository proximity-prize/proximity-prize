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
    B6411FullBandShear.AffinePass q t n₀ n₁ n₃ e 0 tau := by
  by_contra fail
  rw [B6411FullBandShear.affine_failure q hq] at fail
  rcases hq with rfl|rfl
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok1 rfl
    rcases fail with f|f|f|f|f
    · apply z0
      unfold P800
      rw [e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 254228103-670*n₀-670*n₁-670*e-933*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 259470978-(t+5242874)-670*n₀-670*n₁-670*e-932*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P802
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6869532539341743044512+1246716090487954*(t+5242874)+3276245719540016*n₀+1637924410371348*n₁-1465490064600888*n₃+38362377600*e-50787968448572*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P803
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6869449821885049774869+1246715011439001*(t+5242874)+3276272474454358*n₀+1637952583250344*n₁-1465231936034104*n₃+67952844520*e-50801617965100*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P804
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6869418083087732061305+1246701361922473*(t+5242874)+3276301927483508*n₀+1637982036279494*n₁-1465231936034104*n₃+97405873670*e-50774274972299*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases fail with f|f|f|f|f
    · apply z0
      unfold P800
      rw [e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 254228103-670*n₀-670*n₁-670*e-933*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 259470978-(t+5242874)-670*n₀-670*n₁-670*e-932*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P805
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -13739065019817347632947+2493432170292255*(t+5242874)+6552491411005254*n₀+3275848806707172*n₁-2930980116643312*n₃+76724755200*e-101575936461899*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P806
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -13738899584903961093661+2493430012194349*(t+5242874)+6552544920833938*n₀+3275905152465164*n₁-2930463859509744*n₃+135905689040*e-101603235494955*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P807
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -13738836107309325666533+2493402713161293*(t+5242874)+6552603826892238*n₀+3275964058523464*n₁-2930463859509744*n₃+194811747340*e-101548549509353*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
