import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_1_0
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_1_1
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_1_2
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_1_3
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_1_4
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_2_0
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_2_1
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_2_5
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_2_6
import ProximityPrize.SubmissionBinaryLower.JointCrossCut6412_2_7
import ProximityPrize.SubmissionBinaryLower.BandFullShear6411
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
set_option autoImplicit false
set_option maxHeartbeats 1100000
theorem allPass1 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x) (p0 : alphaNonzeroCrossJoint6412.PriceFailure x) (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x) (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P800 x ∧ ¬P801 x ∧ ¬P802 x ∧ ¬P803 x ∧ ¬P804 x :=
  ⟨close1_0 x src p0 p1 p2 p3 p4 a102 a107 a701, close1_1 x src p0 p1 p2 p3 p4 a102 a107 a701, close1_2 x src p0 p1 p2 p3 p4 a102 a107 a701, close1_3 x src p0 p1 p2 p3 p4 a102 a107 a701, close1_4 x src p0 p1 p2 p3 p4 a102 a107 a701⟩
theorem allPass2 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x) (p0 : alphaNonzeroCrossJoint6412.PriceFailure x) (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x) (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P800 x ∧ ¬P801 x ∧ ¬P805 x ∧ ¬P806 x ∧ ¬P807 x :=
  ⟨close2_0 x src p0 p1 p2 p3 p4 a102 a107 a701, close2_1 x src p0 p1 p2 p3 p4 a102 a107 a701, close2_5 x src p0 p1 p2 p3 p4 a102 a107 a701, close2_6 x src p0 p1 p2 p3 p4 a102 a107 a701, close2_7 x src p0 p1 p2 p3 p4 a102 a107 a701⟩
theorem nativePass (q : ℕ) (hq : q=1 ∨ q=2) (x : ℕ→ℚ) (t n₀ n₁ n₃ e tau : ℤ) (e1 : x 1 = ((t : ℤ):ℚ)) (e2 : x 2 = (((t+5242874) : ℤ):ℚ)) (e4 : x 4 = ((n₀ : ℤ):ℚ)) (e5 : x 5 = ((n₁ : ℤ):ℚ)) (e6 : x 6 = ((n₃ : ℤ):ℚ)) (e7 : x 7 = ((e : ℤ):ℚ)) (e23 : x 23 = ((tau : ℤ):ℚ)) (ok1 : q=1 → ¬P800 x ∧ ¬P801 x ∧ ¬P802 x ∧ ¬P803 x ∧ ¬P804 x) (ok2 : q=2 → ¬P800 x ∧ ¬P801 x ∧ ¬P805 x ∧ ¬P806 x ∧ ¬P807 x) : B6411FullBandShear.AffinePass q t n₀ n₁ n₃ e 0 tau := by
  by_contra fail
  rw [B6411FullBandShear.affine_failure q hq] at fail
  rcases hq with rfl|rfl
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok1 rfl
    rcases fail with f|f|f|f|f
    · apply z0
      unfold P800
      rw [e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 179079657-666*n₀-666*n₁-666*e-933*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 184322532-(t+5242874)-666*n₀-666*n₁-666*e-932*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P802
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3404903600970150529100+618695161528716*(t+5242874)+1572986579293044*n₀+786364048402416*n₁-712782520730140*n₃+25807250028*e-33171793549862*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P803
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3404873738348935433455+618694341670003*(t+5242874)+1573013883320954*n₀+786392394795170*n₁-712573746306842*n₃+55195630896*e-33185443066390*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P804
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3404838696045094413621+618680692153475*(t+5242874)+1573043160511124*n₀+786421671985340*n₁-712573746306842*n₃+84472821066*e-33158100073589*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases fail with f|f|f|f|f
    · apply z0
      unfold P800
      rw [e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 179079657-666*n₀-666*n₁-666*e-933*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 184322532-(t+5242874)-666*n₀-666*n₁-666*e-932*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P805
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6809807157268805374425+1237390314940019*(t+5242874)+3145973137948930*n₀+1572728086488118*n₁-1425565032108334*n₃+51614500056*e-66343586664479*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P806
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6809747432026375183135+1237388675222593*(t+5242874)+3146027746004750*n₀+1572784779273626*n₁-1425147483261738*n₃+110391261792*e-66370885697535*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P807
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6809677347418693143467+1237361376189537*(t+5242874)+3146086300385090*n₀+1572843333653966*n₁-1425147483261738*n₃+168945642132*e-66316199711933*tau≤0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
#print axioms nativePass
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
