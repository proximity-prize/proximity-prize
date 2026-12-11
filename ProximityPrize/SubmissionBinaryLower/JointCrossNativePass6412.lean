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
      have hint : 207953757-666*n₀-666*n₁-666*e-933*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 213196632-(t+5242874)-666*n₀-666*n₁-666*e-932*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P802
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3394449315969246561638+616705215822954*(t+5242874)+1572986330165088*n₀+786363799274460*n₁-714204015924028*n₃+25558122072*e-33171805736722*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P803
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3394417977969998090041+616704398601351*(t+5242874)+1573013633251274*n₀+786392144725490*n₁-713996998757714*n₃+54945561216*e-33185455253250*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P804
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3394384204964230174707+616690749084823*(t+5242874)+1573042910441444*n₀+786421421915660*n₁-713996998757714*n₃+84222751386*e-33158112260449*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases fail with f|f|f|f|f
    · apply z0
      unfold P800
      rw [e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 207953757-666*n₀-666*n₁-666*e-933*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 213196632-(t+5242874)-666*n₀-666*n₁-666*e-932*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P805
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6788898587404161285201+1233410423554605*(t+5242874)+3145972639693018*n₀+1572727588232206*n₁-1428408022477462*n₃+51116244144*e-66343611038199*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P806
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6788835911405664342007+1233408789111399*(t+5242874)+3146027245865390*n₀+1572784279134266*n₁-1427993988144834*n₃+109891122432*e-66370910071255*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P807
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6788768365394128511339+1233381490078343*(t+5242874)+3146085800245730*n₀+1572842833514606*n₁-1427993988144834*n₃+168445502772*e-66316224085653*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
