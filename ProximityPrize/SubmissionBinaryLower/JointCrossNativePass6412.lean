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
    (p5 : P810 x ∨ P811 x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P800 x ∧ ¬P801 x ∧ ¬P802 x ∧ ¬P803 x ∧ ¬P804 x :=
  ⟨close_0 x src p0 p1 p2 p3 p4 p5 a102 a107 a701, close_1 x src p0 p1 p2 p3 p4 p5 a102 a107 a701,
   close_2 x src p0 p1 p2 p3 p4 p5 a102 a107 a701, close_3 x src p0 p1 p2 p3 p4 p5 a102 a107 a701,
   close_4 x src p0 p1 p2 p3 p4 p5 a102 a107 a701⟩
theorem allPass2 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p0 : alphaNonzeroCrossJoint6412.PriceFailure x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p4 : B6412DirectRaw.SecondPlaneUpper x)
    (p5 : P810 x ∨ P811 x) (a102 : P102 x) (a107 : P107 x) (a701 : P701 x) : ¬P800 x ∧ ¬P801 x ∧ ¬P805 x ∧ ¬P806 x ∧ ¬P807 x :=
  ⟨close_0 x src p0 p1 p2 p3 p4 p5 a102 a107 a701, close_1 x src p0 p1 p2 p3 p4 p5 a102 a107 a701,
   close_5 x src p0 p1 p2 p3 p4 p5 a102 a107 a701, close_6 x src p0 p1 p2 p3 p4 p5 a102 a107 a701,
   close_7 x src p0 p1 p2 p3 p4 p5 a102 a107 a701⟩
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
      have hint : 212134704-570*n₀-570*n₁-570*e-792*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 217377579-(t+5242874)-570*n₀-570*n₁-570*e-791*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P802
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3471914397832474513840+630142197325748*(t+5242874)+1651049340649110*n₀+825402467278434*n₁-739168919051790*n₃+22513833590*e-26440785434184*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P803
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3471867267466990279922+630141442438113*(t+5242874)+1651065515616098*n₀+825419631321656*n₁-739014137253538*n₃+40666633280*e-26449132306080*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P804
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -3471847746799390039478+630133095566217*(t+5242874)+1651083571410338*n₀+825437687115896*n₁-739014137253538*n₃+58722427520*e-26432406885456*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases fail with f|f|f|f|f
    · apply z0
      unfold P800
      rw [e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 212134704-570*n₀-570*n₁-570*e-792*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P801
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : 217377579-(t+5242874)-570*n₀-570*n₁-570*e-791*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P805
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6943828754485959080542+1260284387177361*(t+5242874)+3302098661715718*n₀+1650804924767200*n₁-1478337829336238*n₃+45027667180*e-52881570554736*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P806
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6943734493754990612706+1260282877402091*(t+5242874)+3302131011649694*n₀+1650839252853644*n₁-1478028265739734*n₃+81333266560*e-52898264298528*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P807
      rw [e2, e4, e5, e6, e7, e23]
      norm_num [B6411FullBandShear.affineWeight,B6411FullBandShear.encodedCorner] at f
      have hint : -6943695452419790131818+1260266183658299*(t+5242874)+3302167123238174*n₀+1650875364442124*n₁-1478028265739734*n₃+117444855040*e-52864813457280*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.jointCrossPass6412
