import ProximityPrize.SubmissionBinaryLower.CrossDirectCuts6413_0
import ProximityPrize.SubmissionBinaryLower.CrossDirectCuts6413_1
import ProximityPrize.SubmissionBinaryLower.NativeCrossWide6412
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.CrossDirect6412
set_option autoImplicit false
set_option maxHeartbeats 1200000
theorem allPass1 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p4 : B6412DirectRaw.SecondPlaneUpper x) (_fail0 : B6412DirectRaw.PriceFailure x)
    (a100 : P100 x) (a702 : P702 x) : ¬P710 x ∧ ¬P711 x ∧ ¬P712 x ∧ ¬P713 x ∧ ¬P714 x :=
  ⟨close_0 x src p0 p1 p2 p3 p4 _fail0 a100 a702, close_1 x src p0 p1 p2 p3 p4 _fail0 a100 a702,
   close_2 x src p0 p1 p2 p3 p4 _fail0 a100 a702, close_3 x src p0 p1 p2 p3 p4 _fail0 a100 a702,
   close_4 x src p0 p1 p2 p3 p4 _fail0 a100 a702⟩
theorem allPass2 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p4 : B6412DirectRaw.SecondPlaneUpper x) (_fail0 : B6412DirectRaw.PriceFailure x)
    (a100 : P100 x) (a702 : P702 x) : ¬P710 x ∧ ¬P711 x ∧ ¬P715 x ∧ ¬P716 x ∧ ¬P717 x :=
  ⟨close_0 x src p0 p1 p2 p3 p4 _fail0 a100 a702, close_1 x src p0 p1 p2 p3 p4 _fail0 a100 a702,
   close_5 x src p0 p1 p2 p3 p4 _fail0 a100 a702, close_6 x src p0 p1 p2 p3 p4 _fail0 a100 a702,
   close_7 x src p0 p1 p2 p3 p4 _fail0 a100 a702⟩
theorem nativePass (q : ℕ) (hq : q=1 ∨ q=2) (x : ℕ→ℚ) (t n₀ n₁ n₃ e tau : ℤ)
    (e1 : x 1 = ((t : ℤ):ℚ)) (e2 : x 2 = (((t+5242874) : ℤ):ℚ))
    (e4 : x 4 = ((n₀ : ℤ):ℚ)) (e5 : x 5 = ((n₁ : ℤ):ℚ)) (e6 : x 6 = ((n₃ : ℤ):ℚ))
    (e7 : x 7 = ((e : ℤ):ℚ)) (e23 : x 23 = ((tau : ℤ):ℚ))
    (ok1 : q=1 → ¬P710 x ∧ ¬P711 x ∧ ¬P712 x ∧ ¬P713 x ∧ ¬P714 x)
    (ok2 : q=2 → ¬P710 x ∧ ¬P711 x ∧ ¬P715 x ∧ ¬P716 x ∧ ¬P717 x) :
    B6411BandCollarShear.AffinePass q t n₀ n₁ n₃ e 0 tau := by
  by_contra ff
  rw [B6411BandCollarShear.affine_failure q hq] at ff
  rcases hq with rfl|rfl
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok1 rfl
    rcases ff with f|f|f|f|f
    · apply z0
      unfold P710
      rw [e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 211162664-514*n₀-514*n₁-514*e-705*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 216405539-(t+5242874)-514*n₀-514*n₁-514*e-704*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P712
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -153585139805709457496+574590881669994*t+1510090579185690*n₀+754920344335074*n₁-674591260207756*n₃+16675320098*e-23507033507936*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P713
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -153552558138769442671+574590268175895*t+1510101947472384*n₀+754932518909010*n₁-674478570267574*n₃+29655896658*e-23512919390400*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P714
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -153570215004606610415+574584382293431*t+1510114848724352*n₀+754945420160978*n₁-674478570267574*n₃+42557148626*e-23501122525760*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases ff with f|f|f|f|f
    · apply z0
      unfold P710
      rw [e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 211162664-514*n₀-514*n₁-514*e-705*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 216405539-(t+5242874)-514*n₀-514*n₁-514*e-704*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P715
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -307170277988812735200+1149181757265789*t+3020181142408114*n₀+1509840680689924*n₁-1349182513284150*n₃+33350640196*e-47014066767360*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P716
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -307105114654932705550+1149180530277591*t+3020203878981502*n₀+1509865029837796*n₁-1348957133403786*n₃+59311793316*e-47025838532288*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P717
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -307140428386607041038+1149168758512663*t+3020229681485438*n₀+1509890832341732*n₁-1348957133403786*n₃+85114297252*e-47002244803008*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
