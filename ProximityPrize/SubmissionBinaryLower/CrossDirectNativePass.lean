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
  ⟨close_0 x src p0 p1 p2 p3 p4 a100 a702, close_1 x src p0 p1 p2 p3 p4 a100 a702,
   close_2 x src p0 p1 p2 p3 p4 a100 a702, close_3 x src p0 p1 p2 p3 p4 a100 a702,
   close_4 x src p0 p1 p2 p3 p4 a100 a702⟩
theorem allPass2 (x : ℕ→ℚ) (src : B6412DirectRaw.NativeRows x)
    (p1 : B6412DirectRaw.CompanionUpper x) (p2 : B6412DirectRaw.FourthUpper x)
    (p3 : B6412DirectRaw.PolarUpper x) (p0 : BetaKernel.Table.alphaNonzeroCross6412.PriceFailure x)
    (p4 : B6412DirectRaw.SecondPlaneUpper x) (_fail0 : B6412DirectRaw.PriceFailure x)
    (a100 : P100 x) (a702 : P702 x) : ¬P710 x ∧ ¬P711 x ∧ ¬P715 x ∧ ¬P716 x ∧ ¬P717 x :=
  ⟨close_0 x src p0 p1 p2 p3 p4 a100 a702, close_1 x src p0 p1 p2 p3 p4 a100 a702,
   close_5 x src p0 p1 p2 p3 p4 a100 a702, close_6 x src p0 p1 p2 p3 p4 a100 a702,
   close_7 x src p0 p1 p2 p3 p4 a100 a702⟩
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
      have hint : 178593525-600*n₀-600*n₁-600*e-847*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 183836400-(t+5242874)-600*n₀-600*n₁-600*e-846*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P712
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -192219906394737430379+732949541093103*t+1887909750216444*n₀+943796452540758*n₁-852461583795858*n₃+21734542300*e-35867291802123*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P713
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -192187841628881162601+732948800778859*t+1887929678083054*n₀+943817333992606*n₁-852295816104992*n₃+43569237400*e-35877502413990*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P714
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -192215744074901874023+732938590166992*t+1887951415606054*n₀+943839071515606*n₁-852295816104992*n₃+65306760400*e-35857044961051*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases ff with f|f|f|f|f
    · apply z0
      unfold P710
      rw [e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 178593525-600*n₀-600*n₁-600*e-847*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 183836400-(t+5242874)-600*n₀-600*n₁-600*e-846*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P715
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -384439810868270394153+1465899074856362*t+3775819481553398*n₀+1887592895643464*n₁-1704923159066650*n₃+43469084600*e-71734583245541*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P716
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -384375681336557858597+1465897594227874*t+3775859337286618*n₀+1887634658547160*n₁-1704591623684918*n₃+87138474800*e-71755004469275*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P717
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -384431486228599281441+1465877173004140*t+3775902812332618*n₀+1887678133593160*n₁-1704591623684918*n₃+130613520800*e-71714089563397*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
