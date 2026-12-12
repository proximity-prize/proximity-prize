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
      have hint : 207267665-600*n₀-600*n₁-600*e-847*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 212510540-(t+5242874)-600*n₀-600*n₁-600*e-846*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P712
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -193531987845585723739+732949541093103*t+1894681226701804*n₀+947182132626298*n₁-857047410847118*n₃+21618160300*e-35867291802123*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P713
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -193498717168351151081+732948800778859*t+1894701147122694*n₀+947203010052286*n₁-856882666300392*n₃+43452249400*e-35877502413990*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P714
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -193527658455668121203+732938590166992*t+1894722884645694*n₀+947224747575286*n₁-856882666300392*n₃+65189772400*e-35857044961051*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases ff with f|f|f|f|f
    · apply z0
      unfold P710
      rw [e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 207267665-600*n₀-600*n₁-600*e-847*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 212510540-(t+5242874)-600*n₀-600*n₁-600*e-846*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P715
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -387063973756848701733+1465899074856362*t+3789362434456398*n₀+1894364255780684*n₁-1714094813123310*n₃+43236320600*e-71734583245541*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P716
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -386997432402379556417+1465897594227874*t+3789402275298178*n₀+1894406010632660*n₁-1713765324029858*n₃+86904498800*e-71755004469275*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P717
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -387055314977013496661+1465877173004140*t+3789445750344178*n₀+1894449485678660*n₁-1713765324029858*n₃+130379544800*e-71714089563397*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
