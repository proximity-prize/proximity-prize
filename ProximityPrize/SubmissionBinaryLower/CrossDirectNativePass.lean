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
      have hint : 242645175-600*n₀-600*n₁-600*e-847*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 247888050-(t+5242874)-600*n₀-600*n₁-600*e-846*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P712
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -192380344612817368655+727701716287329*t+1887909271582644*n₀+943795973906958*n₁-856181741375058*n₃+21255908500*e-35867314041833*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P713
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -192345780341229730864+727700981273868*t+1887929197570654*n₀+943816853480206*n₁-856019156032592*n₃+43088725000*e-35877524653700*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P714
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -192376003327608880536+727690770662001*t+1887950935093654*n₀+943838591003206*n₁-856019156032592*n₃+64826248000*e-35857067200761*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases ff with f|f|f|f|f
    · apply z0
      unfold P710
      rw [e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 242645175-600*n₀-600*n₁-600*e-847*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 247888050-(t+5242874)-600*n₀-600*n₁-600*e-846*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P715
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -384760687302816336163+1455403425297297*t+3775818524285798*n₀+1887591938375864*n₁-1712363474187850*n₃+42511817000*e-71734627724961*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P716
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -384691558759641060581+1455401955270375*t+3775858376261818*n₀+1887633697522360*n₁-1712038303502918*n₃+86177450000*e-71755048948695*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P717
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -384752004732399359925+1455381534046641*t+3775901851307818*n₀+1887677172568360*n₁-1712038303502918*n₃+129652496000*e-71714134042817*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
