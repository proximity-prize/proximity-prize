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
      have hint : 227005553-606*n₀-606*n₁-606*e-847*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 232248428-(t+5242874)-606*n₀-606*n₁-606*e-846*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P712
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -235310623293328753471+880395159576331*t+2313847171366738*n₀+1156768598484860*n₁-1035365993508306*n₃+28601020622*e-35866666938013*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P713
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -235252757737113829710+880394270327184*t+2313866902081954*n₀+1156789497894508*n₁-1035173426807508*n₃+50668782716*e-35876877549880*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P714
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -235282414112421418872+880384059715317*t+2313888856980184*n₀+1156811452792738*n₁-1035173426807508*n₃+72623680946*e-35856420096941*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases ff with f|f|f|f|f
    · apply z0
      unfold P710
      rw [e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 227005553-606*n₀-606*n₁-606*e-847*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z1
      unfold P711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : 232248428-(t+5242874)-606*n₀-606*n₁-606*e-846*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z2
      unfold P715
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -470621244235055779861+1760790310348215*t+4627694319594398*n₀+2313537185401874*n₁-2070731976662334*n₃+57202041244*e-71733333517321*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z3
      unfold P716
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -470505513122625932339+1760788531849921*t+4627733781024830*n₀+2313578984221170*n₁-2070346843260738*n₃+101337565432*e-71753754741055*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
    · apply z4
      unfold P717
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      have hint : -470564825873241110663+1760768110626187*t+4627777690821290*n₀+2313622894017630*n₁-2070346843260738*n₃+145247361892*e-71712839835177*tau ≤ 0 := by omega
      have hQ := Int.cast_le (R:=ℚ).mpr hint
      push_cast at hQ ⊢
      exact hQ
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
