import ProximityPrize.SubmissionBinaryLower.CrossDirectBridge
import ProximityPrize.SubmissionBinaryLower.NativeCrossWide6412
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.CrossDirect6412
set_option autoImplicit false
set_option maxHeartbeats 1200000
theorem nativePass (q : ℕ) (hq : q=1 ∨ q=2) (x : ℕ→ℚ) (t n₀ n₁ n₃ e tau : ℤ) (e1 : x 1 = ((t : ℤ):ℚ)) (e2 : x 2 = (((t+5242874) : ℤ):ℚ)) (e4 : x 4 = ((n₀ : ℤ):ℚ)) (e5 : x 5 = ((n₁ : ℤ):ℚ)) (e6 : x 6 = ((n₃ : ℤ):ℚ)) (e7 : x 7 = ((e : ℤ):ℚ)) (e23 : x 23 = ((tau : ℤ):ℚ)) (ok1 : q=1 → ¬P710 x ∧ ¬P711 x ∧ ¬P712 x ∧ ¬P713 x ∧ ¬P714 x) (ok2 : q=2 → ¬P710 x ∧ ¬P711 x ∧ ¬P715 x ∧ ¬P716 x ∧ ¬P717 x) : B6411BandCollarShear.AffinePass q t n₀ n₁ n₃ e 0 tau := by
  by_contra ff
  rw [B6411BandCollarShear.affine_failure q hq] at ff
  rcases hq with rfl|rfl
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok1 rfl
    rcases ff with f|f|f|f|f
    · apply z0
      unfold P710 form710
      rw [e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      exact_mod_cast (by omega : 157059450-600*n₀-600*n₁-600*e-847*tau≤0)
    · apply z1
      unfold P711 form711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      have fint : 162302325-(t+5242874)-600*n₀-600*n₁-600*e-846*tau≤0 := by omega
      have fq := Int.cast_le (R:=ℚ).mpr fint
      push_cast at fq ⊢
      linarith only [fq]
    · apply z2
      unfold P712 form712
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      exact_mod_cast (by omega : -192060116133302160186+734726979407260*t+1887909912857244*n₀+943796615181558*n₁-851201530422258*n₃+21897183100*e-35867184278424*tau≤0)
    · apply z3
      unfold P713 form713
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      exact_mod_cast (by omega : -192028854444289164186+734726237297640*t+1887929841390454*n₀+943817497300006*n₁-851034684839192*n₃+43732544800*e-35877394847568*tau≤0)
    · apply z4
      unfold P714 form714
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      exact_mod_cast (by omega : -192055976667230898234+734716026728496*t+1887951578852854*n₀+943839234762406*n₁-851034684839192*n₃+65470007200*e-35856937480176*tau≤0)
  · obtain ⟨z0,z1,z2,z3,z4⟩ := ok2 rfl
    rcases ff with f|f|f|f|f
    · apply z0
      unfold P710 form710
      rw [e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      exact_mod_cast (by omega : 157059450-600*n₀-600*n₁-600*e-847*tau≤0)
    · apply z1
      unfold P711 form711
      rw [e2, e4, e5, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      have fint : 162302325-(t+5242874)-600*n₀-600*n₁-600*e-846*tau≤0 := by omega
      have fq := Int.cast_le (R:=ℚ).mpr fint
      push_cast at fq ⊢
      linarith only [fq]
    · apply z2
      unfold P715 form715
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      exact_mod_cast (by omega : -384120230347000987516+1469453951466900*t+3775819806834998*n₀+1887593220925064*n₁-1702403052332050*n₃+43794366200*e-71734368198144*tau≤0)
    · apply z3
      unfold P716 form716
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      exact_mod_cast (by omega : -384057706968974995516+1469452467247660*t+3775859663901418*n₀+1887634985161960*n₁-1702069361165918*n₃+87465089600*e-71754789336432*tau≤0)
    · apply z4
      unfold P717 form717
      rw [e1, e4, e5, e6, e7, e23]
      norm_num [B6411BandCollarShear.affineWeight,B6411BandCollarShear.encodedCorner] at f
      push_cast
      exact_mod_cast (by omega : -384111951414858463612+1469432046109372*t+3775903138826218*n₀+1887678460086760*n₁-1702069361165918*n₃+130940014400*e-71713874601648*tau≤0)
end ProximityPrize.SubmissionBinaryLower.CrossDirect6412
