import ProximityPrize.SubmissionBinaryLower.StrongFourthGatesEndpoints6430

/-!
# 64.39 quartic gate 2 (`Gates6439`) surplus lemma
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Gates6439

open B6401Params (wY)
open B6401ContactKerD B6402PrimarySystem B6402SeedCoordinates B6402LocalMoments B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

attribute [local irreducible] rankKerD localMoment

theorem gate2_surplus_pure {q W WF H c0 c1 c3 regCard exc2Card : ℕ}
    (hq : q = 1 ∨ q = 2)
    {I R : Type*} [Fintype I] [Fintype R] (depth k : I → ℕ) (rval : R → I)
    (hRcard : Fintype.card R = regCard)
    (hRdepth : ∀ r : R, depth (rval r) = 4074)
    (hd : ∀ i, depth i ≤ 5280)
    (hloc_grp : (∑ i : I, gate2LocalCost q (750000000 * q) H (depth i) (k i)) =
      gate2GroupedCost q (750000000 * q) H c0 c1 c3 regCard exc2Card)
    (wfLo : 5242874 ≤ WF) (wfHi : WF ≤ 5600000) (height : H ≤ 41 * q)
    (pCap : c0 + c1 ≤ 230000) (evCap : exc2Card + 3 * c3 ≤ 146933)
    (hpart : c0 + c1 + c3 + regCard + exc2Card = 2097152)
    (hWint : (W : ℤ) =
      8000 * 1479782 - 1 + 148 * (regCard : ℤ) +
      640 * (245046 - ((WF - 5242874 : ℕ) : ℤ)) + 2608 * (c3 : ℤ))
    (hpass : Gate2Pass q (WF - 5242874 : ℕ) c0 c1 c3 exc2Card) :
    (∑ i : I, Fintype.card (Seeds (depth i) 1892 q (750000000 * q))) +
      (∑ r : R, Fintype.card (B6402RegularSystem.Tests (depth (rval r)) 1892 74 11463 (750000000 * q + 1892 * H))) +
      Fintype.card (TotalSlots wY (W - WF) 1891 q (750000000 * q - H) 11458) <
    Fintype.card (TotalSlots wY W 1892 q (750000000 * q) 11463) +
      ∑ i : I, Fintype.card (Seeds (depth i - k i) 1891 q (750000000 * q - H)) := by
  let T := 750000000 * q
  have hWFint : ((WF - 5242874 : ℕ) : ℤ) + 5242874 = (WF : ℤ) := by omega
  have hp0 : 0 < gate2ExactMargin q W WF 0 c0 c1 c3 regCard exc2Card := by
    have he := gate2_exact_endpoint q hq false (WF - 5242874 : ℕ) c0 c1 c3 regCard exc2Card hpart
    rw [ite_eq_right Bool.false_ne_true, zero_mul, ← hWint, hWFint] at he
    exact he.symm ▸ hpass.1
  have hp1 : 0 < gate2ExactMargin q W WF (41 * q) c0 c1 c3 regCard exc2Card := by
    have he := gate2_exact_endpoint q hq true (WF - 5242874 : ℕ) c0 c1 c3 regCard exc2Card hpart
    rw [ite_eq_left rfl, ← hWint, hWFint] at he
    exact he.symm ▸ hpass.2
  have hpos : 0 < gate2ExactMargin q W WF H c0 c1 c3 regCard exc2Card :=
    gate2_endpoint_positive q W WF H c0 c1 c3 regCard exc2Card
      (by rcases hq with rfl | rfl <;> decide) height hp0 hp1
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have hRegLo : 2097152 - 230000 - 146933 ≤ regCard := by omega
  have hW_eq : W = 8000 * 1479782 + 148 * regCard + 640 * 245046 + 2608 * c3 - 640 * (WF - 5242874) - 1 := by omega
  obtain ⟨hsr, hcr, hWle⟩ := gate2_rooms_aux WF regCard c3 wfLo wfHi hRegLo
  rw [← hW_eq] at hsr hcr hWle
  have hrt : q * 11463 ≤ T + 1 := by rcases hq with rfl | rfl <;> decide
  have hrc : q * 11458 ≤ T - H + 1 := by rcases hq with rfl | rfl <;> omega
  have hloc (i : I) :
      gate2LocalCost q T H (depth i) (k i) =
        (Fintype.card (Seeds (depth i) 1892 q T) : ℤ) -
          Fintype.card (Seeds (depth i - k i) 1891 q (T - H)) := by
    have hdi : depth i ≤ 5280 := hd i
    have hr1 : q * (1892 + 2 * depth i) ≤ T + 1 := by rcases hq with rfl | rfl <;> omega
    have hr2 : q * (1891 + 2 * (depth i - k i)) ≤ T - H + 1 := by
      have := Nat.sub_le (depth i) (k i)
      rcases hq with rfl | rfl <;> omega
    have a := seeds_exact (depth i) 1892 q T hr1
    have b := seeds_exact (depth i - k i) 1891 q (T - H) hr2
    unfold gate2LocalCost
    zify [hT] at a b
    linarith only [a, b]
  have hwY : wY = 1048575 := by decide
  have hlow := (linearDimension_bounds 1048575 W 1892 q T 11463 (by decide) hsr).1
  have hhigh := (linearDimension_bounds 1048575 (W - WF) 1891 q (T - H) 11458 (by decide) hcr).2
  rw [← hwY] at hlow hhigh
  have hse := gate2_src_linear_eq W q T hsr hrt
  have hce := gate2_cof_linear_eq W WF q T H hWle hT hcr hrc
  have hTestsSum :
      (∑ r : R, Fintype.card (B6402RegularSystem.Tests (depth (rval r)) 1892 74 11463 (T + 1892 * H))) =
        regCard * (feeRows 4074 1892 74 11463 * (T + 1892 * H + 1)) := by
    have heq (r : R) :
        Fintype.card (B6402RegularSystem.Tests (depth (rval r)) 1892 74 11463 (T + 1892 * H)) =
          feeRows 4074 1892 74 11463 * (T + 1892 * H + 1) := by
      rw [hRdepth r, B6402RegularSystem.card_tests 4074 1892 74 11463 _ (by decide) (by decide)]
      rfl
    simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hRcard]
  rw [hTestsSum]
  have hlin : (linearDimension wY (W - WF) 1891 q (T - H) 11458 2 : ℤ) +
      2 * ((∑ i, gate2LocalCost q T H (depth i) (k i)) +
        (regCard : ℤ) * (feeRows 4074 1892 74 11463 : ℤ) * ((T : ℤ) + 1892 * H + 1)) <
      (linearDimension wY W 1892 q T 11463 1 : ℤ) := by
    rw [hloc_grp]
    change (linearDimension 1048575 (W - WF) 1891 q (T - H) 11458 2 : ℤ) + _ <
      (linearDimension 1048575 W 1892 q T 11463 1 : ℤ)
    rw [hse, hce]
    unfold gate2ExactMargin at hpos
    dsimp only [T] at hpos ⊢
    linarith only [hpos]
  simp only [hloc, Finset.sum_sub_distrib, ← Nat.cast_sum] at hlin
  have hcast : ((regCard : ℤ) * (feeRows 4074 1892 74 11463 : ℤ) * ((T : ℤ) + 1892 * H + 1)) =
      ((regCard * (feeRows 4074 1892 74 11463 * (T + 1892 * H + 1)) : ℕ) : ℤ) := by
    push_cast; ring
  have hlowZ : (linearDimension wY W 1892 q T 11463 1 : ℤ) ≤
      2 * (Fintype.card (TotalSlots wY W 1892 q T 11463) : ℤ) := by exact_mod_cast hlow
  have hhighZ : 2 * (Fintype.card (TotalSlots wY (W - WF) 1891 q (T - H) 11458) : ℤ) ≤
      (linearDimension wY (W - WF) 1891 q (T - H) 11458 2 : ℤ) := by exact_mod_cast hhigh
  rw [hcast] at hlin
  apply Int.ofNat_lt.mp
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add]
  linarith only [hlin, hlowZ, hhighZ]

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Gates6439
