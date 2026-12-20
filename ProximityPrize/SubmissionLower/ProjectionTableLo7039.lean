import ProximityPrize.SubmissionLower.ProjectionRefit7040LoRowsBundle000
import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem proof2031_8_1 : rangeTest 2031 2600 8 1 80 52500000000000000 ⟨12397585487064274,127180265401164643,10000000000000⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hb'
  by_cases e5 : b ≤ 5
  · exact ⟨refitLo_17, 1, 5, by omega, by omega, refitLo_17_checked2031_2600, by decide +kernel⟩
  by_cases e9 : b ≤ 9
  · exact ⟨refitLo_18, 6, 9, by omega, by omega, refitLo_18_checked2031_2600, by decide +kernel⟩
  by_cases e26 : b ≤ 26
  · exact ⟨refitLo_13, 10, 26, by omega, by omega, refitLo_13_checked2031_2600, by decide +kernel⟩
  by_cases e59 : b ≤ 59
  · exact ⟨refitLo_8, 27, 59, by omega, by omega, refitLo_8_checked2031_2600, by decide +kernel⟩
  exact ⟨refitLo_6, 60, 80, by omega, by omega, refitLo_6_checked2031_2600, by decide +kernel⟩

theorem proof2031_8_81 : rangeTest 2031 2600 8 81 398 52500000000000000 ⟨1455205052308818,59705488563540053,619627469396613⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hb'
  by_cases e3 : b ≤ 3
  · exact ⟨refitLo_15, 1, 3, by omega, by omega, refitLo_15_checked2031_2600, by decide +kernel⟩
  by_cases e4 : b ≤ 4
  · exact ⟨refitLo_16, 4, 4, by omega, by omega, refitLo_16_checked2031_2600, by decide +kernel⟩
  by_cases e6 : b ≤ 6
  · exact ⟨refitLo_14, 5, 6, by omega, by omega, refitLo_14_checked2031_2600, by decide +kernel⟩
  by_cases e10 : b ≤ 10
  · exact ⟨refitLo_11, 7, 10, by omega, by omega, refitLo_11_checked2031_2600, by decide +kernel⟩
  by_cases e13 : b ≤ 13
  · exact ⟨refitLo_12, 11, 13, by omega, by omega, refitLo_12_checked2031_2600, by decide +kernel⟩
  by_cases e18 : b ≤ 18
  · exact ⟨refitLo_10, 14, 18, by omega, by omega, refitLo_10_checked2031_2600, by decide +kernel⟩
  by_cases e25 : b ≤ 25
  · exact ⟨refitLo_9, 19, 25, by omega, by omega, refitLo_9_checked2031_2600, by decide +kernel⟩
  by_cases e33 : b ≤ 33
  · exact ⟨refitLo_8, 26, 33, by omega, by omega, refitLo_8_checked2031_2600, by decide +kernel⟩
  by_cases e44 : b ≤ 44
  · exact ⟨refitLo_7, 34, 44, by omega, by omega, refitLo_7_checked2031_2600, by decide +kernel⟩
  by_cases e85 : b ≤ 85
  · exact ⟨refitLo_5, 45, 85, by omega, by omega, refitLo_5_checked2031_2600, by decide +kernel⟩
  by_cases e102 : b ≤ 102
  · exact ⟨refitLo_4, 86, 102, by omega, by omega, refitLo_4_checked2031_2600, by decide +kernel⟩
  by_cases e171 : b ≤ 171
  · exact ⟨refitLo_3, 103, 171, by omega, by omega, refitLo_3_checked2031_2600, by decide +kernel⟩
  by_cases e178 : b ≤ 178
  · exact ⟨refitLo_2, 172, 178, by omega, by omega, refitLo_2_checked2031_2600, by decide +kernel⟩
  exact ⟨refitLo_1, 179, 398, by omega, by omega, refitLo_1_checked2031_2600, by decide +kernel⟩

theorem projected2031_8 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2031 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2600)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 52500000000000000 := by
  by_cases hb : a ≤ 80
  · exact range_count hlo hhi hl hh proof2031_8_1 hp ha hp0 hp0 hb hs hz
  · exact range_count hlo hhi hl hh proof2031_8_81 hp ha hp0 (by omega) ham hs hz

end Koala7039.Projection
