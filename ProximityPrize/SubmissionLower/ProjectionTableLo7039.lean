import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.ProjectionRows7039L1
import ProximityPrize.SubmissionLower.ProjectionRows7039L2
import ProximityPrize.SubmissionLower.ProjectionRows7039L3

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem proof2031_8_1 : rangeTest 2031 2600 8 1 80 54660000000000000 ⟨12397846082031252, 177033923835978717, 24007545898438⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hb'
  by_cases e9 : b ≤ 9
  · exact ⟨device31, 1, 9, by omega, by omega, checked31_2031, by decide +kernel⟩
  by_cases e13 : b ≤ 13
  · exact ⟨device33, 10, 13, by omega, by omega, checked33_2031, by decide +kernel⟩
  by_cases e22 : b ≤ 22
  · exact ⟨device34, 14, 22, by omega, by omega, checked34_2031, by decide +kernel⟩
  by_cases e45 : b ≤ 45
  · exact ⟨device35, 23, 45, by omega, by omega, checked35_2031, by decide +kernel⟩
  · exact ⟨device36, 46, 80, by omega, by omega, checked36_2031, by decide +kernel⟩

theorem proof2031_8_81 : rangeTest 2031 2600 8 81 398 54660000000000000 ⟨2179066291992188, 81638319929137566, 880760000000000⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hb'
  by_cases e9 : b ≤ 9
  · exact ⟨device32, 1, 9, by omega, by omega, checked32_2031, by decide +kernel⟩
  by_cases e13 : b ≤ 13
  · exact ⟨device33, 10, 13, by omega, by omega, checked33_2031, by decide +kernel⟩
  by_cases e22 : b ≤ 22
  · exact ⟨device34, 14, 22, by omega, by omega, checked34_2031, by decide +kernel⟩
  by_cases e40 : b ≤ 40
  · exact ⟨device35, 23, 40, by omega, by omega, checked35_2031, by decide +kernel⟩
  by_cases e137 : b ≤ 137
  · exact ⟨device37, 41, 137, by omega, by omega, checked37_2031, by decide +kernel⟩
  by_cases e320 : b ≤ 320
  · exact ⟨device38, 138, 320, by omega, by omega, checked38_2031, by decide +kernel⟩
  · exact ⟨device39, 321, 398, by omega, by omega, checked39_2031, by decide +kernel⟩

theorem projected2031_8 {u del} {M : P1.ModelAt 35115 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179050 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3322)
    (hl : 2031 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2600)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 54660000000000000 := by
  by_cases hb : a ≤ 80
  · exact range_count hlo hhi hl hh proof2031_8_1 hp ha hp0 hp0 hb hs hz
  · exact range_count hlo hhi hl hh proof2031_8_81 hp ha hp0 (by omega) ham hs hz

end Koala7039.Projection
