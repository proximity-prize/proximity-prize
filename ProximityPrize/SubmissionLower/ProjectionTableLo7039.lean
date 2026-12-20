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

theorem proof2031_8_1 : rangeTest 2031 2600 8 1 80 52500000000000000 ⟨11132600000000000, 177404299999997010, 40030000000000⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hb'
  by_cases e9 : b ≤ 9
  · exact ⟨device31, 1, 9, by omega, by omega, checked31_2031, by decide +kernel⟩
  by_cases e34 : b ≤ 34
  · exact ⟨device33, 10, 34, by omega, by omega, checked33_2031, by decide +kernel⟩
  by_cases e79 : b ≤ 79
  · exact ⟨device35, 35, 79, by omega, by omega, checked35_2031, by decide +kernel⟩
  · exact ⟨device36, 80, 80, by omega, by omega, checked36_2031, by decide +kernel⟩

theorem proof2031_8_81 : rangeTest 2031 2600 8 81 398 52500000000000000 ⟨2717530000000000, 66847284999997010, 880760000000000⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hb'
  by_cases e8 : b ≤ 8
  · exact ⟨device32, 1, 8, by omega, by omega, checked32_2031, by decide +kernel⟩
  by_cases e13 : b ≤ 13
  · exact ⟨device33, 9, 13, by omega, by omega, checked33_2031, by decide +kernel⟩
  by_cases e23 : b ≤ 23
  · exact ⟨device34, 14, 23, by omega, by omega, checked34_2031, by decide +kernel⟩
  by_cases e43 : b ≤ 43
  · exact ⟨device35, 24, 43, by omega, by omega, checked35_2031, by decide +kernel⟩
  by_cases e158 : b ≤ 158
  · exact ⟨device37, 44, 158, by omega, by omega, checked37_2031, by decide +kernel⟩
  by_cases e263 : b ≤ 263
  · exact ⟨device38, 159, 263, by omega, by omega, checked38_2031, by decide +kernel⟩
  · exact ⟨device39, 264, 398, by omega, by omega, checked39_2031, by decide +kernel⟩

theorem projected2031_8 {u del} {M : P1.ModelAt 35095 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179060 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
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
