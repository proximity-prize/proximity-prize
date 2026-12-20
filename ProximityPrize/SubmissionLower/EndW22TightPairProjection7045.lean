import ProximityPrize.SubmissionLower.W22TightPairProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndProjectionRule7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w22TightPairpencil1 : rangeTest 3281 3349 8 1 100 14225000000000000 ⟨1602787670068109,51212881136753008,153609730593102⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop9 : b ≤ 9
  · exact ⟨w22TightPairdev001, 1, 9, by omega, by omega, w22TightPairdev001_ok, by decide +kernel⟩
  by_cases stop14 : b ≤ 14
  · exact ⟨w22TightPairdev002, 10, 14, by omega, by omega, w22TightPairdev002_ok, by decide +kernel⟩
  by_cases stop28 : b ≤ 28
  · exact ⟨w22TightPairdev003, 15, 28, by omega, by omega, w22TightPairdev003_ok, by decide +kernel⟩
  by_cases stop57 : b ≤ 57
  · exact ⟨w22TightPairdev004, 29, 57, by omega, by omega, w22TightPairdev004_ok, by decide +kernel⟩
  exact ⟨w22TightPairdev005, 58, 100, by omega, by omega, w22TightPairdev005_ok, by decide +kernel⟩

private theorem w22TightPairpencil101 : rangeTest 3281 3349 8 101 240 14225000000000000 ⟨2279537349452940,32173862774253150,182121725873727⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop6 : b ≤ 6
  · exact ⟨w22TightPairdev001, 1, 6, by omega, by omega, w22TightPairdev001_ok, by decide +kernel⟩
  by_cases stop15 : b ≤ 15
  · exact ⟨w22TightPairdev006, 7, 15, by omega, by omega, w22TightPairdev006_ok, by decide +kernel⟩
  by_cases stop49 : b ≤ 49
  · exact ⟨w22TightPairdev007, 16, 49, by omega, by omega, w22TightPairdev007_ok, by decide +kernel⟩
  by_cases stop136 : b ≤ 136
  · exact ⟨w22TightPairdev008, 50, 136, by omega, by omega, w22TightPairdev008_ok, by decide +kernel⟩
  exact ⟨w22TightPairdev009, 137, 240, by omega, by omega, w22TightPairdev009_ok, by decide +kernel⟩

private theorem w22TightPairpencil241 : rangeTest 3281 3349 8 241 490 14225000000000000 ⟨904518694373526,18603036235312211,186686014517893⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop3 : b ≤ 3
  · exact ⟨w22TightPairdev010, 1, 3, by omega, by omega, w22TightPairdev010_ok, by decide +kernel⟩
  by_cases stop4 : b ≤ 4
  · exact ⟨w22TightPairdev011, 4, 4, by omega, by omega, w22TightPairdev011_ok, by decide +kernel⟩
  by_cases stop9 : b ≤ 9
  · exact ⟨w22TightPairdev012, 5, 9, by omega, by omega, w22TightPairdev012_ok, by decide +kernel⟩
  by_cases stop24 : b ≤ 24
  · exact ⟨w22TightPairdev013, 10, 24, by omega, by omega, w22TightPairdev013_ok, by decide +kernel⟩
  by_cases stop70 : b ≤ 70
  · exact ⟨w22TightPairdev014, 25, 70, by omega, by omega, w22TightPairdev014_ok, by decide +kernel⟩
  by_cases stop163 : b ≤ 163
  · exact ⟨w22TightPairdev015, 71, 163, by omega, by omega, w22TightPairdev015_ok, by decide +kernel⟩
  by_cases stop294 : b ≤ 294
  · exact ⟨w22TightPairdev016, 164, 294, by omega, by omega, w22TightPairdev016_ok, by decide +kernel⟩
  by_cases stop465 : b ≤ 465
  · exact ⟨w22TightPairdev017, 295, 465, by omega, by omega, w22TightPairdev017_ok, by decide +kernel⟩
  exact ⟨w22TightPairdev018, 466, 490, by omega, by omega, w22TightPairdev018_ok, by decide +kernel⟩

theorem projected3281_pair8_3349_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3281 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3349)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 14225000000000000 := by
  by_cases hlast100 : a ≤ 100
  · exact range_count_end7045 hlo hhi hl hh w22TightPairpencil1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast240 : a ≤ 240
  · exact range_count_end7045 hlo hhi hl hh w22TightPairpencil101 hp ha hpos (by omega) (by omega) hs hz
  exact range_count_end7045 hlo hhi hl hh w22TightPairpencil241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3281_pair8_3349_7045

end Koala7039.Projection
