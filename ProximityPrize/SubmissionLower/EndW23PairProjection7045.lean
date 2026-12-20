import ProximityPrize.SubmissionLower.W23PairProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndProjectionRule7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w23Pairpencil1 : rangeTest 3350 3439 8 1 100 13880000000000000 ⟨1989326885166222,42885816728456139,231269507815176⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop9 : b ≤ 9
  · exact ⟨w23Pairdev001, 1, 9, by omega, by omega, w23Pairdev001_ok, by decide +kernel⟩
  by_cases stop12 : b ≤ 12
  · exact ⟨w23Pairdev002, 10, 12, by omega, by omega, w23Pairdev002_ok, by decide +kernel⟩
  by_cases stop20 : b ≤ 20
  · exact ⟨w23Pairdev003, 13, 20, by omega, by omega, w23Pairdev003_ok, by decide +kernel⟩
  by_cases stop38 : b ≤ 38
  · exact ⟨w23Pairdev004, 21, 38, by omega, by omega, w23Pairdev004_ok, by decide +kernel⟩
  by_cases stop77 : b ≤ 77
  · exact ⟨w23Pairdev005, 39, 77, by omega, by omega, w23Pairdev005_ok, by decide +kernel⟩
  exact ⟨w23Pairdev006, 78, 100, by omega, by omega, w23Pairdev006_ok, by decide +kernel⟩

private theorem w23Pairpencil101 : rangeTest 3350 3439 8 101 240 13880000000000000 ⟨2624417492763429,31373064383151300,152865036842671⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop6 : b ≤ 6
  · exact ⟨w23Pairdev001, 1, 6, by omega, by omega, w23Pairdev001_ok, by decide +kernel⟩
  by_cases stop14 : b ≤ 14
  · exact ⟨w23Pairdev007, 7, 14, by omega, by omega, w23Pairdev007_ok, by decide +kernel⟩
  by_cases stop46 : b ≤ 46
  · exact ⟨w23Pairdev008, 15, 46, by omega, by omega, w23Pairdev008_ok, by decide +kernel⟩
  by_cases stop120 : b ≤ 120
  · exact ⟨w23Pairdev009, 47, 120, by omega, by omega, w23Pairdev009_ok, by decide +kernel⟩
  exact ⟨w23Pairdev010, 121, 240, by omega, by omega, w23Pairdev010_ok, by decide +kernel⟩

private theorem w23Pairpencil241 : rangeTest 3350 3439 8 241 490 13880000000000000 ⟨898841103325731,18257078566621571,181231074116053⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop3 : b ≤ 3
  · exact ⟨w23Pairdev011, 1, 3, by omega, by omega, w23Pairdev011_ok, by decide +kernel⟩
  by_cases stop4 : b ≤ 4
  · exact ⟨w23Pairdev012, 4, 4, by omega, by omega, w23Pairdev012_ok, by decide +kernel⟩
  by_cases stop9 : b ≤ 9
  · exact ⟨w23Pairdev013, 5, 9, by omega, by omega, w23Pairdev013_ok, by decide +kernel⟩
  by_cases stop28 : b ≤ 28
  · exact ⟨w23Pairdev014, 10, 28, by omega, by omega, w23Pairdev014_ok, by decide +kernel⟩
  by_cases stop85 : b ≤ 85
  · exact ⟨w23Pairdev015, 29, 85, by omega, by omega, w23Pairdev015_ok, by decide +kernel⟩
  by_cases stop208 : b ≤ 208
  · exact ⟨w23Pairdev016, 86, 208, by omega, by omega, w23Pairdev016_ok, by decide +kernel⟩
  by_cases stop422 : b ≤ 422
  · exact ⟨w23Pairdev017, 209, 422, by omega, by omega, w23Pairdev017_ok, by decide +kernel⟩
  exact ⟨w23Pairdev018, 423, 490, by omega, by omega, w23Pairdev018_ok, by decide +kernel⟩

theorem projected3350_pair8_3439_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3350 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3439)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 13880000000000000 := by
  by_cases hlast100 : a ≤ 100
  · exact range_count_end7045 hlo hhi hl hh w23Pairpencil1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast240 : a ≤ 240
  · exact range_count_end7045 hlo hhi hl hh w23Pairpencil101 hp ha hpos (by omega) (by omega) hs hz
  exact range_count_end7045 hlo hhi hl hh w23Pairpencil241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3350_pair8_3439_7045

end Koala7039.Projection
