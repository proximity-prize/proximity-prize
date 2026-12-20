import ProximityPrize.SubmissionLower.EndProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.EndProjectionRule7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem endProjpencil1 : rangeTest 3201 3439 8 1 100 16240000000000000 ⟨2361884834605719,55786347634901350,153990322111066⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop13 : b ≤ 13
  · exact ⟨endProjdev001, 1, 13, by omega, by omega, endProjdev001_ok, by decide +kernel⟩
  by_cases stop26 : b ≤ 26
  · exact ⟨endProjdev002, 14, 26, by omega, by omega, endProjdev002_ok, by decide +kernel⟩
  by_cases stop55 : b ≤ 55
  · exact ⟨endProjdev003, 27, 55, by omega, by omega, endProjdev003_ok, by decide +kernel⟩
  by_cases stop75 : b ≤ 75
  · exact ⟨endProjdev004, 56, 75, by omega, by omega, endProjdev004_ok, by decide +kernel⟩
  exact ⟨endProjdev005, 76, 100, by omega, by omega, endProjdev005_ok, by decide +kernel⟩

private theorem endProjpencil101 : rangeTest 3201 3439 8 101 240 16240000000000000 ⟨3162007702109179,34864452038035380,188504084967861⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop7 : b ≤ 7
  · exact ⟨endProjdev001, 1, 7, by omega, by omega, endProjdev001_ok, by decide +kernel⟩
  by_cases stop17 : b ≤ 17
  · exact ⟨endProjdev006, 8, 17, by omega, by omega, endProjdev006_ok, by decide +kernel⟩
  by_cases stop51 : b ≤ 51
  · exact ⟨endProjdev007, 18, 51, by omega, by omega, endProjdev007_ok, by decide +kernel⟩
  by_cases stop132 : b ≤ 132
  · exact ⟨endProjdev008, 52, 132, by omega, by omega, endProjdev008_ok, by decide +kernel⟩
  exact ⟨endProjdev009, 133, 240, by omega, by omega, endProjdev009_ok, by decide +kernel⟩

private theorem endProjpencil241 : rangeTest 3201 3439 8 241 490 16240000000000000 ⟨733315410218212,27984725197300536,194756772351267⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop5 : b ≤ 5
  · exact ⟨endProjdev010, 1, 5, by omega, by omega, endProjdev010_ok, by decide +kernel⟩
  by_cases stop14 : b ≤ 14
  · exact ⟨endProjdev011, 6, 14, by omega, by omega, endProjdev011_ok, by decide +kernel⟩
  by_cases stop53 : b ≤ 53
  · exact ⟨endProjdev012, 15, 53, by omega, by omega, endProjdev012_ok, by decide +kernel⟩
  by_cases stop170 : b ≤ 170
  · exact ⟨endProjdev013, 54, 170, by omega, by omega, endProjdev013_ok, by decide +kernel⟩
  by_cases stop252 : b ≤ 252
  · exact ⟨endProjdev014, 171, 252, by omega, by omega, endProjdev014_ok, by decide +kernel⟩
  by_cases stop325 : b ≤ 325
  · exact ⟨endProjdev015, 253, 325, by omega, by omega, endProjdev015_ok, by decide +kernel⟩
  exact ⟨endProjdev016, 326, 490, by omega, by omega, endProjdev016_ok, by decide +kernel⟩

theorem projected3201_pair8_3439_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3201 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3439)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 16240000000000000 := by
  by_cases hlast100 : a ≤ 100
  · exact range_count_end7045 hlo hhi hl hh endProjpencil1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast240 : a ≤ 240
  · exact range_count_end7045 hlo hhi hl hh endProjpencil101 hp ha hpos (by omega) (by omega) hs hz
  exact range_count_end7045 hlo hhi hl hh endProjpencil241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3201_pair8_3439_7045

end Koala7039.Projection
