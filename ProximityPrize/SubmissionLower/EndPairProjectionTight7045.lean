import ProximityPrize.SubmissionLower.EndProjectionDevices7045PartBundle000
import ProximityPrize.SubmissionLower.TightEndProjectionDevices7045Part00
import ProximityPrize.SubmissionLower.EndProjectionRule7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem tightEndpencil1 : rangeTest 3201 3439 8 1 100 15780000000000000 ⟨2208551501272385,54636347634901350,153990322111066⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop12 : b ≤ 12
  · exact ⟨endProjdev001, 1, 12, by omega, by omega, endProjdev001_ok, by decide +kernel⟩
  by_cases stop20 : b ≤ 20
  · exact ⟨tightEnddev002, 13, 20, by omega, by omega, tightEnddev002_ok, by decide +kernel⟩
  by_cases stop40 : b ≤ 40
  · exact ⟨tightEnddev003, 21, 40, by omega, by omega, tightEnddev003_ok, by decide +kernel⟩
  by_cases stop72 : b ≤ 72
  · exact ⟨tightEnddev004, 41, 72, by omega, by omega, tightEnddev004_ok, by decide +kernel⟩
  exact ⟨endProjdev005, 73, 100, by omega, by omega, endProjdev005_ok, by decide +kernel⟩

private theorem tightEndpencil101 : rangeTest 3201 3439 8 101 240 15780000000000000 ⟨2397186435857468,36007531786479297,207613082871560⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop7 : b ≤ 7
  · exact ⟨endProjdev001, 1, 7, by omega, by omega, endProjdev001_ok, by decide +kernel⟩
  by_cases stop17 : b ≤ 17
  · exact ⟨endProjdev006, 8, 17, by omega, by omega, endProjdev006_ok, by decide +kernel⟩
  by_cases stop53 : b ≤ 53
  · exact ⟨endProjdev007, 18, 53, by omega, by omega, endProjdev007_ok, by decide +kernel⟩
  by_cases stop143 : b ≤ 143
  · exact ⟨endProjdev008, 54, 143, by omega, by omega, endProjdev008_ok, by decide +kernel⟩
  exact ⟨endProjdev009, 144, 240, by omega, by omega, endProjdev009_ok, by decide +kernel⟩

private theorem tightEndpencil241 : rangeTest 3201 3439 8 241 490 15780000000000000 ⟨576151649862493,26805996994632644,194756772351267⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop4 : b ≤ 4
  · exact ⟨endProjdev010, 1, 4, by omega, by omega, endProjdev010_ok, by decide +kernel⟩
  by_cases stop12 : b ≤ 12
  · exact ⟨tightEnddev011, 5, 12, by omega, by omega, tightEnddev011_ok, by decide +kernel⟩
  by_cases stop49 : b ≤ 49
  · exact ⟨tightEnddev012, 13, 49, by omega, by omega, tightEnddev012_ok, by decide +kernel⟩
  by_cases stop158 : b ≤ 158
  · exact ⟨tightEnddev013, 50, 158, by omega, by omega, tightEnddev013_ok, by decide +kernel⟩
  by_cases stop240 : b ≤ 240
  · exact ⟨endProjdev014, 159, 240, by omega, by omega, endProjdev014_ok, by decide +kernel⟩
  by_cases stop308 : b ≤ 308
  · exact ⟨endProjdev015, 241, 308, by omega, by omega, endProjdev015_ok, by decide +kernel⟩
  exact ⟨endProjdev016, 309, 490, by omega, by omega, endProjdev016_ok, by decide +kernel⟩

theorem projected3201_pair8_tight_3439_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3439)
    (hl : 3201 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3439)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 15780000000000000 := by
  by_cases hlast100 : a ≤ 100
  · exact range_count_end7045 hlo hhi hl hh tightEndpencil1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast240 : a ≤ 240
  · exact range_count_end7045 hlo hhi hl hh tightEndpencil101 hp ha hpos (by omega) (by omega) hs hz
  exact range_count_end7045 hlo hhi hl hh tightEndpencil241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3201_pair8_tight_3439_7045

end Koala7039.Projection
