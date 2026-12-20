import ProximityPrize.SubmissionLower.W14BroadProjectionDevices7045

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w141pencil1 : rangeTest 2031 2340 8 1 100 38455515748495138 ⟨2724348498766050,137968637686359220,677526546307372⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop18 : b ≤ 18
  · exact ⟨w141dev001, 1, 18, by omega, by omega, w141dev001_broad_ok, by decide +kernel⟩
  by_cases stop54 : b ≤ 54
  · exact ⟨w141dev002, 19, 54, by omega, by omega, w141dev002_broad_ok, by decide +kernel⟩
  exact ⟨w141dev003, 55, 100, by omega, by omega, w141dev003_broad_ok, by decide +kernel⟩

private theorem w141pencil101 : rangeTest 2031 2340 8 101 240 38455515748495138 ⟨541881267743280,140306410980220457,399225485451484⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop11 : b ≤ 11
  · exact ⟨w141dev001, 1, 11, by omega, by omega, w141dev001_broad_ok, by decide +kernel⟩
  by_cases stop73 : b ≤ 73
  · exact ⟨w141dev004, 12, 73, by omega, by omega, w141dev004_broad_ok, by decide +kernel⟩
  exact ⟨w141dev005, 74, 240, by omega, by omega, w141dev005_broad_ok, by decide +kernel⟩

private theorem w141pencil241 : rangeTest 2031 2340 8 241 490 38455515748495138 ⟨1998413933478175,71816384364496560,430502407660777⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hb hh
  by_cases stop4 : b ≤ 4
  · exact ⟨w141dev006, 1, 4, by omega, by omega, w141dev006_broad_ok, by decide +kernel⟩
  by_cases stop12 : b ≤ 12
  · exact ⟨w141dev007, 5, 12, by omega, by omega, w141dev007_broad_ok, by decide +kernel⟩
  by_cases stop45 : b ≤ 45
  · exact ⟨w141dev008, 13, 45, by omega, by omega, w141dev008_broad_ok, by decide +kernel⟩
  by_cases stop133 : b ≤ 133
  · exact ⟨w141dev009, 46, 133, by omega, by omega, w141dev009_broad_ok, by decide +kernel⟩
  by_cases stop245 : b ≤ 245
  · exact ⟨w141dev010, 134, 245, by omega, by omega, w141dev010_broad_ok, by decide +kernel⟩
  exact ⟨w141dev011, 246, 490, by omega, by omega, w141dev011_broad_ok, by decide +kernel⟩

theorem projected2031_8_2340_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2031 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2340)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 38455515748495138 := by
  by_cases hlast100 : a ≤ 100
  · exact range_count hlo hhi hl hh w141pencil1 hp ha hpos (by omega) (by omega) hs hz
  by_cases hlast240 : a ≤ 240
  · exact range_count hlo hhi hl hh w141pencil101 hp ha hpos (by omega) (by omega) hs hz
  exact range_count hlo hhi hl hh w141pencil241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2031_8_2340_7045

end Koala7039.Projection
