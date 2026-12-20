import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.Upper3101ProjectionD8Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem upper3101ProjectionD8Band1 : rangeTest 3101 3200 8 1 100 23500000000000000 ⟨2572997053322617,75828708860577268,180230585362354⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop19 : b ≤ 19
  · exact ⟨upper3101ProjectionD8Device1, 1, 19, by omega, by omega, upper3101ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop52 : b ≤ 52
    · exact ⟨upper3101ProjectionD8Device2, 20, 52, by omega, by omega, upper3101ProjectionD8Device2_ok, by decide +kernel⟩
    ·
      exact ⟨upper3101ProjectionD8Device3, 53, 100, by omega, by omega, upper3101ProjectionD8Device3_ok, by decide +kernel⟩

private theorem upper3101ProjectionD8Band101 : rangeTest 3101 3200 8 101 240 23500000000000000 ⟨3871519700046813,45299362182455701,277925181289668⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop10 : b ≤ 10
  · exact ⟨upper3101ProjectionD8Device1, 1, 10, by omega, by omega, upper3101ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop23 : b ≤ 23
    · exact ⟨upper3101ProjectionD8Device4, 11, 23, by omega, by omega, upper3101ProjectionD8Device4_ok, by decide +kernel⟩
    ·
      by_cases hstop109 : b ≤ 109
      · exact ⟨upper3101ProjectionD8Device5, 24, 109, by omega, by omega, upper3101ProjectionD8Device5_ok, by decide +kernel⟩
      ·
        exact ⟨upper3101ProjectionD8Device6, 110, 240, by omega, by omega, upper3101ProjectionD8Device6_ok, by decide +kernel⟩

private theorem upper3101ProjectionD8Band241 : rangeTest 3101 3200 8 241 490 23500000000000000 ⟨1672913530507185,21048118159806142,337499151436333⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop6 : b ≤ 6
  · exact ⟨upper3101ProjectionD8Device7, 1, 6, by omega, by omega, upper3101ProjectionD8Device7_ok, by decide +kernel⟩
  ·
    by_cases hstop12 : b ≤ 12
    · exact ⟨upper3101ProjectionD8Device8, 7, 12, by omega, by omega, upper3101ProjectionD8Device8_ok, by decide +kernel⟩
    ·
      by_cases hstop47 : b ≤ 47
      · exact ⟨upper3101ProjectionD8Device9, 13, 47, by omega, by omega, upper3101ProjectionD8Device9_ok, by decide +kernel⟩
      ·
        by_cases hstop164 : b ≤ 164
        · exact ⟨upper3101ProjectionD8Device6, 48, 164, by omega, by omega, upper3101ProjectionD8Device6_ok, by decide +kernel⟩
        ·
          exact ⟨upper3101ProjectionD8Device10, 165, 490, by omega, by omega, upper3101ProjectionD8Device10_ok, by decide +kernel⟩

theorem projected3101_8_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 3101 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3200)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 23500000000000000 := by
  by_cases hcut100 : a ≤ 100
  · exact range_count hlo hhi hl hh upper3101ProjectionD8Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut240 : a ≤ 240
    · exact range_count hlo hhi hl hh upper3101ProjectionD8Band101 hp ha hpos (by omega) (by omega) hs hz
    ·
      exact range_count hlo hhi hl hh upper3101ProjectionD8Band241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected3101_8_7045

end Koala7039.Projection
