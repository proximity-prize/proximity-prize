import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.Upper2901ProjectionD8Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem upper2901ProjectionD8Band1 : rangeTest 2901 3100 8 1 100 20500000000000000 ⟨2740206762985357,57647533466553978,393036854090725⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop12 : b ≤ 12
  · exact ⟨upper2901ProjectionD8Device1, 1, 12, by omega, by omega, upper2901ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop23 : b ≤ 23
    · exact ⟨upper2901ProjectionD8Device2, 13, 23, by omega, by omega, upper2901ProjectionD8Device2_ok, by decide +kernel⟩
    ·
      by_cases hstop52 : b ≤ 52
      · exact ⟨upper2901ProjectionD8Device3, 24, 52, by omega, by omega, upper2901ProjectionD8Device3_ok, by decide +kernel⟩
      ·
        exact ⟨upper2901ProjectionD8Device4, 53, 100, by omega, by omega, upper2901ProjectionD8Device4_ok, by decide +kernel⟩

private theorem upper2901ProjectionD8Band101 : rangeTest 2901 3100 8 101 240 20500000000000000 ⟨2909530621415880,37726165808451884,323959010273143⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop6 : b ≤ 6
  · exact ⟨upper2901ProjectionD8Device1, 1, 6, by omega, by omega, upper2901ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop19 : b ≤ 19
    · exact ⟨upper2901ProjectionD8Device5, 7, 19, by omega, by omega, upper2901ProjectionD8Device5_ok, by decide +kernel⟩
    ·
      by_cases hstop67 : b ≤ 67
      · exact ⟨upper2901ProjectionD8Device6, 20, 67, by omega, by omega, upper2901ProjectionD8Device6_ok, by decide +kernel⟩
      ·
        exact ⟨upper2901ProjectionD8Device7, 68, 240, by omega, by omega, upper2901ProjectionD8Device7_ok, by decide +kernel⟩

private theorem upper2901ProjectionD8Band241 : rangeTest 2901 3100 8 241 490 20500000000000000 ⟨1375749395603009,20781251909386390,264819688316819⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop4 : b ≤ 4
  · exact ⟨upper2901ProjectionD8Device8, 1, 4, by omega, by omega, upper2901ProjectionD8Device8_ok, by decide +kernel⟩
  ·
    by_cases hstop5 : b ≤ 5
    · exact ⟨upper2901ProjectionD8Device9, 5, 5, by omega, by omega, upper2901ProjectionD8Device9_ok, by decide +kernel⟩
    ·
      by_cases hstop11 : b ≤ 11
      · exact ⟨upper2901ProjectionD8Device10, 6, 11, by omega, by omega, upper2901ProjectionD8Device10_ok, by decide +kernel⟩
      ·
        by_cases hstop29 : b ≤ 29
        · exact ⟨upper2901ProjectionD8Device11, 12, 29, by omega, by omega, upper2901ProjectionD8Device11_ok, by decide +kernel⟩
        ·
          by_cases hstop68 : b ≤ 68
          · exact ⟨upper2901ProjectionD8Device12, 30, 68, by omega, by omega, upper2901ProjectionD8Device12_ok, by decide +kernel⟩
          ·
            by_cases hstop99 : b ≤ 99
            · exact ⟨upper2901ProjectionD8Device13, 69, 99, by omega, by omega, upper2901ProjectionD8Device13_ok, by decide +kernel⟩
            ·
              by_cases hstop222 : b ≤ 222
              · exact ⟨upper2901ProjectionD8Device14, 100, 222, by omega, by omega, upper2901ProjectionD8Device14_ok, by decide +kernel⟩
              ·
                exact ⟨upper2901ProjectionD8Device15, 223, 490, by omega, by omega, upper2901ProjectionD8Device15_ok, by decide +kernel⟩

theorem projected2901_8_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2901 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 3100)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 20500000000000000 := by
  by_cases hcut100 : a ≤ 100
  · exact range_count hlo hhi hl hh upper2901ProjectionD8Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut240 : a ≤ 240
    · exact range_count hlo hhi hl hh upper2901ProjectionD8Band101 hp ha hpos (by omega) (by omega) hs hz
    ·
      exact range_count hlo hhi hl hh upper2901ProjectionD8Band241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2901_8_7045

end Koala7039.Projection
