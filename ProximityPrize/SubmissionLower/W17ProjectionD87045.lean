import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.W17ProjectionD8Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w17ProjectionD8Band1 : rangeTest 2751 2900 8 1 100 25700000000000000 ⟨3155264672294320,55046532585366112,995779647448470⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop13 : b ≤ 13
  · exact ⟨w17ProjectionD8Device1, 1, 13, by omega, by omega, w17ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop30 : b ≤ 30
    · exact ⟨w17ProjectionD8Device2, 14, 30, by omega, by omega, w17ProjectionD8Device2_ok, by decide +kernel⟩
    ·
      exact ⟨w17ProjectionD8Device3, 31, 100, by omega, by omega, w17ProjectionD8Device3_ok, by decide +kernel⟩

private theorem w17ProjectionD8Band101 : rangeTest 2751 2900 8 101 240 25700000000000000 ⟨2870212962565193,70477153809250100,304135408095900⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop14 : b ≤ 14
  · exact ⟨w17ProjectionD8Device1, 1, 14, by omega, by omega, w17ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop83 : b ≤ 83
    · exact ⟨w17ProjectionD8Device4, 15, 83, by omega, by omega, w17ProjectionD8Device4_ok, by decide +kernel⟩
    ·
      exact ⟨w17ProjectionD8Device5, 84, 240, by omega, by omega, w17ProjectionD8Device5_ok, by decide +kernel⟩

private theorem w17ProjectionD8Band241 : rangeTest 2751 2900 8 241 489 25700000000000000 ⟨1750598194189916,33401001462918433,335253628141735⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop9 : b ≤ 9
  · exact ⟨w17ProjectionD8Device6, 1, 9, by omega, by omega, w17ProjectionD8Device6_ok, by decide +kernel⟩
  ·
    by_cases hstop35 : b ≤ 35
    · exact ⟨w17ProjectionD8Device7, 10, 35, by omega, by omega, w17ProjectionD8Device7_ok, by decide +kernel⟩
    ·
      by_cases hstop143 : b ≤ 143
      · exact ⟨w17ProjectionD8Device8, 36, 143, by omega, by omega, w17ProjectionD8Device8_ok, by decide +kernel⟩
      ·
        exact ⟨w17ProjectionD8Device9, 144, 489, by omega, by omega, w17ProjectionD8Device9_ok, by decide +kernel⟩

theorem projected2751_8_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2751 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 489)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 25700000000000000 := by
  by_cases hcut100 : a ≤ 100
  · exact range_count hlo hhi hl hh w17ProjectionD8Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut240 : a ≤ 240
    · exact range_count hlo hhi hl hh w17ProjectionD8Band101 hp ha hpos (by omega) (by omega) hs hz
    ·
      exact range_count hlo hhi hl hh w17ProjectionD8Band241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2751_8_7045

end Koala7039.Projection
