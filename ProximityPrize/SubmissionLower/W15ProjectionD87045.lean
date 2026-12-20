import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.W15ProjectionD8Rows7045PartBundle000

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w15ProjectionD8Band1 : rangeTest 2341 2600 8 1 100 38400000000000000 ⟨3360387202385476,123631114878439932,298628782778620⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop22 : b ≤ 22
  · exact ⟨w15ProjectionD8Device1, 1, 22, by omega, by omega, w15ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop64 : b ≤ 64
    · exact ⟨w15ProjectionD8Device2, 23, 64, by omega, by omega, w15ProjectionD8Device2_ok, by decide +kernel⟩
    ·
      exact ⟨w15ProjectionD8Device3, 65, 100, by omega, by omega, w15ProjectionD8Device3_ok, by decide +kernel⟩

private theorem w15ProjectionD8Band101 : rangeTest 2341 2600 8 101 240 38400000000000000 ⟨715451179397558,141225926228984038,206755998586306⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop16 : b ≤ 16
  · exact ⟨w15ProjectionD8Device1, 1, 16, by omega, by omega, w15ProjectionD8Device1_ok, by decide +kernel⟩
  ·
    by_cases hstop67 : b ≤ 67
    · exact ⟨w15ProjectionD8Device4, 17, 67, by omega, by omega, w15ProjectionD8Device4_ok, by decide +kernel⟩
    ·
      exact ⟨w15ProjectionD8Device5, 68, 240, by omega, by omega, w15ProjectionD8Device5_ok, by decide +kernel⟩

private theorem w15ProjectionD8Band241 : rangeTest 2341 2600 8 241 490 38400000000000000 ⟨3842955819495865,45586507962901939,470656593890362⟩ := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, ?_⟩
  intro b hpos hmax
  by_cases hstop9 : b ≤ 9
  · exact ⟨w15ProjectionD8Device6, 1, 9, by omega, by omega, w15ProjectionD8Device6_ok, by decide +kernel⟩
  ·
    by_cases hstop30 : b ≤ 30
    · exact ⟨w15ProjectionD8Device7, 10, 30, by omega, by omega, w15ProjectionD8Device7_ok, by decide +kernel⟩
    ·
      by_cases hstop152 : b ≤ 152
      · exact ⟨w15ProjectionD8Device8, 31, 152, by omega, by omega, w15ProjectionD8Device8_ok, by decide +kernel⟩
      ·
        exact ⟨w15ProjectionD8Device9, 153, 490, by omega, by omega, w15ProjectionD8Device9_ok, by decide +kernel⟩

theorem projected2341_8_7045 {u del} {M : P1.ModelAt 35211 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179002 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 122 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2341 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2600)
    (hp : Pencil p 8 a) (ha : p.degreeOf 3 = a) (hpos : 1 ≤ a) (hmax : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 38400000000000000 := by
  by_cases hcut100 : a ≤ 100
  · exact range_count hlo hhi hl hh w15ProjectionD8Band1 hp ha hpos (by omega) (by omega) hs hz
  ·
    by_cases hcut240 : a ≤ 240
    · exact range_count hlo hhi hl hh w15ProjectionD8Band101 hp ha hpos (by omega) (by omega) hs hz
    ·
      exact range_count hlo hhi hl hh w15ProjectionD8Band241 hp ha hpos (by omega) (by omega) hs hz

#print axioms projected2341_8_7045

end Koala7039.Projection
