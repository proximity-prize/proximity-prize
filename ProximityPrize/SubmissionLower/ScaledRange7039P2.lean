import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C2
import ProximityPrize.SubmissionLower.ScaledRows7039C3
import ProximityPrize.SubmissionLower.ScaledRows7039C8
import ProximityPrize.SubmissionLower.ScaledRows7039C9
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C15
import ProximityPrize.SubmissionLower.ScaledRows7039C20
import ProximityPrize.SubmissionLower.ScaledRows7039C23
import ProximityPrize.SubmissionLower.ScaledRows7039C24
import ProximityPrize.SubmissionLower.ScaledRows7039C25
import ProximityPrize.SubmissionLower.ScaledRows7039C26
import ProximityPrize.SubmissionLower.ScaledRows7039C27
import ProximityPrize.SubmissionLower.ScaledRows7039C28

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2341_11_1 : schedule 2341 2600 11 1 37 57200000000000000 ⟨4680700000000000, 117295234999998765, 122280000000000⟩ 0 1 sheet3 91 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry3_2341,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet3, 91, 1, 1, by omega, by omega, entry3_2341, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet10, 90, 2, 12, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet25, 89, 13, 21, by omega, by omega, entry25_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet51, 89, 22, 33, by omega, by omega, entry51_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet87, 89, 34, 37, by omega, by omega, entry87_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e25 : b ≤ 25
    · refine ⟨sheet10, 90, 1, 25, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet51, 89, 26, 37, by omega, by omega, entry51_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet10, 90, 1, 37, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet10, 90, 1, 37, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2341_11_38 : schedule 2341 2600 11 38 60 57200000000000000 ⟨4700210000000000, 110771247499998765, 503510000000000⟩ 0 1 sheet3 91 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry3_2341,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet10, 90, 1, 1, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet10, 90, 2, 12, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet25, 89, 13, 21, by omega, by omega, entry25_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e35 : b ≤ 35
    · refine ⟨sheet51, 89, 22, 35, by omega, by omega, entry51_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 36, 60, by omega, by omega, entry86_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e24 : b ≤ 24
    · refine ⟨sheet10, 90, 1, 24, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet51, 89, 25, 60, by omega, by omega, entry51_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e36 : b ≤ 36
    · refine ⟨sheet10, 90, 1, 36, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 37, 60, by omega, by omega, entry86_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e48 : b ≤ 48
    · refine ⟨sheet10, 90, 1, 48, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet86, 89, 49, 60, by omega, by omega, entry86_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2341_11_61 : schedule 2341 2600 11 61 89 57200000000000000 ⟨5980480000000000, 95611874999998765, 503780000000000⟩ 19126000000000000 9 sheet36 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry36_2341,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e9 : b ≤ 9
    · refine ⟨sheet10, 90, 1, 9, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e25 : b ≤ 25
    · refine ⟨sheet58, 89, 10, 25, by omega, by omega, entry58_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e50 : b ≤ 50
    · refine ⟨sheet93, 89, 26, 50, by omega, by omega, entry93_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet143, 89, 51, 89, by omega, by omega, entry143_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e38 : b ≤ 38
    · refine ⟨sheet36, 89, 1, 38, by omega, by omega, entry36_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet93, 89, 39, 89, by omega, by omega, entry93_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e56 : b ≤ 56
    · refine ⟨sheet36, 89, 1, 56, by omega, by omega, entry36_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet143, 89, 57, 89, by omega, by omega, entry143_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet36, 89, 1, 74, by omega, by omega, entry36_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet143, 89, 75, 89, by omega, by omega, entry143_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2341_11_90 : schedule 2341 2600 11 90 140 57200000000000000 ⟨3016190000000000, 87746027499998765, 666430000000000⟩ 64375700000000000 8 sheet43 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry43_2341,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e8 : b ≤ 8
    · refine ⟨sheet10, 90, 1, 8, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e28 : b ≤ 28
    · refine ⟨sheet65, 89, 9, 28, by omega, by omega, entry65_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e49 : b ≤ 49
    · refine ⟨sheet93, 89, 29, 49, by omega, by omega, entry93_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet149, 89, 50, 140, by omega, by omega, entry149_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e47 : b ≤ 47
    · refine ⟨sheet43, 89, 1, 47, by omega, by omega, entry43_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet149, 89, 48, 140, by omega, by omega, entry149_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e70 : b ≤ 70
    · refine ⟨sheet43, 89, 1, 70, by omega, by omega, entry43_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet149, 89, 71, 140, by omega, by omega, entry149_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e92 : b ≤ 92
    · refine ⟨sheet43, 89, 1, 92, by omega, by omega, entry43_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet149, 89, 93, 140, by omega, by omega, entry149_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2341_11_141 : schedule 2341 2600 11 141 235 57200000000000000 ⟨4571010000000000, 70907759999998765, 668370000000000⟩ 35310800000000000 6 sheet53 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry53_2341,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet10, 90, 1, 6, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e22 : b ≤ 22
    · refine ⟨sheet55, 89, 7, 22, by omega, by omega, entry55_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e77 : b ≤ 77
    · refine ⟨sheet135, 89, 23, 77, by omega, by omega, entry135_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet176, 89, 78, 235, by omega, by omega, entry176_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e46 : b ≤ 46
    · refine ⟨sheet53, 89, 1, 46, by omega, by omega, entry53_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e150 : b ≤ 150
    · refine ⟨sheet135, 89, 47, 150, by omega, by omega, entry135_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet176, 89, 151, 235, by omega, by omega, entry176_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e68 : b ≤ 68
    · refine ⟨sheet53, 89, 1, 68, by omega, by omega, entry53_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet149, 89, 69, 235, by omega, by omega, entry149_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e89 : b ≤ 89
    · refine ⟨sheet53, 89, 1, 89, by omega, by omega, entry53_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet176, 89, 90, 235, by omega, by omega, entry176_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2341_11_236 : schedule 2341 2600 11 236 355 57200000000000000 ⟨4116620000000000, 61652644999998765, 594960000000000⟩ 27729600000000000 5 sheet48 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry48_2341,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet10, 90, 1, 5, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet54, 89, 6, 19, by omega, by omega, entry54_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e33 : b ≤ 33
    · refine ⟨sheet93, 89, 20, 33, by omega, by omega, entry93_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e62 : b ≤ 62
    · refine ⟨sheet135, 89, 34, 62, by omega, by omega, entry135_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e90 : b ≤ 90
    · refine ⟨sheet149, 89, 63, 90, by omega, by omega, entry149_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e175 : b ≤ 175
    · refine ⟨sheet176, 89, 91, 175, by omega, by omega, entry176_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet188, 89, 176, 355, by omega, by omega, entry188_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e38 : b ≤ 38
    · refine ⟨sheet53, 89, 1, 38, by omega, by omega, entry53_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e121 : b ≤ 121
    · refine ⟨sheet135, 89, 39, 121, by omega, by omega, entry135_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e334 : b ≤ 334
    · refine ⟨sheet176, 89, 122, 334, by omega, by omega, entry176_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet188, 89, 335, 355, by omega, by omega, entry188_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e56 : b ≤ 56
    · refine ⟨sheet53, 89, 1, 56, by omega, by omega, entry53_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e178 : b ≤ 178
    · refine ⟨sheet135, 89, 57, 178, by omega, by omega, entry135_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet188, 89, 179, 355, by omega, by omega, entry188_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e74 : b ≤ 74
    · refine ⟨sheet53, 89, 1, 74, by omega, by omega, entry53_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet176, 89, 75, 355, by omega, by omega, entry176_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2341_11_356 : schedule 2341 2600 11 356 490 57200000000000000 ⟨4183260000000000, 40867784999998765, 593820000000000⟩ 29708600000000000 5 sheet52 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry52_2341,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet10, 90, 1, 5, by omega, by omega, entry10_2341, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet52, 89, 6, 12, by omega, by omega, entry52_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e34 : b ≤ 34
    · refine ⟨sheet137, 89, 13, 34, by omega, by omega, entry137_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e79 : b ≤ 79
    · refine ⟨sheet165, 89, 35, 79, by omega, by omega, entry165_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e160 : b ≤ 160
    · refine ⟨sheet191, 89, 80, 160, by omega, by omega, entry191_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet196, 89, 161, 490, by omega, by omega, entry196_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e23 : b ≤ 23
    · refine ⟨sheet52, 89, 1, 23, by omega, by omega, entry52_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e81 : b ≤ 81
    · refine ⟨sheet135, 89, 24, 81, by omega, by omega, entry135_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e302 : b ≤ 302
    · refine ⟨sheet191, 89, 82, 302, by omega, by omega, entry191_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet196, 89, 303, 490, by omega, by omega, entry196_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e35 : b ≤ 35
    · refine ⟨sheet52, 89, 1, 35, by omega, by omega, entry52_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e223 : b ≤ 223
    · refine ⟨sheet165, 89, 36, 223, by omega, by omega, entry165_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet196, 89, 224, 490, by omega, by omega, entry196_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e46 : b ≤ 46
    · refine ⟨sheet52, 89, 1, 46, by omega, by omega, entry52_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e287 : b ≤ 287
    · refine ⟨sheet165, 89, 47, 287, by omega, by omega, entry165_2341, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet196, 89, 288, 490, by omega, by omega, entry196_2341, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2341_11 {u del} {M : P1.ModelAt 35193 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179011 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2341 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2600)
    (hp : Triad p 11 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 57200000000000000 := by
  by_cases b37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh proof2341_11_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2341_11_38 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b89 : a ≤ 89
  · exact schedule_count hlo hhi hl hh proof2341_11_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b140 : a ≤ 140
  · exact schedule_count hlo hhi hl hh proof2341_11_90 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b235 : a ≤ 235
  · exact schedule_count hlo hhi hl hh proof2341_11_141 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b355 : a ≤ 355
  · exact schedule_count hlo hhi hl hh proof2341_11_236 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2341_11_356 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases
