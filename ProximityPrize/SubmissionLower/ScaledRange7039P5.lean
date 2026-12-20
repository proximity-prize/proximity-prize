import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C2
import ProximityPrize.SubmissionLower.ScaledRows7039C4
import ProximityPrize.SubmissionLower.ScaledRows7039C5
import ProximityPrize.SubmissionLower.ScaledRows7039C6
import ProximityPrize.SubmissionLower.ScaledRows7039C8
import ProximityPrize.SubmissionLower.ScaledRows7039C9
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C11
import ProximityPrize.SubmissionLower.ScaledRows7039C12
import ProximityPrize.SubmissionLower.ScaledRows7039C13
import ProximityPrize.SubmissionLower.ScaledRows7039C14
import ProximityPrize.SubmissionLower.ScaledRows7039C15

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2601_8_1 : schedule 2601 2900 8 1 60 55500000000000000 ⟨12286600000000000, 72495449999998995, 353000000000000⟩ 59539200000000000 9 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet2, 93, 1, 6, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet18, 91, 7, 9, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 10, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e41 : b ≤ 41
    · refine ⟨sheet57, 89, 20, 41, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 42, 60, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e39 : b ≤ 39
    · refine ⟨sheet40, 89, 1, 39, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 40, 60, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e58 : b ≤ 58
    · refine ⟨sheet40, 89, 1, 58, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 59, 60, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet40, 89, 1, 60, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_61 : schedule 2601 2900 8 61 70 55500000000000000 ⟨12286600000000000, 74543999999998995, 375580000000000⟩ 46234400000000000 9 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet2, 93, 1, 5, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet18, 91, 6, 9, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 10, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e42 : b ≤ 42
    · refine ⟨sheet57, 89, 20, 42, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 43, 70, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e40 : b ≤ 40
    · refine ⟨sheet40, 89, 1, 40, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 41, 70, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e60 : b ≤ 60
    · refine ⟨sheet40, 89, 1, 60, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet77, 89, 61, 70, by omega, by omega, entry77_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet40, 89, 1, 70, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_71 : schedule 2601 2900 8 71 85 55500000000000000 ⟨12286600000000000, 71960087499998995, 427250000000000⟩ 46544400000000000 9 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet2, 93, 1, 5, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet18, 91, 6, 9, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 10, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e42 : b ≤ 42
    · refine ⟨sheet57, 89, 20, 42, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 43, 85, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e39 : b ≤ 39
    · refine ⟨sheet40, 89, 1, 39, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 40, 85, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e59 : b ≤ 59
    · refine ⟨sheet40, 89, 1, 59, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 60, 85, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e78 : b ≤ 78
    · refine ⟨sheet40, 89, 1, 78, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 79, 85, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_86 : schedule 2601 2900 8 86 100 55500000000000000 ⟨12286600000000000, 70892674999998995, 407070000000000⟩ 46423300000000000 9 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet2, 93, 1, 5, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet18, 91, 6, 9, by omega, by omega, entry18_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet31, 89, 10, 19, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e41 : b ≤ 41
    · refine ⟨sheet57, 89, 20, 41, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 42, 100, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e38 : b ≤ 38
    · refine ⟨sheet40, 89, 1, 38, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 39, 100, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e57 : b ≤ 57
    · refine ⟨sheet40, 89, 1, 57, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 58, 100, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e76 : b ≤ 76
    · refine ⟨sheet40, 89, 1, 76, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 77, 100, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_101 : schedule 2601 2900 8 101 130 55500000000000000 ⟨10475010000000000, 76386062499998995, 410760000000000⟩ 38931800000000000 8 sheet34 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry34_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet2, 93, 1, 3, by omega, by omega, entry2_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet21, 90, 4, 8, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet21, 90, 9, 9, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet31, 89, 10, 20, by omega, by omega, entry31_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e43 : b ≤ 43
    · refine ⟨sheet57, 89, 21, 43, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 44, 130, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e41 : b ≤ 41
    · refine ⟨sheet40, 89, 1, 41, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 42, 130, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e61 : b ≤ 61
    · refine ⟨sheet40, 89, 1, 61, by omega, by omega, entry40_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 62, 130, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e35 : b ≤ 35
    · refine ⟨sheet21, 91, 1, 35, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet91, 89, 36, 130, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_131 : schedule 2601 2900 8 131 190 55500000000000000 ⟨7703110000000000, 80115087499998995, 487730000000000⟩ 26324300000000000 5 sheet38 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry38_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e5 : b ≤ 5
    · refine ⟨sheet10, 92, 1, 5, by omega, by omega, entry10_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e9 : b ≤ 9
    · refine ⟨sheet21, 90, 6, 9, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet38, 89, 10, 20, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e46 : b ≤ 46
    · refine ⟨sheet57, 89, 21, 46, by omega, by omega, entry57_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 47, 190, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e41 : b ≤ 41
    · refine ⟨sheet38, 89, 1, 41, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 42, 190, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e61 : b ≤ 61
    · refine ⟨sheet38, 89, 1, 61, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 62, 190, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e80 : b ≤ 80
    · refine ⟨sheet38, 89, 1, 80, by omega, by omega, entry38_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 81, 190, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_191 : schedule 2601 2900 8 191 300 55500000000000000 ⟨5559630000000000, 75464562499998995, 487130000000000⟩ 23608300000000000 8 sheet62 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry62_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e3 : b ≤ 3
    · refine ⟨sheet10, 92, 1, 3, by omega, by omega, entry10_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e8 : b ≤ 8
    · refine ⟨sheet21, 90, 4, 8, by omega, by omega, entry21_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e41 : b ≤ 41
    · refine ⟨sheet62, 89, 9, 41, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e196 : b ≤ 196
    · refine ⟨sheet108, 89, 42, 196, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 197, 300, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e81 : b ≤ 81
    · refine ⟨sheet62, 89, 1, 81, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet108, 89, 82, 300, by omega, by omega, entry108_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e120 : b ≤ 120
    · refine ⟨sheet62, 89, 1, 120, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 121, 300, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e158 : b ≤ 158
    · refine ⟨sheet62, 89, 1, 158, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 159, 300, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2601_8_301 : schedule 2601 2900 8 301 398 55500000000000000 ⟨4009380000000000, 75849029999998995, 444110000000000⟩ 14707400000000000 11 sheet68 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry68_2601,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e10 : b ≤ 10
    · refine ⟨sheet20, 90, 1, 10, by omega, by omega, entry20_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet62, 89, 11, 11, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e39 : b ≤ 39
    · refine ⟨sheet62, 89, 12, 39, by omega, by omega, entry62_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e103 : b ≤ 103
    · refine ⟨sheet91, 89, 40, 103, by omega, by omega, entry91_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 104, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e134 : b ≤ 134
    · refine ⟨sheet68, 89, 1, 134, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 135, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e198 : b ≤ 198
    · refine ⟨sheet68, 89, 1, 198, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 199, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e259 : b ≤ 259
    · refine ⟨sheet68, 89, 1, 259, by omega, by omega, entry68_2601, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet114, 89, 260, 398, by omega, by omega, entry114_2601, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2601_8 {u del} {M : P1.ModelAt 35095 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179060 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 391 ≤ M.overhead) (hhi : M.overhead ≤ 3349)
    (hl : 2601 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2900)
    (hp : Triad p 8 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 398)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 55500000000000000 := by
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2601_8_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b70 : a ≤ 70
  · exact schedule_count hlo hhi hl hh proof2601_8_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b85 : a ≤ 85
  · exact schedule_count hlo hhi hl hh proof2601_8_71 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b100 : a ≤ 100
  · exact schedule_count hlo hhi hl hh proof2601_8_86 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b130 : a ≤ 130
  · exact schedule_count hlo hhi hl hh proof2601_8_101 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b190 : a ≤ 190
  · exact schedule_count hlo hhi hl hh proof2601_8_131 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b300 : a ≤ 300
  · exact schedule_count hlo hhi hl hh proof2601_8_191 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2601_8_301 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases
