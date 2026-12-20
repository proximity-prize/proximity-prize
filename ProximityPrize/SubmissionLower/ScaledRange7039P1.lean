import ProximityPrize.SubmissionLower.ScaledFund7039
import ProximityPrize.SubmissionLower.ScaledRows7039C1
import ProximityPrize.SubmissionLower.ScaledRows7039C5
import ProximityPrize.SubmissionLower.ScaledRows7039C6
import ProximityPrize.SubmissionLower.ScaledRows7039C7
import ProximityPrize.SubmissionLower.ScaledRows7039C10
import ProximityPrize.SubmissionLower.ScaledRows7039C11
import ProximityPrize.SubmissionLower.ScaledRows7039C12
import ProximityPrize.SubmissionLower.ScaledRows7039C13
import ProximityPrize.SubmissionLower.ScaledRows7039C14
import ProximityPrize.SubmissionLower.ScaledRows7039C16
import ProximityPrize.SubmissionLower.ScaledRows7039C17
import ProximityPrize.SubmissionLower.ScaledRows7039C19
import ProximityPrize.SubmissionLower.ScaledRows7039C20
import ProximityPrize.SubmissionLower.ScaledRows7039C22
import ProximityPrize.SubmissionLower.ScaledRows7039C24
import ProximityPrize.SubmissionLower.ScaledRows7039C28

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks

theorem proof2031_9_1 : schedule 2031 2340 9 1 37 58200000000000000 ⟨5369430000000000, 118501327499998765, 451740000000000⟩ 0 1 sheet1 92 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry1_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet1, 92, 1, 1, by omega, by omega, entry1_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet6, 90, 2, 13, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet17, 89, 14, 21, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e34 : b ≤ 34
    · refine ⟨sheet33, 89, 22, 34, by omega, by omega, entry33_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet67, 89, 35, 37, by omega, by omega, entry67_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e26 : b ≤ 26
    · refine ⟨sheet6, 90, 1, 26, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet33, 89, 27, 37, by omega, by omega, entry33_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet6, 90, 1, 37, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet17, 89, 1, 37, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_38 : schedule 2031 2340 9 38 60 58200000000000000 ⟨5369430000000000, 110872222499998765, 787180000000000⟩ 0 1 sheet1 92 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry1_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet6, 90, 1, 1, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet6, 90, 2, 12, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e21 : b ≤ 21
    · refine ⟨sheet17, 89, 13, 21, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e36 : b ≤ 36
    · refine ⟨sheet33, 89, 22, 36, by omega, by omega, entry33_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet72, 89, 37, 60, by omega, by omega, entry72_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e25 : b ≤ 25
    · refine ⟨sheet6, 90, 1, 25, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet33, 89, 26, 60, by omega, by omega, entry33_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet6, 90, 1, 37, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet72, 89, 38, 60, by omega, by omega, entry72_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · refine ⟨sheet17, 89, 1, 60, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_61 : schedule 2031 2340 9 61 89 58200000000000000 ⟨5369390000000000, 113617444999998765, 407310000000000⟩ 0 1 sheet1 92 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry1_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e1 : b ≤ 1
    · refine ⟨sheet6, 90, 1, 1, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e12 : b ≤ 12
    · refine ⟨sheet6, 90, 2, 12, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e20 : b ≤ 20
    · refine ⟨sheet17, 89, 13, 20, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e44 : b ≤ 44
    · refine ⟨sheet80, 89, 21, 44, by omega, by omega, entry80_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet125, 89, 45, 89, by omega, by omega, entry125_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e24 : b ≤ 24
    · refine ⟨sheet6, 90, 1, 24, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e87 : b ≤ 87
    · refine ⟨sheet80, 89, 25, 87, by omega, by omega, entry80_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet125, 89, 88, 89, by omega, by omega, entry125_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e36 : b ≤ 36
    · refine ⟨sheet6, 90, 1, 36, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet80, 89, 37, 89, by omega, by omega, entry80_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e81 : b ≤ 81
    · refine ⟨sheet17, 89, 1, 81, by omega, by omega, entry17_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet125, 89, 82, 89, by omega, by omega, entry125_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_90 : schedule 2031 2340 9 90 140 58200000000000000 ⟨5680260000000000, 89347269999998765, 701560000000000⟩ 29828100000000000 9 sheet35 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry35_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e9 : b ≤ 9
    · refine ⟨sheet6, 90, 1, 9, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e32 : b ≤ 32
    · refine ⟨sheet57, 89, 10, 32, by omega, by omega, entry57_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e39 : b ≤ 39
    · refine ⟨sheet80, 89, 33, 39, by omega, by omega, entry80_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e46 : b ≤ 46
    · refine ⟨sheet72, 89, 40, 46, by omega, by omega, entry72_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e92 : b ≤ 92
    · refine ⟨sheet125, 89, 47, 92, by omega, by omega, entry125_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet150, 89, 93, 140, by omega, by omega, entry150_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e47 : b ≤ 47
    · refine ⟨sheet35, 89, 1, 47, by omega, by omega, entry35_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet125, 89, 48, 140, by omega, by omega, entry125_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e69 : b ≤ 69
    · refine ⟨sheet35, 89, 1, 69, by omega, by omega, entry35_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet125, 89, 70, 140, by omega, by omega, entry125_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e92 : b ≤ 92
    · refine ⟨sheet35, 89, 1, 92, by omega, by omega, entry35_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet150, 89, 93, 140, by omega, by omega, entry150_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_141 : schedule 2031 2340 9 141 235 58200000000000000 ⟨4359880000000000, 72717709999998765, 746500000000000⟩ 41583700000000000 8 sheet42 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry42_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e8 : b ≤ 8
    · refine ⟨sheet6, 90, 1, 8, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e29 : b ≤ 29
    · refine ⟨sheet63, 89, 9, 29, by omega, by omega, entry63_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e32 : b ≤ 32
    · refine ⟨sheet80, 89, 30, 32, by omega, by omega, entry80_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e97 : b ≤ 97
    · refine ⟨sheet141, 89, 33, 97, by omega, by omega, entry141_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet160, 89, 98, 235, by omega, by omega, entry160_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e48 : b ≤ 48
    · refine ⟨sheet42, 89, 1, 48, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e189 : b ≤ 189
    · refine ⟨sheet141, 89, 49, 189, by omega, by omega, entry141_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet160, 89, 190, 235, by omega, by omega, entry160_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e71 : b ≤ 71
    · refine ⟨sheet42, 89, 1, 71, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet141, 89, 72, 235, by omega, by omega, entry141_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e93 : b ≤ 93
    · refine ⟨sheet42, 89, 1, 93, by omega, by omega, entry42_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet141, 89, 94, 235, by omega, by omega, entry141_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_236 : schedule 2031 2340 9 236 355 58200000000000000 ⟨4771710000000000, 53943407499998765, 730300000000000⟩ 25850800000000000 6 sheet41 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry41_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e6 : b ≤ 6
    · refine ⟨sheet6, 90, 1, 6, by omega, by omega, entry6_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e19 : b ≤ 19
    · refine ⟨sheet56, 89, 7, 19, by omega, by omega, entry56_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e58 : b ≤ 58
    · refine ⟨sheet123, 89, 20, 58, by omega, by omega, entry123_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e71 : b ≤ 71
    · refine ⟨sheet141, 89, 59, 71, by omega, by omega, entry141_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e105 : b ≤ 105
    · refine ⟨sheet150, 89, 72, 105, by omega, by omega, entry150_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e178 : b ≤ 178
    · refine ⟨sheet160, 89, 106, 178, by omega, by omega, entry160_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet175, 89, 179, 355, by omega, by omega, entry175_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e37 : b ≤ 37
    · refine ⟨sheet41, 89, 1, 37, by omega, by omega, entry41_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e139 : b ≤ 139
    · refine ⟨sheet141, 89, 38, 139, by omega, by omega, entry141_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet175, 89, 140, 355, by omega, by omega, entry175_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e56 : b ≤ 56
    · refine ⟨sheet56, 89, 1, 56, by omega, by omega, entry56_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e203 : b ≤ 203
    · refine ⟨sheet141, 89, 57, 203, by omega, by omega, entry141_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet175, 89, 204, 355, by omega, by omega, entry175_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e75 : b ≤ 75
    · refine ⟨sheet56, 89, 1, 75, by omega, by omega, entry56_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet150, 89, 76, 355, by omega, by omega, entry150_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem proof2031_9_356 : schedule 2031 2340 9 356 490 58200000000000000 ⟨4899850000000000, 32345362499998765, 700780000000000⟩ 25938900000000000 6 sheet40 89 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, entry40_2031,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr hr' b hb hb'
  interval_cases r
  · by_cases e4 : b ≤ 4
    · refine ⟨sheet5, 90, 1, 4, by omega, by omega, entry5_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e6 : b ≤ 6
    · refine ⟨sheet19, 90, 5, 6, by omega, by omega, entry19_2031, by decide +kernel, ?_⟩
      rw [if_pos (by omega)]; decide +kernel
    by_cases e11 : b ≤ 11
    · refine ⟨sheet56, 89, 7, 11, by omega, by omega, entry56_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e13 : b ≤ 13
    · refine ⟨sheet63, 89, 12, 13, by omega, by omega, entry63_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e28 : b ≤ 28
    · refine ⟨sheet113, 89, 14, 28, by omega, by omega, entry113_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e54 : b ≤ 54
    · refine ⟨sheet140, 89, 29, 54, by omega, by omega, entry140_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e98 : b ≤ 98
    · refine ⟨sheet157, 89, 55, 98, by omega, by omega, entry157_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e165 : b ≤ 165
    · refine ⟨sheet159, 89, 99, 165, by omega, by omega, entry159_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e259 : b ≤ 259
    · refine ⟨sheet175, 89, 166, 259, by omega, by omega, entry175_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet162, 89, 260, 490, by omega, by omega, entry162_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e21 : b ≤ 21
    · refine ⟨sheet40, 89, 1, 21, by omega, by omega, entry40_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e68 : b ≤ 68
    · refine ⟨sheet123, 89, 22, 68, by omega, by omega, entry123_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e187 : b ≤ 187
    · refine ⟨sheet157, 89, 69, 187, by omega, by omega, entry157_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e464 : b ≤ 464
    · refine ⟨sheet175, 89, 188, 464, by omega, by omega, entry175_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet162, 89, 465, 490, by omega, by omega, entry162_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e32 : b ≤ 32
    · refine ⟨sheet40, 89, 1, 32, by omega, by omega, entry40_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e152 : b ≤ 152
    · refine ⟨sheet140, 89, 33, 152, by omega, by omega, entry140_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet175, 89, 153, 490, by omega, by omega, entry175_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel
  · by_cases e42 : b ≤ 42
    · refine ⟨sheet40, 89, 1, 42, by omega, by omega, entry40_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    by_cases e197 : b ≤ 197
    · refine ⟨sheet140, 89, 43, 197, by omega, by omega, entry140_2031, by decide +kernel, ?_⟩
      rw [if_neg (by omega)]; decide +kernel
    refine ⟨sheet175, 89, 198, 490, by omega, by omega, entry175_2031, by decide +kernel, ?_⟩
    rw [if_neg (by omega)]; decide +kernel

theorem projected2031_9 {u del} {M : P1.ModelAt 35193 u del} {Γ : Finset K1.K}
    {F : P1.FamilyAt 179011 M Γ} {p : Koala7000.IsolatedJet22J.Poly4} {a : ℕ}
    (hlo : 151 ≤ M.overhead) (hhi : M.overhead ≤ 3429)
    (hl : 2031 ≤ M.overhead.toNat) (hh : M.overhead.toNat ≤ 2340)
    (hp : Triad p 9 a) (ha : p.degreeOf 3 = a) (hp0 : 1 ≤ a) (ham : a ≤ 490)
    {Δ : Finset K1.K} (hs : Δ ⊆ Γ)
    (hz : ∀ γ ∈ Δ, MvPolynomial.eval (Koala7000.IsolatedJet22J.jetPoint M F γ) p = 0) :
    Δ.card ≤ 58200000000000000 := by
  by_cases b37 : a ≤ 37
  · exact schedule_count hlo hhi hl hh proof2031_9_1 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b60 : a ≤ 60
  · exact schedule_count hlo hhi hl hh proof2031_9_38 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b89 : a ≤ 89
  · exact schedule_count hlo hhi hl hh proof2031_9_61 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b140 : a ≤ 140
  · exact schedule_count hlo hhi hl hh proof2031_9_90 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b235 : a ≤ 235
  · exact schedule_count hlo hhi hl hh proof2031_9_141 hp ha hp0 (by omega) (by omega) hs hz
  by_cases b355 : a ≤ 355
  · exact schedule_count hlo hhi hl hh proof2031_9_236 hp ha hp0 (by omega) (by omega) hs hz
  · exact schedule_count hlo hhi hl hh proof2031_9_356 hp ha hp0 (by omega) (by omega) hs hz

end Koala7039.Projection.Cases
