import ProximityPrize.SubmissionBinaryLower.StrongFourthGatesDefs6430

/-!
# 64.39 quartic gate 2 (`Gates6439`) deficit helper
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Gates6439

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three)
open B6407GateOrdinary (count)
open B6407HybridP64 (linePow eval_linePow)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem gate2_def_aux {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5600000) (kcap : ∀ i, f.k i ≤ 3)
    (Q : BiPoly (Polynomial K))
    (wt : weightedSupportDegree Q wY + 2 * 74 * (regular f).card ≤
      gate2Weight f + 1892 * (f.WF - (wY - 1)))
    (ord : ∀ i, resultantOrder (gate2Depth f i) (f.k i) 1892 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
        if i ∈ regular f then 2 * 74 else 0)
    (Az : Finset I) (forced : three f ⊆ Az) (gapHi : G_val f.WF f.k Az ≤ 60000) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (4960 : ℤ) * ((Az.card : ℤ) - (A6430 : ℤ)) ≤ 75120000 := by
  have hsite (i : I) :
      (9920 : ℤ) + 1252 * B6402ResidualGap.charge (f.k i) +
        (if i ∈ three f then (2608 : ℤ) else 0) ≤
        lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) := by
    have o := ord i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder gate2Depth at o
    unfold B6402ResidualGap.charge
    rw [min_eq_left hk]
    interval_cases h : f.k i
    · have nr := notreg (by decide); simp [h, nr, three] at o ⊢; omega
    · have nr := notreg (by decide); simp [h, nr, three] at o ⊢; omega
    · by_cases hr : i ∈ regular f <;> simp [h, hr, three] at o ⊢ <;> omega
    · have nr := notreg (by decide); simp [h, nr, three] at o ⊢; omega
  have hsumL := Finset.sum_le_sum (fun i (_ : i ∈ Az) => hsite i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr forced,
    Finset.sum_const, Finset.sum_const, ← Finset.mul_sum] at hsumL
  simp only [nsmul_eq_mul] at hsumL
  have hcg := Regular37.charge_gap_identity f kcap Az
  rw [← hcg] at gapHi
  have hfl : wY - 1 ≤ f.WF := f.lower
  have hWint : (gate2Weight f : ℤ) =
      8000 * A6430 - 1 + 148 * ((regular f).card : ℤ) +
      640 * (245046 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2608 * ((three f).card : ℤ) := by
    unfold gate2Weight A6430
    omega
  have hintW : (weightedSupportDegree Q wY : ℤ) + 148 * ((regular f).card : ℤ) ≤
      (8000 * A6430 - 1 + 148 * ((regular f).card : ℤ) +
        640 * (245046 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2608 * ((three f).card : ℤ)) +
      1892 * ((f.WF : ℤ) - 1048574) := by
    have := Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw [hWint, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
    linarith only [this]
  have hwfZ : ((f.WF - 5242874 : ℕ) : ℤ) = (f.WF : ℤ) - 5242874 := by omega
  rw [hwfZ] at hintW
  push_cast at hsumL ⊢
  dsimp only [A6430] at hsumL hintW ⊢
  simp only [Nat.cast_ofNat] at hsumL hintW gapHi ⊢
  linarith only [hsumL, hintW, gapHi]

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates.Gates6439
