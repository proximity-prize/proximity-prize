import ProximityPrize.SubmissionBinaryLower.StrongFourthRegularCapture6430
import ProximityPrize.SubmissionBinaryLower.Gate2Fourth6439Defs
import ProximityPrize.SubmissionBinaryLower.Gate2Fourth6439Surplus

namespace ProximityPrize.SubmissionBinaryLower.B6439Gate2Fourth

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
open B6430StrongFourthGates.Regular37 (generic_regular_capture_cleared_6430 charge_gap_identity)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem gate2_def_aux {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5604300) (kcap : ∀ i, f.k i ≤ 3)
    (Q : BiPoly (Polynomial K))
    (wt : weightedSupportDegree Q wY + 160 * (regular f).card ≤
      gate2Weight f + 950 * (f.WF - (wY - 1)))
    (ord : ∀ i, resultantOrder (gate2Depth f i) (f.k i) 950 ≤
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) +
        if i ∈ regular f then 160 else 0)
    (Az : Finset I) (forced : three f ⊆ Az) (gapHi : G_val f.WF f.k Az ≤ 60000) :
    (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (2812 : ℤ) * ((Az.card : ℤ) - (1479782 : ℤ)) ≤ 57000000 := by
  have hsite (i : I) :
      (5624 : ℤ) + 942 * B6402ResidualGap.charge (f.k i) +
        (if i ∈ three f then (2016 : ℤ) else 0) ≤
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
  have hcg := charge_gap_identity f kcap Az
  rw [← hcg] at gapHi
  have hfl : wY - 1 ≤ f.WF := f.lower
  have hWint : (gate2Weight f : ℤ) =
      5600 * 1479782 - 1 + 160 * ((regular f).card : ℤ) +
      8 * (245046 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2016 * ((three f).card : ℤ) := by
    unfold gate2Weight; omega
  have hintW : (weightedSupportDegree Q wY : ℤ) + 160 * ((regular f).card : ℤ) ≤
      (5600 * 1479782 - 1 + 160 * ((regular f).card : ℤ) +
        8 * (245046 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2016 * ((three f).card : ℤ)) +
      950 * ((f.WF : ℤ) - 1048574) := by
    have := Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub hfl] at this
    rw [hWint, show ((wY - 1 : ℕ) : ℤ) = 1048574 by decide] at this
    linarith only [this]
  have hwfZ : ((f.WF - 5242874 : ℕ) : ℤ) = (f.WF : ℤ) - 5242874 := by omega
  rw [hwfZ] at hintW
  push_cast at hsumL ⊢
  linarith only [hsumL, hintW, gapHi]

theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5604300)
    (height : B6402MixedDegree.mixed q f.F ≤ 41 * q) (kcap : ∀ i, f.k i ≤ 3)
    (h3 : count f.k 3 ≤ f.WF - 5242874)
    (pCap : count f.k 0 + count f.k 1 ≤ 262000)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 146933)
    (vCap : (three f).card ≤ 48977)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, 1479782 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i : I, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gapLo : ∀ z ∈ S, 0 ≤ G_val f.WF f.k (Az z))
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      1000 * (f.WF - 5242874) + 1337 * (count f.k 0 + count f.k 1) ≤ 296116936 + 1183 * count f.k 3 := by
  let T := 750000000 * q
  let H := mixed q f.F
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  let exc2 := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let R := { i : I // i ∈ regular f }
  have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe (regular f)
  have hRdepth (r : R) : gate2Depth f r.val = 2880 := by
    have hr := r.property
    have hk : f.k r.val = 2 := (Finset.mem_filter.mp hr).2.1
    simp [gate2Depth, hk, hr]
  have hd (i : I) : gate2Depth f i ≤ 3808 := by
    have hk := kcap i
    interval_cases h : f.k i <;> simp [gate2Depth, h]
    split_ifs <;> omega
  have hpart : count f.k 0 + count f.k 1 + count f.k 3 + (regular f).card + exc2.card = 2097152 := by
    have hp : ∀ i : I,
        (if f.k i = 0 then 1 else 0) + (if f.k i = 1 then 1 else 0) +
        (if f.k i = 3 then 1 else 0) + (if i ∈ regular f then 1 else 0) +
        (if f.k i = 2 ∧ i ∉ regular f then 1 else 0) = 1 := by
      intro i
      have hk := kcap i
      have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
      interval_cases hki : f.k i
      · simp [notreg (by decide)]
      · simp [notreg (by decide)]
      · by_cases hr : i ∈ regular f <;> simp [hr]
      · simp [notreg (by decide)]
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i (_ : i ∈ Finset.univ) => hp i)
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, BinaryLargeGap.index_card] at hs
    have hreg : (Finset.univ.filter fun i : I => i ∈ regular f) = regular f := by ext i; simp
    rw [hreg] at hs
    exact hs
  have hWint : (gate2Weight f : ℤ) =
      5600 * 1479782 - 1 + 160 * ((regular f).card : ℤ) +
      8 * (245046 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2016 * (count f.k 3 : ℤ) := by
    have h3eq : (three f).card = count f.k 3 := by unfold three count; rfl
    unfold gate2Weight
    rw [h3eq]
    omega
  by_cases hpass : Gate2Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
  · left
    have h3eq : (three f).card = count f.k 3 := by unfold three count; rfl
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 146933 := by rw [← h3eq]; exact evCap
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 950 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 950 80 8159 (T + 950 * H))) +
          Fintype.card (TotalSlots wY (gate2Weight f - wdeg wY f.F) 949 q (T - H) 8154) <
        Fintype.card (TotalSlots wY (gate2Weight f) 950 q T 8159) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 949 q (T - H)) := by
      rw [f.fw]
      exact gate2_surplus_pure hq (gate2Depth f) f.k Subtype.val hRcard hRdepth hd
        (gate2_local_cost_grouped f T H kcap) wfLo wfHi height pCap hEvCap' hpart hWint hpass
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := generic_regular_capture_cleared_6430
      (w := wY) (W := gate2Weight f) (WF := f.WF) (s := 950) (q := q) (T := T) (H := H) (J := 8159)
      (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (B6407HybridP64.linePow_natDegree_le u₀ u₁ q) f.k (gate2Depth f) (gate2Miss f)
      (Subtype.val : R → I) (fun _ => 80) (regular f) 80
      (fun i hi => ⟨⟨i, hi⟩, rfl, rfl⟩)
      (fun i hi => by
        by_cases hr : i ∈ regular f
        · exact ⟨⟨i, hr⟩, rfl, by simp [gate2Miss, hr]⟩
        · exact (hi (by simp [gate2Miss, hr])).elim)
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
      (fun r => (Finset.mem_filter.mp r.property).2.1)
      (fun r => (Finset.mem_filter.mp r.property).2.2) hsurp
    have hEcard : E.card ≤ 2097152 * (41 * q) := by
      have hRle : Fintype.card R ≤ 2097152 := by
        rw [hRcard]; exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
      exact exc.trans (Nat.mul_le_mul hRle height)
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750038950 * q := by
      intro j a
      have : T + 950 * H ≤ 750038950 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 13000000000 := by
      dsimp only [gate2Weight] at wt
      rw [show wY - 1 = 1048574 by decide] at wt
      exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap wt
    have hRoot : ∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      exact roots z he (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i)
        (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (2812 : ℤ) * ((Az z).card - (1479782 : ℤ)) ≤ 57000000 :=
      fun z hz => gate2_def_aux f wfLo wfHi kcap Q wt ord (Az z) (forced z hz) (gapHi z hz)
    exact ⟨Q, E, qn, qd, hEcard, hSeed, hWmax, hRoot, hDef⟩
  · right
    exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 hpass

end ProximityPrize.SubmissionBinaryLower.B6439Gate2Fourth
