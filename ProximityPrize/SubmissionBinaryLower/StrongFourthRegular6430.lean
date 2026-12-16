import ProximityPrize.SubmissionBinaryLower.StrongFourthRegularCapture6430
import ProximityPrize.SubmissionBinaryLower.StrongFourthRegularSurplus6430
import ProximityPrize.SubmissionBinaryLower.StrongFourthRegularDef6430

/-!
# 64.39 quartic gate 2 (`Regular37`)
Adapted from the 64.37 proof for `A = 1479782`.
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val)
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402ExceptionalSystem B6402LocalMoments
open B6407TotalDegree B6407MixedGradedShear B6407GradedShear
open B6407HomogeneousShear (cut)
open B6407MixedTotal (regular three interpolate regular_capture_cleared)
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

namespace Regular37

theorem gate2_either_cert_or_plane {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5604300)
    (height : mixed q f.F ≤ 41 * q) (kcap : ∀ i, f.k i ≤ 3)
    (h3 : count f.k 3 ≤ f.WF - 5242874)
    (pCap : count f.k 0 + count f.k 1 ≤ 262000)
    (evCap : (Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f).card +
      3 * (three f).card ≤ 146933)
    (vCap : (three f).card ≤ 48977)
    (S : Finset K) (P : K → K[X]) (Az : K → Finset I)
    (deg : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (van : ∀ z ∈ S, evalContact (evalZContact f.F z) (P z) = 0)
    (many : ∀ z ∈ S, 1479782 ≤ (Az z).card)
    (agree : ∀ z ∈ S, ∀ i, i ∈ Az z ↔ (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (forced : ∀ z ∈ S, three f ⊆ Az z)
    (gapLo : ∀ z ∈ S, 0 ≤ G_val f.WF f.k (Az z))
    (gapHi : ∀ z ∈ S, G_val f.WF f.k (Az z) ≤ 60000) :
    Gate2Certificate u₀ u₁ q S P Az ∨
      (1000 * (f.WF - 5242874) + 1351 * (count f.k 0 + count f.k 1) ≤ 299746756 + 1054 * count f.k 3) := by
  let exc2 := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  have h3eq : (three f).card = count f.k 3 := rfl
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
  by_cases hpass : Gate2Pass q (f.WF - 5242874 : ℕ) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card
  · left
    let H := mixed q f.F
    let T := 750000000 * q
    let W := gate2Weight f
    have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
    let R := ↥(regular f)
    have hRcard : Fintype.card R = (regular f).card := Fintype.card_coe _
    have hRdepth (r : R) : gate2Depth f r.val = 3080 := by
      have hr := (Finset.mem_filter.mp r.property).2.1
      simp [gate2Depth, hr, r.property]
    have hd (i : I) : gate2Depth f i ≤ 4008 := by unfold gate2Depth; split_ifs <;> omega
    have hWint : (W : ℤ) =
        6000 * 1479782 - 1 + 160 * ((regular f).card : ℤ) +
        8 * (245046 - ((f.WF - 5242874 : ℕ) : ℤ)) + 2016 * (count f.k 3 : ℤ) := by
      dsimp only [W, gate2Weight]
      rw [h3eq]
      omega
    have hEvCap' : exc2.card + 3 * count f.k 3 ≤ 146933 := by rw [← h3eq]; exact evCap
    have hsurp :
        (∑ i, Fintype.card (Seeds (gate2Depth f i) 750 q T)) +
          (∑ r : R, Fintype.card (B6402RegularSystem.Tests (gate2Depth f r.val) 750 80 8719 (T + 750 * H))) +
          Fintype.card (TotalSlots wY (W - wdeg wY f.F) 749 q (T - H) 8714) <
        Fintype.card (TotalSlots wY W 750 q T 8719) +
          ∑ i, Fintype.card (Seeds (gate2Depth f i - f.k i) 749 q (T - H)) := by
      rw [f.fw]
      exact gate2_surplus_pure hq (gate2Depth f) f.k Subtype.val hRcard hRdepth hd
        (gate2_local_cost_grouped f T H kcap) wfLo wfHi height pCap hEvCap' hpart hWint hpass
    obtain ⟨Q, E, qn, qd, exc, zcap, wt, ord, roots⟩ := generic_regular_capture_cleared_6430
      (w := wY) (W := W) (WF := f.WF) (s := 750) (q := q) (T := T) (H := H) (J := 8719)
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
    have hSeed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 750079500 * q := by
      intro j a
      have : T + 750 * H ≤ 750079500 * q := by dsimp only [T, H]; omega
      exact (zcap j a).trans this
    have hWmax : weightedSupportDegree Q wY ≤ 13000000000 := by
      dsimp only [W, gate2Weight] at wt
      rw [show wY - 1 = 1048574 by decide] at wt
      exact gate2_wmax_aux f.WF (regular f).card (three f).card (weightedSupportDegree Q wY) wfLo wfHi vCap wt
    have hRoot : ∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0 := by
      intro z hz he
      exact roots z he (P z) (Az z) (deg z hz) (van z hz)
        (fun i => by rw [eval_linePow]; exact agree z hz i)
        (gate2_load f kcap wfLo wfHi (Az z) (many z hz) (forced z hz) (gapLo z hz))
    have hDef : ∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
        (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
        2 * (3012 : ℤ) * ((Az z).card - (1479782 : ℤ)) ≤ 44520000 :=
      fun z hz => gate2_def_aux f wfLo wfHi kcap Q wt ord (Az z) (forced z hz) (gapHi z hz)
    exact ⟨Q, E, qn, qd, hEcard, hSeed, hWmax, hRoot, hDef⟩
  · right
    exact gate2_failure_bounds q hq (f.WF - 5242874) (count f.k 0) (count f.k 1) (count f.k 3) exc2.card h3 hpass

end Regular37

end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
