import ProximityPrize.SubmissionBinaryLower.Ultra1X42Profiles6430
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHardScalarResidual6407
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432

/-!
Common large-gap capture for native labels and scalar roots. The unmarked
construction is the total-degree interpolation used in the previous native
payers, with the four depths and fit load from the Astra 4 Large analysis.
-/
namespace ProximityPrize.SubmissionBinaryLower.BUltra1X42

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6402MixedDegree B6402PrimarySystem B6402SeedCoordinates B6402ExceptionalSystem
open B6401FactorBound (G_val)
open B6407HybridP64 (linePow)
open B6407TotalDegree B6407MixedGradedShear
open P64LineOrder BCHKSSubstitutionVanish
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem model_order_cap {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) :
    f.k i ≤ 3 :=
  BinaryOrderCap.order_le_three (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)

/-- A single equation applies to every fit set in the large-gap branch,
at every seed. There are no regular or exceptional miss conditions. -/
structure Capture {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (Q : BiPoly (Polynomial K)) : Prop where
  nonzero : Q ≠ 0
  degree : Q.natDegree ≤ 5296
  seed : ∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 9147052 * q
  spatial : weightedSupportDegree Q wY ≤
    sourceWeight (f.WF - 5242874) (orderCount f.k 3) + 406 * (f.WF - (wY - 1))
  order : ∀ i, resultantOrder (depth (f.k i)) (f.k i) 406 ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)
  roots : ∀ (z : K) (P : K[X]) (Az : Finset I), P.natDegree ≤ wY →
    evalContact (evalZContact f.F z) P = 0 →
    (∀ i, i ∈ Az ↔ P.eval (BinaryIRSProfile.domain i) = (linePow u₀ u₁ q i).eval z) →
    1478981 ≤ Az.card → (∀ i, f.k i = 3 → i ∈ Az) →
    (43100 - (orderCount f.k 3 : ℤ)/3) ≤ G_val f.WF f.k Az → triEval Q z P = 0

theorem capture {u₀ u₁ : I → K} {q : ℕ} (hq : q = 1 ∨ q = 2)
    (f : Model u₀ u₁ q) (lo : 5242874 ≤ f.WF) (hi : f.WF < 5872020) (hl : 5242874 ≤ f.WF) (band : f.WF < 5872020)
    (height : mixed q f.F ≤ 42 * q)
    (profile : 425900 + 0 * orderCount f.k 3 ≤
      f.WF - 5242874 + 4 * orderCount f.k 0 + 2 * orderCount f.k 1) :
    ∃ Q, Capture f Q := by
  let H := mixed q f.F
  let T := 9130000 * q
  let W := sourceWeight (f.WF - 5242874) (orderCount f.k 3)
  let m := fun i => depth (f.k i)
  let JB := W / (wY - 1)
  have hT : H ≤ T := height.trans (Nat.mul_le_mul_right q (by decide))
  have excess := Low35.slot_surplus q H f.WF hq height lo hl band f.k (model_order_cap f) profile
  change (∑ i, Fintype.card (Seeds (m i) 406 q T)) +
      Fintype.card (TotalSlots wY (W - f.WF) 405 q (T - H) 3667) <
    Fintype.card (TotalSlots wY W 406 q T 3672) +
      ∑ i, Fintype.card (Seeds (m i - f.k i) 405 q (T - H)) at excess
  have exRows : Fintype.card (ExceptionalRows Empty 406 JB T H Empty.elim) = 0 := by
    simp only [ExceptionalRows, Fintype.card_sigma, Fintype.sum_empty]
  have exCols :
      Fintype.card (ExceptionalColumns Empty 406 JB T H Empty.elim Empty.elim) = 0 := by
    simp only [ExceptionalColumns, Fintype.card_sigma, Fintype.sum_empty]
  have surplus :
      (∑ i, Fintype.card (Seeds (m i) 406 q T)) +
        (∑ r : Empty, Fintype.card (B6402RegularSystem.Tests (m (r.elim : I))
          406 (r.elim : ℕ) 3672 (T + 406 * H))) +
        Fintype.card (ExceptionalRows Empty 406 JB T H Empty.elim) +
        Fintype.card (TotalSlots wY (W - wdeg wY f.F) 405 q (T - mixed q f.F) 3667) <
      Fintype.card (TotalSlots wY W 406 q T 3672) +
        (∑ i, Fintype.card (Seeds (m i - f.k i) 405 q (T - H))) +
        Fintype.card (ExceptionalColumns Empty 406 JB T H Empty.elim Empty.elim) := by
    rw [exRows, exCols, f.fw]
    simpa only [Finset.sum_empty, Finset.univ_eq_empty, add_zero] using excess
  obtain ⟨u, v, proper, total, primary, regular, _⟩ :=
    B6407MixedTotal.interpolate (w := wY) (W := W) (WF := f.WF)
      (s := 406) (q := q) (T := T) (H := H) (J := 3672) (JB := JB)
      (by decide) (by decide) hT (le_refl JB)
      BinaryIRSProfile.domain (linePow u₀ u₁ q) (B6407HybridP64.linePow_natDegree_le u₀ u₁ q)
      f.k m (Empty.elim : Empty → I) (Empty.elim : Empty → I) Empty.elim Empty.elim
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
      (slope_one_quartic f.F f.slope (f.degree 0) f.quartic) f.degree f.ord f.exactOrd
      Empty.elim Empty.elim Empty.elim (fun r => r.elim) (fun r => r.elim)
      (fun r => r.elim) (fun r => r.elim) surplus
  have resultDegree := B6407MixedTotal.resultant_ordinate_cap f.F (source q T u) 406 3672
    (f.degree 0) f.quartic.le total
  obtain ⟨Q, E, nonzero, degree, ecard, seed, spatial, order, root⟩ :=
    cleared_from_solution
      (w := wY) (W := W) (WF := f.WF) (s := 406) (q := q) (T := T) (H := H)
      (J := 3672) (by decide) (by decide)
      BinaryIRSProfile.domain (linePow u₀ u₁ q)
      (Empty.elim : Empty → I) (Empty.elim : Empty → I)
      ∅ 0 f.k m (fun _ => 0) Empty.elim Empty.elim Empty.elim
      (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (h rfl).elim)
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.quartic f.ord
      (fun r => r.elim) (fun r => r.elim) u v proper resultDegree primary regular
      Empty.elim (fun r => r.elim) (fun r => r.elim)
  have he : E = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa only [Fintype.card_empty, zero_mul, nonpos_iff_eq_zero] using ecard
  have hseed : T + 406 * H ≤ 9147052 * q := by
    calc
      T + 406 * H ≤ T + 406 * (42 * q) := Nat.add_le_add_left (Nat.mul_le_mul_left 406 height) _
      _ = _ := by unfold T; ring
  refine ⟨Q, ?_⟩
  constructor
  · exact nonzero
  · exact degree.trans (by decide)
  · exact fun j a => (seed j a).trans hseed
  · simpa only [Nat.mul_zero, zero_mul, Nat.add_zero] using spatial
  · intro i
    simpa only [Finset.notMem_empty, ite_false, Nat.add_zero] using order i
  · intro z P Az pd van agree many forced gap
    have load := fit_load f.WF lo hi f.k (model_order_cap f) Az many forced gap
    apply root z (by simp [he]) P Az pd van agree
    simp only [Nat.mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact load

end ProximityPrize.SubmissionBinaryLower.BUltra1X42
