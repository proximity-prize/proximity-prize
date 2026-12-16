import ProximityPrize.SubmissionBinaryLower.FourthPoleRowCost48
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExteriorGraphCapture6411
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthJointNearProof47
set_option Elab.async false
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
open B6407IntFarkas (CapWitness)
open P64LineOrder (evalXAt lineOrd)
open P64Caps.Weighted (weightedSupportDegree)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 6500

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

attribute [local irreducible] rankKerD localMoment

open Tangent47
namespace Motion48

def A48 : ℕ := 1479061

noncomputable def gate2Weight {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (U:Finset I) (L:ℕ) : ℕ :=
  9176 * A48 + 312 * (regular f).card + 4200 * L + 2556 * (three f).card + 10346 * (U).card - 1

noncomputable def gate2Depth {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (U:Finset I) (i : I) : ℕ :=
  if f.k i = 0 then 0
  else if f.k i = 1 then (if i ∈ U then 0 else 4588)
  else if f.k i = 2 then (if i ∈ regular f then 4744 else 4588)
  else 5866

noncomputable def gate2Miss {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) (i : I) : ℕ :=
  if i ∈ regular f then 156 else 0

def gate2LocalCost (q T H m k : ℕ) : ℤ :=
  (rankKerD m 2072 : ℤ) * (T + 1) - q * localMoment m 2072 -
    ((rankKerD (m - k) 2071 : ℤ) * ((T : ℤ) - H + 1) - q * localMoment (m - k) 2071)

def gate2GroupedCost (q T H : ℕ) (n₀ n₁ n₃ nᵣ nₑ M : ℕ) : ℤ :=
  (n₀ : ℤ) * gate2LocalCost q T H 0 0 +
  (n₁ : ℤ) * gate2LocalCost q T H 4588 1 +
  (nₑ : ℤ) * gate2LocalCost q T H 4588 2 +
  (nᵣ : ℤ) * gate2LocalCost q T H 4744 2 +
  (n₃ : ℤ) * gate2LocalCost q T H 5866 3 +
  (M:ℤ)*(gate2LocalCost q T H 0 1-gate2LocalCost q T H 4588 1)

theorem gate2_local_cost_grouped {u₀ u₁ : I → K} {q : ℕ}
    (f : Model u₀ u₁ q) (U : Finset I) (u1:∀i∈U,f.k i=1) (T H : ℕ) (kcap : ∀ i, f.k i ≤ 3) :
    let exc2 := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
    (∑ i : I, gate2LocalCost q T H (gate2Depth f U i) (f.k i)) =
      gate2GroupedCost q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card exc2.card (U).card := by
  dsimp only
  let s0 := Finset.univ.filter fun i : I => f.k i = 0
  let s1 := Finset.univ.filter fun i : I => f.k i = 1
  let s2e := Finset.univ.filter fun i : I => f.k i = 2 ∧ i ∉ regular f
  let s2r := regular f
  let s3 := Finset.univ.filter fun i : I => f.k i = 3
  have hpart : ∀ i : I,
      gate2LocalCost q T H (gate2Depth f U i) (f.k i) =
      (if i ∈ s0 then gate2LocalCost q T H 0 0 else 0) +
      (if i ∈ s1 then gate2LocalCost q T H 4588 1 else 0) +
      (if i ∈ s2e then gate2LocalCost q T H 4588 2 else 0) +
      (if i ∈ s2r then gate2LocalCost q T H 4744 2 else 0) +
      (if i ∈ s3 then gate2LocalCost q T H 5866 3 else 0) +
      (if i ∈ U then gate2LocalCost q T H 0 1-gate2LocalCost q T H 4588 1 else 0) := by
    intro i
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    by_cases hj : i ∈ U
    · have hki := u1 i hj
      have nr := notreg (by omega)
      simp [s0,s1,s2e,s2r,s3,hki,nr,gate2Depth,hj]
    interval_cases hki : f.k i
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
    · by_cases hr : i ∈ regular f <;> simp [s0, s1, s2e, s2r, s3, hki, hr, gate2Depth,hj]
    · have nr := notreg (by decide); simp [s0, s1, s2e, s2r, s3, hki, nr, gate2Depth,hj]
  simp only [hpart, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rfl


end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
