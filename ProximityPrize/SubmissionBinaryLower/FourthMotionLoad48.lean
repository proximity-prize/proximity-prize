import ProximityPrize.SubmissionBinaryLower.FourthMotionCost48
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

theorem gate2_load {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q)
    (U:Finset I) (u1:∀i∈U,f.k i=1) (kcap : ∀ i, f.k i ≤ 3) (wfLo : 5242874 ≤ f.WF) (wfHi : f.WF ≤ 5551000)
    (L:ℕ) (Az : Finset I) (low:L≤(Az.filter fun i=>f.k i=0).card) (many : A48 ≤ Az.card) (forced : three f ⊆ Az) (joint:U ⊆ Az)
    :
    gate2Weight f U L < ∑ i : I, if i ∈ Az then 2 * Pole48.fitted (f.k i) (gate2Depth f U i) 6688 (9761) (i∈U) else 2 * gate2Miss f i := by
  have hsplit (i : I) :
      ((if i ∈ Az then 2 * Pole48.fitted (f.k i) (gate2Depth f U i) 6688 (9761) (i∈U) else 2 * gate2Miss f i : ℕ) : ℤ) =
        (if i ∈ regular f then (312 : ℤ) else 0) +
        (if i ∈ three f then (2556 : ℤ) else 0) +
        (if i ∈ Az then (9176 : ℤ) + (if f.k i = 0 then 4200 else 0) else 0) +
        (if i ∈ U then (10346:ℤ) else 0) := by
    have hk := kcap i
    have notreg (h : f.k i ≠ 2) : i ∉ regular f := fun hr => h (Finset.mem_filter.mp hr).2.1
    by_cases hj : i ∈ U
    · have hki := u1 i hj
      have nr := notreg (by omega)
      have hA:=joint hj
      simp [hA,nr,three,hki,gate2Depth,Pole48.fitted,hj]
    by_cases hA : i ∈ Az
    · interval_cases hki : f.k i
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, Pole48.fitted,hj]
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, Pole48.fitted,hj]
      · by_cases hr : i ∈ regular f <;> simp [hA, hr, three, hki, gate2Depth, Pole48.fitted,hj]
      · have nr := notreg (by decide); simp [hA, nr, three, hki, gate2Depth, Pole48.fitted,hj]
    · have n3 : i ∉ three f := fun h3 => hA (forced h3)
      by_cases hr : i ∈ regular f <;> simp [hA, hr, n3, gate2Miss,hj]
  have hsum : ((∑ i : I, if i ∈ Az then 2 * Pole48.fitted (f.k i) (gate2Depth f U i) 6688 (9761) (i∈U) else 2 * gate2Miss f i : ℕ) : ℤ) =
      312 * ((regular f).card : ℤ) + 2556 * ((three f).card : ℤ) + 9176 * (Az.card : ℤ) +
      4200 * ((Az.filter fun i => f.k i = 0).card : ℤ) + 10346*((U).card:ℤ) := by
    rw [Nat.cast_sum]
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring

  apply Int.ofNat_lt.mp
  rw [hsum]
  unfold gate2Weight A48 at *
  omega

def Gate2Certificate (u₀ u₁ : I → K) (q : ℕ) (S : Finset K) (P : K → K[X]) (Az : K → Finset I) : Prop :=
  ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q ≠ 0 ∧ Q.natDegree ≤ 21825 ∧
    E.card ≤ 2097152 * (42 * q) ∧
    (∀ j a, ((Q.coeff j).coeff a).natDegree ≤ 246334833 * q) ∧
    weightedSupportDegree Q wY ≤ 23261160000 ∧
    (∀ z ∈ S, z ∉ E → BCHKSSubstitutionVanish.triEval Q z (P z) = 0) ∧
    (∀ z ∈ S, (weightedSupportDegree Q wY : ℤ) -
      (∑ i ∈ Az z, (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) : ℤ)) +
      2 * (4588 : ℤ) * ((Az z).card - (A48 : ℤ)) ≤ 138824000)

def gateWitness (q : ℕ) : CapWitness :=
  ⟨true,647,7443547423,200,196,B6407HybridP64.A-wY-196,6606172478,(if q=1 then 7443636157 else 14887272314),0,0⟩

open B6407NativeLabelAssembly
theorem pay47 {u₀ u₁ : I → K} {q : ℕ} (hq : q=1 ∨ q=2)
    {S : Finset K} {P : K → K[X]} {Az : K → Finset I}
    (paid : Gate2Certificate u₀ u₁ q S P Az) :
    FamilyPayment u₀ u₁ q S P Az (1650000000000000000*q) := by
  obtain ⟨Q,E,qn,qd,exc,ht,wt,van,deficit⟩ := paid
  have ticket : SliceTicket u₀ u₁ q (S \ E) P Az (1649999999900000000*q) :=
    SliceTicket.lineOrder Q 4588 21825 (246334833*q) 23261160000 138824000
      (gateWitness q) (by rcases hq with rfl|rfl <;> decide +kernel) qn qd ht wt
      (fun z hz => van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz => by
        have h:= deficit z (Finset.mem_sdiff.mp hz).1
        have ha : A48≤ B6407HybridP64.A := by decide
        omega)
  refine ⟨E,1,fun _ => S \ E,fun _ => 1649999999900000000*q,fun _ => Finset.sdiff_subset,?_,fun _ => ticket,?_⟩
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩)
  · rw [Fin.sum_univ_one]; omega


end Motion48
end ProximityPrize.SubmissionBinaryLower.B6430StrongFourthGates
