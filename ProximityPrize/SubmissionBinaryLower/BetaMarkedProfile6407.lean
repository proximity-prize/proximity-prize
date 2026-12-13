import ProximityPrize.SubmissionBinaryLower.NativeLabelPayments6407
import ProximityPrize.SubmissionBinaryLower.H16TotalProfiles6407
import ProximityPrize.SubmissionBinaryLower.MixedGradedCleared6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6402HardFactor B6407NativeLabelAssembly
open B6407MixedTotal (regular three)
open B6407LabelFibre (exceptional)
open B6407MixedGradedShear (resultantOrder)
open B6401FactorBound (G_val)
open B6407GateOrdinary (fit_counts_sum forced_a3)
open scoped Classical BigOperators
set_option autoImplicit false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def finiteOnes {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (marks : Bool := true) : Finset I :=
  if marks then Finset.univ.filter (fun i => f.k i=1 ∧ exceptional f i) else ∅

theorem finiteOnes_spec {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {marks : Bool}
    {i : I} (hit : i∈finiteOnes f marks) : f.k i=1 ∧ exceptional f i := by
  unfold finiteOnes at hit
  split_ifs at hit
  · exact (Finset.mem_filter.mp hit).2
  · simp at hit

theorem all_three_fits {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) :
    three f⊆Az := by
  intro i hi
  rw [←d.fitSet]
  exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)

theorem charge_identity {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) :
    G_val f.WF f.k Az=(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1)) := by
  have gp : G_val f.WF f.k Az=G_val d.D.W_F d.D.k d.D.Az := by rw [d.weight,d.orders,d.fitSet]
  rw [gp,gap_native]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,←Nat.cast_sum]
  have s := fit_counts_sum d cap id
  have a := d.D.a_sum_eq_card
  rw [d.fitSet] at a
  simp only [id_eq,zero_mul,zero_add,one_mul] at s
  rw [s,d.weight]
  push_cast
  have h3 := forced_a3 d cap
  omega

end ProximityPrize.SubmissionBinaryLower.B6407BetaMarked
