import ProximityPrize.SubmissionBinaryLower.ExteriorWitnessRows6411
import ProximityPrize.SubmissionBinaryLower.ExteriorFamilyPayment6411
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401FactorBound B6402HardFactor B6407Table4Common B6407NativeLabelAssembly
open B6407NativePlace B6407ZeroMiddleHybrid B6407GradedShear B6407MixedTotal
open B6401QuotInterp B6401ContactKerD
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem exterior_alphabet_to_model6411 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤88841) :
    (ex1 f).card+2*(ex2 f).card+6*(three f).card≤88841 := by
  have h1 : (ex1 f).card=finiteOnes d.D := by
    have b : B6407BetaMarked.finiteOnes f=ex1 f := by simp only [B6407BetaMarked.finiteOnes,ex1,ite_true]
    exact (congrArg Finset.card (b.symm.trans (native_representative_marker_sites d).1.symm))
  have h2 : (ex2 f).card=exceptional d.D := by
    have c4 := (class_counts f cap).2.2.2.2.1
    have eqEx := B6407H16Total.exceptional_eq_native d
    have e2eq : ex2 f=classSites f 4 := by
      unfold ex2 classSites
      apply Finset.filter_congr
      intro i _
      have hk := cap i
      interval_cases h : f.k i <;> by_cases e : B6407LabelFibre.exceptional f i <;>
        simp [pointClass,h,e]
    rw [e2eq]
    exact c4.trans eqEx
  have h3 : (three f).card=d.D.n3 := by
    change B6407GateOrdinary.count f.k 3=d.D.n3
    exact (B6407GateOrdinary.same_counts d cap).2.2.2.symm
  rw [h1,h2,h3]
  exact alphabet

theorem exterior_hi_gap_bound6411 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z z₀ : K} {P P₀ : K[X]} {Az Az₀ : Finset I}
    (d : NativeAt f z P Az) (d₀ : NativeAt f z₀ P₀ Az₀)
    (cap : ∀ i, f.k i ≤ 3) (hhi : 11500 < G_val f.WF f.k Az₀) :
    (5506159 : ℚ) ≤ (d.D.W_F : ℚ) + 4 * d.D.n0 + 2 * d.D.n1 := by
  have hg : G_val d₀.D.W_F d₀.D.k d₀.D.Az = G_val f.WF f.k Az₀ := by
    rw [d₀.weight, d₀.orders, d₀.fitSet]
  rw [← hg, gap_native] at hhi
  have hcard : 1482028 ≤ d₀.D.a0 + d₀.D.a1 + d₀.D.a2 + d₀.D.a3 := by
    rw [d₀.D.a_sum_eq_card]; exact d₀.D.hAz_card
  have hle := d₀.D.a_le_n
  have hw : d₀.D.W_F = d.D.W_F := d₀.weight.trans d.weight.symm
  have hn0 : d₀.D.n0 = d.D.n0 :=
    (B6407GateOrdinary.same_counts d₀ cap).1.trans (B6407GateOrdinary.same_counts d cap).1.symm
  have hn1 : d₀.D.n1 = d.D.n1 :=
    (B6407GateOrdinary.same_counts d₀ cap).2.1.trans (B6407GateOrdinary.same_counts d cap).2.1.symm
  have hZ : (5506159 : ℤ) ≤ (d.D.W_F : ℤ) + 4 * d.D.n0 + 2 * d.D.n1 := by omega
  exact_mod_cast hZ

#print axioms exterior_hi_gap_bound6411
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle.FinalFive
