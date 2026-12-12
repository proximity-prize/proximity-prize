import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRowsJoint6412
import ProximityPrize.SubmissionBinaryLower.BetaKernelFlatWronskianRowsNative6412
import ProximityPrize.SubmissionBinaryLower.OrdinaryFamilyTickets6407
import ProximityPrize.SubmissionBinaryLower.GateOrdinarySmallBudget6407
import ProximityPrize.SubmissionBinaryLower.H16Total6410
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open Polynomial B6401Params B6401ContactKerD B6402HardFactor B6407NativeLabelAssembly B6407NativePlace B6407Table4Common
open B6407GateOrdinary (count same_counts)
open B6401FactorBound (G_val)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def NativeScope6412 (D : KerD45Data) : Prop :=
 (D.W_F≤5542191 ∧ D.W_F≤5518542+2*D.n3 ∧
  ¬B6410H16Total.EncodedPass D.W_F D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D)) ∨
 (5405001≤D.W_F ∧ D.W_F≤5533652 ∧
  5513944-(D.W_F:ℤ)≤4*(D.n0:ℤ)+2*D.n1-2*D.n3 ∧
  ¬B6412JointH16Total.EncodedPass D.W_F D.n0 D.n1 D.n3 (B6407H16Total.nativeExceptional D))

def ResidueContext6412 (x : ℕ→ℚ) : Prop :=
 (0≤x 1 ∧ x 2≤5542191 ∧ x 2≤5518542+2*x 6 ∧
  flatWronskianNative6412.PriceFailure x ∧ flatWronskianNative6412.FlatPriceFailure x) ∨
 (3*x 1+4*x 3≤1048575 ∧ 5513944-x 2≤4*x 4+2*x 5-2*x 6 ∧
  x 2≤5533652 ∧ 5405001≤x 2 ∧ flatWronskianJoint6412.PriceFailure x)
private theorem context_fit {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) :
    3*1481466+1048574+G_val f.WF f.k Az-(f.WF:ℤ)≤4*(count f.k 0:ℤ)+2*(count f.k 1:ℤ)-2*(count f.k 3:ℤ) := by
  obtain ⟨c0,c1,_,c3⟩ := same_counts d cap
  have a := d.D.a_sum_eq_card
  have n := d.D.hAz_card
  have paid3 := B6407GateOrdinary.forced_a3 d cap
  have g := gap_native d.D
  rw [d.weight,d.orders,d.fitSet] at g
  obtain ⟨a0,a1,_,_⟩ := d.D.a_le_n
  rw [c0] at a0; rw [c1] at a1; rw [c3] at paid3
  push_cast at g; change 1481466≤d.D.Az.card at n; omega


theorem residue_scope_of_band6412 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q} {z : K} {P : K[X]} {Az : Finset I}
    (d : NativeAt f z P Az) (cap : ∀ i,f.k i≤3) (lo : 5405001≤f.WF) (hi : f.WF≤5533652)
    (gap : 20972≤G_val f.WF f.k Az)
    (no : ¬B6412JointH16Total.EncodedPass d.D.W_F d.D.n0 d.D.n1 d.D.n3 (B6407H16Total.nativeExceptional d.D)) :
    NativeScope6412 d.D := by
  have fit := context_fit d cap
  obtain ⟨c0,c1,c2,c3⟩ := same_counts d cap
  refine Or.inr ⟨d.weight ▸ lo,d.weight ▸ hi,?_,no⟩
  rw [d.weight,c0,c1,c3]
  omega

theorem residue_context_of_scope6412 (D : KerD45Data) (x : ℕ→ℚ)
    (wf : x 2=(D.W_F:ℤ)) (a : x 4=(D.n0:ℤ)) (b : x 5=(D.n1:ℤ)) (c : x 6=(D.n3:ℤ))
    (e : x 7=(B6407H16Total.nativeExceptional D:ℤ))
    (w0 : 0≤x 1) (gate : 3*x 1+4*x 3≤1048575) (sc : NativeScope6412 D) : ResidueContext6412 x := by
  rcases sc with ⟨hi,hc,no⟩|⟨lo,hi,fit,no⟩
  · refine Or.inl ⟨w0,?_,?_,flatWronskianNative6412.price_failure_extended wf a b c e (fun h=>no (Or.inl h)),
      flatWronskianNative6412.flat_price_failure wf a b c e (fun h=>no (Or.inr h))⟩
    · rw [wf]; exact_mod_cast hi
    · rw [wf,c]; exact_mod_cast hc
  · refine Or.inr ⟨gate,?_,?_,?_,flatWronskianJoint6412.price_failure_extended wf a b c e no⟩
    · rw [wf,a,b,c]; exact_mod_cast fit
    · rw [wf]; exact_mod_cast hi
    · rw [wf]; exact_mod_cast lo
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
