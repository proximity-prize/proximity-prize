import ProximityPrize.SubmissionBinaryLower.ExteriorPlanAffine6412
import ProximityPrize.SubmissionBinaryLower.ExteriorMoments6412
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open B6407GradedShear B6401ContactKerD B6402LocalMoments
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

attribute [local irreducible] rankKerD localMoment

private theorem primary_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    primaryDebt (selectedPlan12 tag) q H c=
      (primaryCoeff12 tag c).1*(q*(selectedPlan12 tag).seed+1)+
      (primaryCoeff12 tag c).2.1*H+(primaryCoeff12 tag c).2.2*q := by
  cases tag <;> fin_cases c <;>
    norm_num [primaryDebt,primaryCoeff12,selectedPlan12,plan6412,Plan.base,classOrder,classPrimary,classMiss,
      local_5709_3699.1, local_5709_3699.2, local_5710_3699.1, local_5710_3699.2, local_5710_3700.1, local_5710_3700.2, local_6078_3699.1, local_6078_3699.2, local_6080_3700.1, local_6080_3700.2, local_7147_3699.1, local_7147_3699.2, local_7148_3699.1, local_7148_3699.2, local_7150_3700.1, local_7150_3700.2] <;>
    push_cast <;> ring

private theorem regular_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    regularDebt (selectedPlan12 tag) q H c=
      regularUnits12 tag c*(q*(selectedPlan12 tag).seed+((selectedPlan12 tag).s:ℤ)*H+1) := by
  cases tag <;> fin_cases c
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 7150 3700 1440 16980
        (q*640000000+3700*H)):ℤ)=11260800*((q:ℤ)*640000000+3700*H+1)
    rw [B6402RegularSystem.card_tests 7150 3700 1440 16980 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 7150 3700 1440 16980
        (q*640000000+3700*H)):ℤ)=11260800*((q:ℤ)*640000000+3700*H+1)
    rw [B6402RegularSystem.card_tests 7150 3700 1440 16980 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]

private theorem tailBill_linear (s J T H depth d : ℕ) :
    tailBill s J T H depth d =
      (∑ i ∈ Finset.range depth, (((s:ℤ)+3*i+1)*d)) * ((T:ℤ)+1) +
      (∑ i ∈ Finset.range depth, (((s:ℤ)+3*i+1)*(d*i+J+5*i+1))) * (H:ℤ) := by
  unfold tailBill
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem tail_col_370 :
    (∑ i ∈ Finset.range 370, ((((3700:ℕ):ℤ)+3*i+1)*((1:ℕ):ℤ))) = 1574165 := by decide +kernel

private theorem tail_spec_370 :
    (∑ i ∈ Finset.range 370, ((((3700:ℕ):ℤ)+3*i+1)*(((1:ℕ):ℤ)*i+((16980+3700:ℕ):ℤ)+5*i+1))) = 34373885965 := by decide +kernel

private theorem tail_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    tailDebt (selectedPlan12 tag) q H c=
      tailColumns12 tag c*(q*(selectedPlan12 tag).seed+1)+tailSpectral12 tag c*H := by
  cases tag <;> fin_cases c
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · change tailBill 3700 (16980+3700) (q*640000000) H 370 1 = 1574165*((q:ℤ)*640000000+1)+34373885965*H
    rw [tailBill_linear, tail_col_370, tail_spec_370]
    push_cast; ring
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · change tailBill 3700 (16980+3700) (q*640000000) H 370 1 = 1574165*((q:ℤ)*640000000+1)+34373885965*H
    rw [tailBill_linear, tail_col_370, tail_spec_370]
    push_cast; ring
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]

theorem debt_formula_eq6412 (tag : Bool) (q H : ℕ) (n : Fin 6→ℕ) :
    classDebt (selectedPlan12 tag) q H n=debtFormula12 tag q H (fun c => n c) := by
  unfold classDebt debtFormula12
  apply Finset.sum_congr rfl
  intro c _
  rw [primary_eq,regular_eq,tail_eq]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
