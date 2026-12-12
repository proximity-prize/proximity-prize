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
      local_6088_3599.1, local_6088_3599.2, local_6089_3599.1, local_6089_3599.2, local_6090_3599.1, local_6090_3599.2, local_6090_3600.1, local_6090_3600.2, local_6388_3599.1, local_6388_3599.2, local_6390_3600.1, local_6390_3600.2, local_7467_3599.1, local_7467_3599.2, local_7468_3599.1, local_7468_3599.2, local_7470_3600.1, local_7470_3600.2] <;>
    push_cast <;> ring

private theorem regular_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    regularDebt (selectedPlan12 tag) q H c=
      regularUnits12 tag c*(q*(selectedPlan12 tag).seed+((selectedPlan12 tag).s:ℤ)*H+1) := by
  cases tag <;> fin_cases c
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 7470 3600 1380 18070
        (q*620000000+3600*H)):ℤ)=11191800*((q:ℤ)*620000000+3600*H+1)
    rw [B6402RegularSystem.card_tests 7470 3600 1380 18070 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 7470 3600 1380 18070
        (q*620000000+3600*H)):ℤ)=11191800*((q:ℤ)*620000000+3600*H+1)
    rw [B6402RegularSystem.card_tests 7470 3600 1380 18070 _ (by decide) (by decide)]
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

private theorem tail_col_300 :
    (∑ i ∈ Finset.range 300, ((((3600:ℕ):ℤ)+3*i+1)*((1:ℕ):ℤ))) = 1214850 := by decide +kernel

private theorem tail_spec_300 :
    (∑ i ∈ Finset.range 300, ((((3600:ℕ):ℤ)+3*i+1)*(((1:ℕ):ℤ)*i+((18070+3600:ℕ):ℤ)+5*i+1))) = 27457234350 := by decide +kernel

private theorem tail_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    tailDebt (selectedPlan12 tag) q H c=
      tailColumns12 tag c*(q*(selectedPlan12 tag).seed+1)+tailSpectral12 tag c*H := by
  cases tag <;> fin_cases c
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · change tailBill 3600 (18070+3600) (q*620000000) H 300 1 = 1214850*((q:ℤ)*620000000+1)+27457234350*H
    rw [tailBill_linear, tail_col_300, tail_spec_300]
    push_cast; ring
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · change tailBill 3600 (18070+3600) (q*620000000) H 300 1 = 1214850*((q:ℤ)*620000000+1)+27457234350*H
    rw [tailBill_linear, tail_col_300, tail_spec_300]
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
