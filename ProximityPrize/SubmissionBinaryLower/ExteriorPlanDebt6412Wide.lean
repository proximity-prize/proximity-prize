import ProximityPrize.SubmissionBinaryLower.ExteriorPlanAffine6412Wide
import ProximityPrize.SubmissionBinaryLower.ExteriorMoments6412Wide
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open B6407GradedShear B6401ContactKerD B6402LocalMoments
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

attribute [local irreducible] rankKerD localMoment

private theorem primary_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    primaryDebt (selectedPlan12Wide tag) q H c=
      (primaryCoeff12Wide tag c).1*(q*(selectedPlan12Wide tag).seed+1)+
      (primaryCoeff12Wide tag c).2.1*H+(primaryCoeff12Wide tag c).2.2*q := by
  cases tag <;> fin_cases c <;>
    norm_num [primaryDebt,primaryCoeff12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classOrder,classPrimary,classMiss,
      local_4146_2912Wide.1, local_4146_2912Wide.2,
      local_4147_2912Wide.1, local_4147_2912Wide.2,
      local_4147_2913Wide.1, local_4147_2913Wide.2,
      local_4642_2912Wide.1, local_4642_2912Wide.2,
      local_4644_2913Wide.1, local_4644_2913Wide.2,
      local_5154_2912Wide.1, local_5154_2912Wide.2,
      local_5155_2912Wide.1, local_5155_2912Wide.2,
      local_5157_2913Wide.1, local_5157_2913Wide.2] <;>
    push_cast <;> ring

private theorem regular_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    regularDebt (selectedPlan12Wide tag) q H c=
      regularUnits12Wide tag c*(q*(selectedPlan12Wide tag).seed+((selectedPlan12Wide tag).s:ℤ)*H+1) := by
  cases tag <;> fin_cases c
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 5157 2913 1010 12395
        (q*628000000+2913*H)):ℤ)=6064040*((q:ℤ)*628000000+2913*H+1)
    rw [B6402RegularSystem.card_tests 5157 2913 1010 12395 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 5157 2913 1010 12395
        (q*628000000+2913*H)):ℤ)=6064040*((q:ℤ)*628000000+2913*H+1)
    rw [B6402RegularSystem.card_tests 5157 2913 1010 12395 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12Wide,selectedPlan12Wide,plan6412Wide,Plan.base,classPrimary,classMiss]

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
    (∑ i ∈ Finset.range 497, ((((2913:ℕ):ℤ)+3*i+1)*((1:ℕ):ℤ))) = 1818026 := by decide +kernel

private theorem tail_spec_370 :
    (∑ i ∈ Finset.range 497, ((((2913:ℕ):ℤ)+3*i+1)*(((1:ℕ):ℤ)*i+((12395+2913:ℕ):ℤ)+5*i+1))) = 30721527186 := by decide +kernel

private theorem tail_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    tailDebt (selectedPlan12Wide tag) q H c=
      tailColumns12Wide tag c*(q*(selectedPlan12Wide tag).seed+1)+tailSpectral12Wide tag c*H := by
  cases tag <;> fin_cases c
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · change tailBill 2913 (12395+2913) (q*628000000) H 497 1 = 1818026*((q:ℤ)*628000000+1)+30721527186*H
    rw [tailBill_linear, tail_col_370, tail_spec_370]
    push_cast; ring
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]
  · change tailBill 2913 (12395+2913) (q*628000000) H 497 1 = 1818026*((q:ℤ)*628000000+1)+30721527186*H
    rw [tailBill_linear, tail_col_370, tail_spec_370]
    push_cast; ring
  · simp [tailDebt,tailColumns12Wide,tailSpectral12Wide,plan6412Wide,tailBill]

theorem debt_formula_eq6412Wide (tag : Bool) (q H : ℕ) (n : Fin 6→ℕ) :
    classDebt (selectedPlan12Wide tag) q H n=debtFormula12Wide tag q H (fun c => n c) := by
  unfold classDebt debtFormula12Wide
  apply Finset.sum_congr rfl
  intro c _
  rw [primary_eq,regular_eq,tail_eq]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
