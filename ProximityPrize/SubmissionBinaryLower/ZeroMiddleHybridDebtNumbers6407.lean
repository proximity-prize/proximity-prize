import ProximityPrize.SubmissionBinaryLower.ZeroMiddleHybridAffine6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid

open B6407GradedShear B6401ContactKerD B6402LocalMoments
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

attribute [local irreducible] rankKerD localMoment

private theorem primary_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    primaryDebt (selectedPlan tag) q H c=
      (primaryCoeff tag c).1*(q*(selectedPlan tag).seed+1)+
      (primaryCoeff tag c).2.1*H+(primaryCoeff tag c).2.2*q := by
  cases tag <;> fin_cases c <;>
    norm_num [primaryDebt,primaryCoeff,selectedPlan,plan13,plan16,Plan.base,classOrder,classPrimary,
      local_8298_4399.1, local_8298_4399.2, local_8299_4399.1, local_8299_4399.2,
      local_8300_4399.1, local_8300_4399.2, local_8300_4400.1, local_8300_4400.2,
      local_9997_4399.1, local_9997_4399.2, local_9998_4399.1, local_9998_4399.2,
      local_10000_4400.1, local_10000_4400.2,
      local_5808_3079.1, local_5808_3079.2, local_5809_3079.1, local_5809_3079.2,
      local_5810_3079.1, local_5810_3079.2, local_5810_3080.1, local_5810_3080.2,
      local_6997_3079.1, local_6997_3079.2, local_6998_3079.1, local_6998_3079.2,
      local_7000_3080.1, local_7000_3080.2] <;>
    push_cast <;> ring

private theorem regular_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    regularDebt (selectedPlan tag) q H c=
      regularUnits tag c*(q*(selectedPlan tag).seed+((selectedPlan tag).s:ℤ)*H+1) := by
  cases tag <;> fin_cases c
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 10000 4400 1700 24564
        (q*1500000000+4400*H)):ℤ)=18128800*((q:ℤ)*1500000000+4400*H+1)
    rw [B6402RegularSystem.card_tests 10000 4400 1700 24564 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 7000 3080 1190 17195
        (q*850000000+3080*H)):ℤ)=8883350*((q:ℤ)*850000000+3080*H+1)
    rw [B6402RegularSystem.card_tests 7000 3080 1190 17195 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]

private theorem tail_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    tailDebt (selectedPlan tag) q H c=
      tailColumns tag c*(q*(selectedPlan tag).seed+1)+tailSpectral tag c*H := by
  cases tag <;> fin_cases c <;>
    simp [tailDebt,tailColumns,tailSpectral,selectedPlan,plan13,plan16,tailBill]

theorem debt_formula_eq (tag : Bool) (q H : ℕ) (n : Fin 6→ℕ) :
    classDebt (selectedPlan tag) q H n=debtFormula tag q H (fun c => n c) := by
  unfold classDebt debtFormula
  apply Finset.sum_congr rfl
  intro c _
  rw [primary_eq,regular_eq,tail_eq]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
