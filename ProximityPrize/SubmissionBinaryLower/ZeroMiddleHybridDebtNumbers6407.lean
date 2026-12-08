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
      local_8519_2759.1, local_8519_2759.2, local_8520_2759.1, local_8520_2759.2, local_8520_2760.1, local_8520_2760.2, local_8867_2759.1, local_8867_2759.2, local_8868_2760.1, local_8868_2760.2, local_9238_2759.1, local_9238_2759.2, local_9240_2760.1, local_9240_2760.2, local_9597_2759.1, local_9597_2759.2, local_9598_2759.1, local_9598_2759.2, local_9600_2760.1, local_9600_2760.2] <;>
    push_cast <;> ring

private theorem regular_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    regularDebt (selectedPlan tag) q H c=
      regularUnits tag c*(q*(selectedPlan tag).seed+((selectedPlan tag).s:ℤ)*H+1) := by
  cases tag <;> fin_cases c
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 9600 2760 1080 24735
        (q*979000000+2760*H)):ℤ)=10125000*((q:ℤ)*979000000+2760*H+1)
    rw [B6402RegularSystem.card_tests 9600 2760 1080 24735 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 9600 2760 1080 24735
        (q*979000000+2760*H)):ℤ)=10125000*((q:ℤ)*979000000+2760*H+1)
    rw [B6402RegularSystem.card_tests 9600 2760 1080 24735 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]

private theorem tail_linear (s J T H depth d : ℕ) :
    tailBill s J T H depth d=
      (∑ i∈Finset.range depth,((s:ℤ)+3*i+1)*d)*((T:ℤ)+1)+
      (∑ i∈Finset.range depth,((s:ℤ)+3*i+1)*((J:ℤ)+1+(d+5)*i))*H := by
  unfold tailBill
  rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem local_tail_13_4 (T H : ℕ) : tailBill 2760 27495 T H 348 4 =
    4567848*((T:ℤ)+1)+33277384464*H := by
  rw [tail_linear]
  have a : (∑ i∈Finset.range 348,((2760:ℤ)+3*i+1)*4)=4567848 := by decide +kernel
  have b : (∑ i∈Finset.range 348,((2760:ℤ)+3*i+1)*((27495:ℤ)+1+(4+5)*i))=33277384464 := by decide +kernel
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [a,b]

private theorem local_tail_13_1 (T H : ℕ) : tailBill 2760 27495 T H 720 1 =
    2764440*((T:ℤ)+1)+82533810240*H := by
  rw [tail_linear]
  have a : (∑ i∈Finset.range 720,((2760:ℤ)+3*i+1)*1)=2764440 := by decide +kernel
  have b : (∑ i∈Finset.range 720,((2760:ℤ)+3*i+1)*((27495:ℤ)+1+(1+5)*i))=82533810240 := by decide +kernel
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [a,b]

private theorem tail_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    tailDebt (selectedPlan tag) q H c=
      tailColumns tag c*(q*(selectedPlan tag).seed+1)+tailSpectral tag c*H := by
  cases tag <;> fin_cases c <;>
    norm_num [tailDebt,tailColumns,tailSpectral,selectedPlan,plan13,plan16,
      local_tail_13_4,local_tail_13_1] <;>
    push_cast <;> ring

theorem debt_formula_eq (tag : Bool) (q H : ℕ) (n : Fin 6→ℕ) :
    classDebt (selectedPlan tag) q H n=debtFormula tag q H (fun c => n c) := by
  unfold classDebt debtFormula
  apply Finset.sum_congr rfl
  intro c _
  rw [primary_eq,regular_eq,tail_eq]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
