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
      local_6139_3199.1, local_6139_3199.2, local_6140_3199.1, local_6140_3199.2, local_6140_3200.1, local_6140_3200.2, local_6688_3199.1, local_6688_3199.2, local_6690_3200.1, local_6690_3200.2, local_7397_3199.1, local_7397_3199.2, local_7398_3199.1, local_7398_3199.2, local_7400_3200.1, local_7400_3200.2] <;>
    push_cast <;> ring

private theorem regular_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    regularDebt (selectedPlan12 tag) q H c=
      regularUnits12 tag c*(q*(selectedPlan12 tag).seed+((selectedPlan12 tag).s:ℤ)*H+1) := by
  cases tag <;> fin_cases c
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 7400 3200 1260 18100
        (q*530000000+3200*H)):ℤ)=9777600*((q:ℤ)*530000000+3200*H+1)
    rw [B6402RegularSystem.card_tests 7400 3200 1260 18100 _ (by decide) (by decide)]
    push_cast
    ring
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · simp [regularDebt,regularUnits12,selectedPlan12,plan6412,Plan.base,classPrimary,classMiss]
  · change (Fintype.card (B6402RegularSystem.Tests 7400 3200 1260 18100
        (q*530000000+3200*H)):ℤ)=9777600*((q:ℤ)*530000000+3200*H+1)
    rw [B6402RegularSystem.card_tests 7400 3200 1260 18100 _ (by decide) (by decide)]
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

private theorem sum_range_quad (n : ℕ) (a b c : ℤ) :
    6 * (∑ i ∈ Finset.range n, (a + b * (i : ℤ) + c * (i : ℤ) * (i : ℤ))) =
      6 * (n : ℤ) * a + 3 * (n : ℤ) * ((n : ℤ) - 1) * b + (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem tail_col_550 :
    (∑ i ∈ Finset.range 550, (((((3200:ℕ):ℤ)+3*i+1)*((1:ℕ):ℤ)))) = 2213475 := by
  have h := sum_range_quad 550 3201 3 0
  have eq : (∑ i ∈ Finset.range 550, (((((3200:ℕ):ℤ)+3*i+1)*((1:ℕ):ℤ)))) =
      ∑ i ∈ Finset.range 550, ((3201:ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 550, ((3201:ℤ) + 3 * (i : ℤ) + 0 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

private theorem tail_spec_550 :
    (∑ i ∈ Finset.range 550, (((((3200:ℕ):ℤ)+3*i+1)*(((1:ℕ):ℤ)*i+((18100+3200:ℕ):ℤ)+5*i+1)))) = 51044385975 := by
  have h := sum_range_quad 550 68184501 83109 18
  have eq : (∑ i ∈ Finset.range 550, (((((3200:ℕ):ℤ)+3*i+1)*(((1:ℕ):ℤ)*i+((18100+3200:ℕ):ℤ)+5*i+1)))) =
      ∑ i ∈ Finset.range 550, ((68184501:ℤ) + (83109:ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ)) := by
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [eq]
  generalize (∑ i ∈ Finset.range 550, ((68184501:ℤ) + (83109:ℤ) * (i : ℤ) + 18 * (i : ℤ) * (i : ℤ))) = v at h ⊢
  norm_num at h
  omega

private theorem tail_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    tailDebt (selectedPlan12 tag) q H c=
      tailColumns12 tag c*(q*(selectedPlan12 tag).seed+1)+tailSpectral12 tag c*H := by
  cases tag <;> fin_cases c
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · change tailBill 3200 (18100+3200) (q*530000000) H 550 1 = 2213475*((q:ℤ)*530000000+1)+51044385975*H
    rw [tailBill_linear, tail_col_550, tail_spec_550]
    push_cast; ring
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · simp [tailDebt,tailColumns12,tailSpectral12,plan6412,tailBill]
  · change tailBill 3200 (18100+3200) (q*530000000) H 550 1 = 2213475*((q:ℤ)*530000000+1)+51044385975*H
    rw [tailBill_linear, tail_col_550, tail_spec_550]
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
