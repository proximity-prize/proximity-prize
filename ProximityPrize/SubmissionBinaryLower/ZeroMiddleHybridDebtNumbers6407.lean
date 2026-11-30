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
      local_1948_520.1,local_1948_520.2,local_1949_520.1,local_1949_520.2,local_1949_521.1,local_1949_521.2,local_2027_520.1,local_2027_520.2,local_2028_521.1,local_2028_521.2,
      local_2045_764.1,local_2045_764.2,local_2045_765.1,local_2045_765.2,local_2099_764.1,local_2099_764.2,local_2100_765.1,local_2100_765.2,local_2127_520.1,local_2127_520.2,
      local_2129_521.1,local_2129_521.2,local_2133_764.1,local_2133_764.2,local_2134_765.1,local_2134_765.2,local_2262_520.1,local_2262_520.2,local_2264_521.1,local_2264_521.2,
      local_2301_764.1,local_2301_764.2,local_2302_764.1,local_2302_764.2,local_2304_765.1,local_2304_765.2,local_2497_764.1,local_2497_764.2,local_2499_765.1,local_2499_765.2,
      local_2983_520.1,local_2983_520.2,local_2986_521.1,local_2986_521.2] <;>
    push_cast <;> ring

private theorem regular_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    regularDebt (selectedPlan tag) q H c=
      regularUnits tag c*(q*(selectedPlan tag).seed+((selectedPlan tag).s:ℤ)*H+1) := by
  cases tag
  · fin_cases c
    · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
    · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
    · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
    · change (Fintype.card (B6402RegularSystem.Tests 2129 521 180 5642
          (q*76544720+521*H)):ℤ)=375300*((q:ℤ)*76544720+521*H+1)
      rw [B6402RegularSystem.card_tests 2129 521 180 5642 _ (by decide) (by decide)]
      push_cast
      ring
    · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
    · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
  · fin_cases c
    · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
    · change (Fintype.card (B6402RegularSystem.Tests 1335 765 55 5966
          (q*65485680+765*H)):ℤ)=226380*((q:ℤ)*65485680+765*H+1)
      rw [B6402RegularSystem.card_tests 1335 765 55 5966 _ (by decide) (by decide)]
      push_cast
      ring
    · simp [regularDebt,regularUnits,selectedPlan,plan13,plan16,Plan.base,classPrimary,classMiss]
    · change (Fintype.card (B6402RegularSystem.Tests 2304 765 259 5966
          (q*65485680+765*H)):ℤ)=616938*((q:ℤ)*65485680+765*H+1)
      rw [B6402RegularSystem.card_tests 2304 765 259 5966 _ (by decide) (by decide)]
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
private theorem local_tail_13_4 (T H : ℕ) : tailBill 521 6163 T H 79 4 =
    201924*((T:ℤ)+1)+329992875*H := by
  rw [tail_linear]
  have a : (∑ i∈Finset.range 79,((521:ℤ)+3*i+1)*4)=201924 := by decide +kernel
  have b : (∑ i∈Finset.range 79,((521:ℤ)+3*i+1)*((6163:ℤ)+1+(4+5)*i))=329992875 := by decide +kernel
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [a,b]

private theorem local_tail_13_1 (T H : ℕ) : tailBill 521 6163 T H 315 1 =
    312795*((T:ℤ)+1)+2269604610*H := by
  rw [tail_linear]
  have a : (∑ i∈Finset.range 315,((521:ℤ)+3*i+1)*1)=312795 := by decide +kernel
  have b : (∑ i∈Finset.range 315,((521:ℤ)+3*i+1)*((6163:ℤ)+1+(1+5)*i))=2269604610 := by decide +kernel
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [a,b]

private theorem local_tail_16_4 (T H : ℕ) : tailBill 765 6731 T H 89 4 =
    319688*((T:ℤ)+1)+571269996*H := by
  rw [tail_linear]
  have a : (∑ i∈Finset.range 89,((765:ℤ)+3*i+1)*4)=319688 := by decide +kernel
  have b : (∑ i∈Finset.range 89,((765:ℤ)+3*i+1)*((6731:ℤ)+1+(4+5)*i))=571269996 := by decide +kernel
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [a,b]

private theorem local_tail_16_1 (T H : ℕ) : tailBill 765 6731 T H 454 1 =
    656257*((T:ℤ)+1)+5450139702*H := by
  rw [tail_linear]
  have a : (∑ i∈Finset.range 454,((765:ℤ)+3*i+1)*1)=656257 := by decide +kernel
  have b : (∑ i∈Finset.range 454,((765:ℤ)+3*i+1)*((6731:ℤ)+1+(1+5)*i))=5450139702 := by decide +kernel
  simp only [Nat.cast_ofNat,Nat.cast_one]
  rw [a,b]


private theorem tail_eq (tag : Bool) (q H : ℕ) (c : Fin 6) :
    tailDebt (selectedPlan tag) q H c=
      tailColumns tag c*(q*(selectedPlan tag).seed+1)+tailSpectral tag c*H := by
  cases tag <;> fin_cases c <;>
    norm_num [tailDebt,tailColumns,tailSpectral,selectedPlan,plan13,plan16,
      local_tail_13_4,local_tail_13_1,local_tail_16_4,local_tail_16_1] <;>
    push_cast <;> ring

theorem debt_formula_eq (tag : Bool) (q H : ℕ) (n : Fin 6→ℕ) :
    classDebt (selectedPlan tag) q H n=debtFormula tag q H (fun c => n c) := by
  unfold classDebt debtFormula
  apply Finset.sum_congr rfl
  intro c _
  rw [primary_eq,regular_eq,tail_eq]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddleHybrid
