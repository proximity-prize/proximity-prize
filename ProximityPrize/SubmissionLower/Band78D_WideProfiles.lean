import ProximityPrize.SubmissionLower.Band78D_WideShrink

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78D.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Koala6978.Band78D.WideShrink
  (Profile weightedBill_eq_of_table running_eq_table_fast history_step_of_fast)

section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_0_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := p_0_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = 953514131 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]
  decide +kernel

private def p_0_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := p_0_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 259993134810 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]
  decide +kernel

theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0

section Prof_p_12_12_12_0_0
def p_12_12_12_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (8110489 / 1444 : ℚ), 48782, 299497],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 299497]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_12_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_12_12_12_0_0_seedTab (i : ℕ) : Mass := p_12_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 0) i k = p_12_12_12_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_12_12_12_0_0_seedLimit_eq : p_12_12_12_0_0.seedLimit = 882009881 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_12_12_12_0_0.cutWeight 0) p_12_12_12_0_0.history p_12_12_12_0_0_seedTab p_12_12_12_0_0_seedRun]
  decide +kernel

private def p_12_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_12_12_12_0_0_pointTab (i : ℕ) : Mass := p_12_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_12_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_12_12_12_0_0.cutWeight 2) i k = p_12_12_12_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_12_12_12_0_0.cutWeight 2) p_12_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_12_12_12_0_0_pointLimit_eq : p_12_12_12_0_0.pointLimit = 259993134810 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_12_12_12_0_0.cutWeight 2) (fun _ => p_12_12_12_0_0.initialMass) p_12_12_12_0_0_pointTab p_12_12_12_0_0_pointRun]
  decide +kernel

theorem p_12_12_12_0_0_valid : p_12_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_12_12_12_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 80, none, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_12_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_12_12_12_0_0

section Prof_p_13_12_12_0_0
def p_13_12_12_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (8110489 / 1444 : ℚ), 48782, 299497],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 299497]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_13_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_13_12_12_0_0_seedTab (i : ℕ) : Mass := p_13_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 0) i k = p_13_12_12_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_13_12_12_0_0_seedLimit_eq : p_13_12_12_0_0.seedLimit = 877011797 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_13_12_12_0_0.cutWeight 0) p_13_12_12_0_0.history p_13_12_12_0_0_seedTab p_13_12_12_0_0_seedRun]
  decide +kernel

private def p_13_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_13_12_12_0_0_pointTab (i : ℕ) : Mass := p_13_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_13_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_12_12_0_0.cutWeight 2) i k = p_13_12_12_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_13_12_12_0_0.cutWeight 2) p_13_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_13_12_12_0_0_pointLimit_eq : p_13_12_12_0_0.pointLimit = 251587978974 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_13_12_12_0_0.cutWeight 2) (fun _ => p_13_12_12_0_0.initialMass) p_13_12_12_0_0_pointTab p_13_12_12_0_0_pointRun]
  decide +kernel

theorem p_13_12_12_0_0_valid : p_13_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_13_12_12_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 80, none, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_13_12_12_0_0

section Prof_p_13_13_13_0_0
def p_13_13_13_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![8869, 146870, 685386, 4137050],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (8110489 / 1444 : ℚ), 48782, 299497],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 299497]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_13_13_13_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_13_13_13_0_0_seedTab (i : ℕ) : Mass := p_13_13_13_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_13_13_0_0.cutWeight 0) i k = p_13_13_13_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_13_13_13_0_0.cutWeight 0) p_13_13_13_0_0_seedTab (by decide) (by decide +kernel)
theorem p_13_13_13_0_0_seedLimit_eq : p_13_13_13_0_0.seedLimit = 869117001 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_13_13_13_0_0.cutWeight 0) p_13_13_13_0_0.history p_13_13_13_0_0_seedTab p_13_13_13_0_0_seedRun]
  decide +kernel

private def p_13_13_13_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_13_13_13_0_0_pointTab (i : ℕ) : Mass := p_13_13_13_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_13_13_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_13_13_13_0_0.cutWeight 2) i k = p_13_13_13_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_13_13_13_0_0.cutWeight 2) p_13_13_13_0_0_pointTab (by decide) (by decide +kernel)
theorem p_13_13_13_0_0_pointLimit_eq : p_13_13_13_0_0.pointLimit = 238311493290 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_13_13_13_0_0.cutWeight 2) (fun _ => p_13_13_13_0_0.initialMass) p_13_13_13_0_0_pointTab p_13_13_13_0_0_pointRun]
  decide +kernel

theorem p_13_13_13_0_0_valid : p_13_13_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_13_13_13_0_0 [some 0, some 0, some 0, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 80, none, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_13_13_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_13_13_13_0_0

section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_16_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := p_16_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = (1365984886379 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]
  decide +kernel

private def p_16_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := p_16_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]
  decide +kernel

theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_16_16_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := p_16_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = (2718466797523 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]
  decide +kernel

private def p_16_16_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := p_16_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]
  decide +kernel

theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0

section Prof_p_16_16_16_0_0
def p_16_16_16_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_16_16_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_16_16_16_0_0_seedTab (i : ℕ) : Mass := p_16_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 0) i k = p_16_16_16_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_16_0_0_seedLimit_eq : p_16_16_16_0_0.seedLimit = (2711124329095 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_16_16_16_0_0.cutWeight 0) p_16_16_16_0_0.history p_16_16_16_0_0_seedTab p_16_16_16_0_0_seedRun]
  decide +kernel

private def p_16_16_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_16_16_16_0_0_pointTab (i : ℕ) : Mass := p_16_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_16_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_16_0_0.cutWeight 2) i k = p_16_16_16_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_16_16_16_0_0.cutWeight 2) p_16_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_16_0_0_pointLimit_eq : p_16_16_16_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_16_16_16_0_0.cutWeight 2) (fun _ => p_16_16_16_0_0.initialMass) p_16_16_16_0_0_pointTab p_16_16_16_0_0_pointRun]
  decide +kernel

theorem p_16_16_16_0_0_valid : p_16_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_16_16_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_16_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_17_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := p_17_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (1358767653083 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]
  decide +kernel

private def p_17_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := p_17_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]
  decide +kernel

theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_17_16_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := p_17_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = (2704032330931 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]
  decide +kernel

private def p_17_16_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := p_17_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]
  decide +kernel

theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_17_16_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := p_17_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = (2696689862503 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]
  decide +kernel

private def p_17_16_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := p_17_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]
  decide +kernel

theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_17_17_0_0_0
def p_17_17_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 151872, 685386, 4260206],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_17_17_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_17_0_0_0_seedTab (i : ℕ) : Mass := p_17_17_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_0_0_0.cutWeight 0) i k = p_17_17_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_17_0_0_0.cutWeight 0) p_17_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_0_0_0_seedLimit_eq : p_17_17_0_0_0.seedLimit = (2688751622579 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_17_0_0_0.cutWeight 0) p_17_17_0_0_0.history p_17_17_0_0_0_seedTab p_17_17_0_0_0_seedRun]
  decide +kernel

private def p_17_17_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_17_0_0_0_pointTab (i : ℕ) : Mass := p_17_17_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_0_0_0.cutWeight 2) i k = p_17_17_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_17_0_0_0.cutWeight 2) p_17_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_0_0_0_pointLimit_eq : p_17_17_0_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_17_0_0_0.cutWeight 2) (fun _ => p_17_17_0_0_0.initialMass) p_17_17_0_0_0_pointTab p_17_17_0_0_0_pointRun]
  decide +kernel

theorem p_17_17_0_0_0_valid : p_17_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_0_0_0 [some 0, some 0, some 0, none, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_0_0_0

section Prof_p_17_17_16_0_0
def p_17_17_16_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 151872, 685386, 4260206],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_17_17_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_17_16_0_0_seedTab (i : ℕ) : Mass := p_17_17_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 0) i k = p_17_17_16_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_seedLimit_eq : p_17_17_16_0_0.seedLimit = (2681409154151 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0.cutWeight 0) p_17_17_16_0_0.history p_17_17_16_0_0_seedTab p_17_17_16_0_0_seedRun]
  decide +kernel

private def p_17_17_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_17_16_0_0_pointTab (i : ℕ) : Mass := p_17_17_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_16_0_0.cutWeight 2) i k = p_17_17_16_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_17_16_0_0.cutWeight 2) p_17_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_16_0_0_pointLimit_eq : p_17_17_16_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_17_16_0_0.cutWeight 2) (fun _ => p_17_17_16_0_0.initialMass) p_17_17_16_0_0_pointTab p_17_17_16_0_0_pointRun]
  decide +kernel

theorem p_17_17_16_0_0_valid : p_17_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_16_0_0 [some 0, some 0, some 0, none, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_16_0_0

section Prof_p_17_17_17_0_0
def p_17_17_17_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![8869, 146870, 685386, 4137050],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_17_17_17_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_17_17_0_0_seedTab (i : ℕ) : Mass := p_17_17_17_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 0) i k = p_17_17_17_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_17_0_0_seedLimit_eq : p_17_17_17_0_0.seedLimit = (2673889691655 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_17_17_0_0.cutWeight 0) p_17_17_17_0_0.history p_17_17_17_0_0_seedTab p_17_17_17_0_0_seedRun]
  decide +kernel

private def p_17_17_17_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_17_17_0_0_pointTab (i : ℕ) : Mass := p_17_17_17_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_17_0_0.cutWeight 2) i k = p_17_17_17_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_17_17_0_0.cutWeight 2) p_17_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_17_0_0_pointLimit_eq : p_17_17_17_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_17_17_0_0.cutWeight 2) (fun _ => p_17_17_17_0_0.initialMass) p_17_17_17_0_0_pointTab p_17_17_17_0_0_pointRun]
  decide +kernel

theorem p_17_17_17_0_0_valid : p_17_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_17_0_0 [some 0, some 0, some 0, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_17_0_0

section Prof_p_17_17_1_0_0
def p_17_17_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![8869, 146870, 685386, 4137050],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_17_17_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_17_1_0_0_seedTab (i : ℕ) : Mass := p_17_17_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_1_0_0.cutWeight 0) i k = p_17_17_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_17_1_0_0.cutWeight 0) p_17_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_17_1_0_0_seedLimit_eq : p_17_17_1_0_0.seedLimit = (2681232160083 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_17_1_0_0.cutWeight 0) p_17_17_1_0_0.history p_17_17_1_0_0_seedTab p_17_17_1_0_0_seedRun]
  decide +kernel

private def p_17_17_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_17_1_0_0_pointTab (i : ℕ) : Mass := p_17_17_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_17_1_0_0.cutWeight 2) i k = p_17_17_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_17_1_0_0.cutWeight 2) p_17_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_17_1_0_0_pointLimit_eq : p_17_17_1_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_17_1_0_0.cutWeight 2) (fun _ => p_17_17_1_0_0.initialMass) p_17_17_1_0_0_pointTab p_17_17_1_0_0_pointRun]
  decide +kernel

theorem p_17_17_1_0_0_valid : p_17_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_17_1_0_0 [some 0, some 0, some 0, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_17_1_0_0

section Prof_p_17_1_0_0_0
def p_17_1_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 151872, 685386, 4260206],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_17_1_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_1_0_0_0_seedTab (i : ℕ) : Mass := p_17_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_0_0_0.cutWeight 0) i k = p_17_1_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_1_0_0_0.cutWeight 0) p_17_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_1_0_0_0_seedLimit_eq : p_17_1_0_0_0.seedLimit = (1351127298907 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_1_0_0_0.cutWeight 0) p_17_1_0_0_0.history p_17_1_0_0_0_seedTab p_17_1_0_0_0_seedRun]
  decide +kernel

private def p_17_1_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_1_0_0_0_pointTab (i : ℕ) : Mass := p_17_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_0_0_0.cutWeight 2) i k = p_17_1_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_1_0_0_0.cutWeight 2) p_17_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_1_0_0_0_pointLimit_eq : p_17_1_0_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_1_0_0_0.cutWeight 2) (fun _ => p_17_1_0_0_0.initialMass) p_17_1_0_0_0_pointTab p_17_1_0_0_0_pointRun]
  decide +kernel

theorem p_17_1_0_0_0_valid : p_17_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_1_0_0_0 [some 0, some 0, some 0, none, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_1_0_0_0

section Prof_p_17_1_1_0_0
def p_17_1_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![8869, 146870, 685386, 4137050],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_17_1_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_17_1_1_0_0_seedTab (i : ℕ) : Mass := p_17_1_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_1_0_0.cutWeight 0) i k = p_17_1_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_17_1_1_0_0.cutWeight 0) p_17_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_1_1_0_0_seedLimit_eq : p_17_1_1_0_0.seedLimit = (1347367567659 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_17_1_1_0_0.cutWeight 0) p_17_1_1_0_0.history p_17_1_1_0_0_seedTab p_17_1_1_0_0_seedRun]
  decide +kernel

private def p_17_1_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_17_1_1_0_0_pointTab (i : ℕ) : Mass := p_17_1_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_17_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_1_1_0_0.cutWeight 2) i k = p_17_1_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_17_1_1_0_0.cutWeight 2) p_17_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_1_1_0_0_pointLimit_eq : p_17_1_1_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_17_1_1_0_0.cutWeight 2) (fun _ => p_17_1_1_0_0.initialMass) p_17_1_1_0_0_pointTab p_17_1_1_0_0_pointRun]
  decide +kernel

theorem p_17_1_1_0_0_valid : p_17_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_1_1_0_0 [some 0, some 0, some 0, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_1_1_0_0

section Prof_p_18_0_0_0_0
def p_18_0_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_18_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_0_0_0_0_seedTab (i : ℕ) : Mass := p_18_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_0_0_0_0.cutWeight 0) i k = p_18_0_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_0_0_0_0.cutWeight 0) p_18_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_0_0_0_0_seedLimit_eq : p_18_0_0_0_0.seedLimit = (1301158900531 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_0_0_0_0.cutWeight 0) p_18_0_0_0_0.history p_18_0_0_0_0_seedTab p_18_0_0_0_0_seedRun]
  decide +kernel

private def p_18_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_0_0_0_0_pointTab (i : ℕ) : Mass := p_18_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_0_0_0_0.cutWeight 2) i k = p_18_0_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_0_0_0_0.cutWeight 2) p_18_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_0_0_0_0_pointLimit_eq : p_18_0_0_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_0_0_0_0.cutWeight 2) (fun _ => p_18_0_0_0_0.initialMass) p_18_0_0_0_0_pointTab p_18_0_0_0_0_pointRun]
  decide +kernel

theorem p_18_0_0_0_0_valid : p_18_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_0_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_0_0_0_0

section Prof_p_18_16_0_0_0
def p_18_16_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_18_16_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_16_0_0_0_seedTab (i : ℕ) : Mass := p_18_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_0_0_0.cutWeight 0) i k = p_18_16_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_16_0_0_0.cutWeight 0) p_18_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_0_0_0_seedLimit_eq : p_18_16_0_0_0.seedLimit = (2588814825827 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_16_0_0_0.cutWeight 0) p_18_16_0_0_0.history p_18_16_0_0_0_seedTab p_18_16_0_0_0_seedRun]
  decide +kernel

private def p_18_16_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_16_0_0_0_pointTab (i : ℕ) : Mass := p_18_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_0_0_0.cutWeight 2) i k = p_18_16_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_16_0_0_0.cutWeight 2) p_18_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_0_0_0_pointLimit_eq : p_18_16_0_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_16_0_0_0.cutWeight 2) (fun _ => p_18_16_0_0_0.initialMass) p_18_16_0_0_0_pointTab p_18_16_0_0_0_pointRun]
  decide +kernel

theorem p_18_16_0_0_0_valid : p_18_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_16_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_0_0_0

section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_18_16_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := p_18_16_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = (2581472357399 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]
  decide +kernel

private def p_18_16_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := p_18_16_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]
  decide +kernel

theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0

section Prof_p_18_18_0_0_0
def p_18_18_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_18_18_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_18_0_0_0_seedTab (i : ℕ) : Mass := p_18_18_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_0_0_0.cutWeight 0) i k = p_18_18_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_18_0_0_0.cutWeight 0) p_18_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_0_0_0_seedLimit_eq : p_18_18_0_0_0.seedLimit = (2463280604963 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_18_0_0_0.cutWeight 0) p_18_18_0_0_0.history p_18_18_0_0_0_seedTab p_18_18_0_0_0_seedRun]
  decide +kernel

private def p_18_18_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_18_0_0_0_pointTab (i : ℕ) : Mass := p_18_18_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_0_0_0.cutWeight 2) i k = p_18_18_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_18_0_0_0.cutWeight 2) p_18_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_0_0_0_pointLimit_eq : p_18_18_0_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_18_0_0_0.cutWeight 2) (fun _ => p_18_18_0_0_0.initialMass) p_18_18_0_0_0_pointTab p_18_18_0_0_0_pointRun]
  decide +kernel

theorem p_18_18_0_0_0_valid : p_18_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_0_0_0

section Prof_p_18_18_16_0_0
def p_18_18_16_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_18_18_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_18_16_0_0_seedTab (i : ℕ) : Mass := p_18_18_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_16_0_0.cutWeight 0) i k = p_18_18_16_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_18_16_0_0.cutWeight 0) p_18_18_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_16_0_0_seedLimit_eq : p_18_18_16_0_0.seedLimit = (2455938136535 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_18_16_0_0.cutWeight 0) p_18_18_16_0_0.history p_18_18_16_0_0_seedTab p_18_18_16_0_0_seedRun]
  decide +kernel

private def p_18_18_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_18_16_0_0_pointTab (i : ℕ) : Mass := p_18_18_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_16_0_0.cutWeight 2) i k = p_18_18_16_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_18_16_0_0.cutWeight 2) p_18_18_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_16_0_0_pointLimit_eq : p_18_18_16_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_18_16_0_0.cutWeight 2) (fun _ => p_18_18_16_0_0.initialMass) p_18_18_16_0_0_pointTab p_18_18_16_0_0_pointRun]
  decide +kernel

theorem p_18_18_16_0_0_valid : p_18_18_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_16_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_16_0_0

section Prof_p_18_18_18_0_0
def p_18_18_18_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_18_18_18_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_18_18_0_0_seedTab (i : ℕ) : Mass := p_18_18_18_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_18_0_0.cutWeight 0) i k = p_18_18_18_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_18_18_0_0.cutWeight 0) p_18_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_18_0_0_seedLimit_eq : p_18_18_18_0_0.seedLimit = (2379511808455 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_18_18_0_0.cutWeight 0) p_18_18_18_0_0.history p_18_18_18_0_0_seedTab p_18_18_18_0_0_seedRun]
  decide +kernel

private def p_18_18_18_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_18_18_0_0_pointTab (i : ℕ) : Mass := p_18_18_18_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_18_0_0.cutWeight 2) i k = p_18_18_18_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_18_18_0_0.cutWeight 2) p_18_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_18_0_0_pointLimit_eq : p_18_18_18_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_18_18_0_0.cutWeight 2) (fun _ => p_18_18_18_0_0.initialMass) p_18_18_18_0_0_pointTab p_18_18_18_0_0_pointRun]
  decide +kernel

theorem p_18_18_18_0_0_valid : p_18_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_18_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_18_0_0

section Prof_p_18_18_2_0_0
def p_18_18_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_18_18_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_18_2_0_0_seedTab (i : ℕ) : Mass := p_18_18_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_2_0_0.cutWeight 0) i k = p_18_18_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_18_2_0_0.cutWeight 0) p_18_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_18_2_0_0_seedLimit_eq : p_18_18_2_0_0.seedLimit = (2386854276883 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_18_2_0_0.cutWeight 0) p_18_18_2_0_0.history p_18_18_2_0_0_seedTab p_18_18_2_0_0_seedRun]
  decide +kernel

private def p_18_18_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_18_2_0_0_pointTab (i : ℕ) : Mass := p_18_18_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_18_2_0_0.cutWeight 2) i k = p_18_18_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_18_2_0_0.cutWeight 2) p_18_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_18_2_0_0_pointLimit_eq : p_18_18_2_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_18_2_0_0.cutWeight 2) (fun _ => p_18_18_2_0_0.initialMass) p_18_18_2_0_0_pointTab p_18_18_2_0_0_pointRun]
  decide +kernel

theorem p_18_18_2_0_0_valid : p_18_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_18_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_18_2_0_0

section Prof_p_18_2_0_0_0
def p_18_2_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_18_2_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_2_0_0_0_seedTab (i : ℕ) : Mass := p_18_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_0_0_0.cutWeight 0) i k = p_18_2_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_2_0_0_0.cutWeight 0) p_18_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_2_0_0_0_seedLimit_eq : p_18_2_0_0_0.seedLimit = (1238391790099 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_2_0_0_0.cutWeight 0) p_18_2_0_0_0.history p_18_2_0_0_0_seedTab p_18_2_0_0_0_seedRun]
  decide +kernel

private def p_18_2_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_2_0_0_0_pointTab (i : ℕ) : Mass := p_18_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_0_0_0.cutWeight 2) i k = p_18_2_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_2_0_0_0.cutWeight 2) p_18_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_2_0_0_0_pointLimit_eq : p_18_2_0_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_2_0_0_0.cutWeight 2) (fun _ => p_18_2_0_0_0.initialMass) p_18_2_0_0_0_pointTab p_18_2_0_0_0_pointRun]
  decide +kernel

theorem p_18_2_0_0_0_valid : p_18_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_2_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_2_0_0_0

section Prof_p_18_2_2_0_0
def p_18_2_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_18_2_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_18_2_2_0_0_seedTab (i : ℕ) : Mass := p_18_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_2_0_0.cutWeight 0) i k = p_18_2_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_18_2_2_0_0.cutWeight 0) p_18_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_2_2_0_0_seedLimit_eq : p_18_2_2_0_0.seedLimit = (1200178626059 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_18_2_2_0_0.cutWeight 0) p_18_2_2_0_0.history p_18_2_2_0_0_seedTab p_18_2_2_0_0_seedRun]
  decide +kernel

private def p_18_2_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_18_2_2_0_0_pointTab (i : ℕ) : Mass := p_18_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_18_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_2_2_0_0.cutWeight 2) i k = p_18_2_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_18_2_2_0_0.cutWeight 2) p_18_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_2_2_0_0_pointLimit_eq : p_18_2_2_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_18_2_2_0_0.cutWeight 2) (fun _ => p_18_2_2_0_0.initialMass) p_18_2_2_0_0_pointTab p_18_2_2_0_0_pointRun]
  decide +kernel

theorem p_18_2_2_0_0_valid : p_18_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_2_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_2_2_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := p_19_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (1293941667235 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]
  decide +kernel

private def p_19_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := p_19_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]
  decide +kernel

theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_16_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := p_19_16_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = (2574380359235 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]
  decide +kernel

private def p_19_16_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := p_19_16_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]
  decide +kernel

theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0

section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_17_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := p_19_17_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = (2559099650883 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]
  decide +kernel

private def p_19_17_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := p_19_17_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]
  decide +kernel

theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_19_17_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := p_19_17_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (2551757182455 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]
  decide +kernel

private def p_19_17_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := p_19_17_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]
  decide +kernel

theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_17_17_0_0
def p_19_17_17_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_19_17_17_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_17_17_0_0_seedTab (i : ℕ) : Mass := p_19_17_17_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_17_0_0.cutWeight 0) i k = p_19_17_17_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_17_17_0_0.cutWeight 0) p_19_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_17_0_0_seedLimit_eq : p_19_17_17_0_0.seedLimit = (2544237719959 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_17_17_0_0.cutWeight 0) p_19_17_17_0_0.history p_19_17_17_0_0_seedTab p_19_17_17_0_0_seedRun]
  decide +kernel

private def p_19_17_17_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_17_17_0_0_pointTab (i : ℕ) : Mass := p_19_17_17_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_17_0_0.cutWeight 2) i k = p_19_17_17_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_17_17_0_0.cutWeight 2) p_19_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_17_0_0_pointLimit_eq : p_19_17_17_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_17_17_0_0.cutWeight 2) (fun _ => p_19_17_17_0_0.initialMass) p_19_17_17_0_0_pointTab p_19_17_17_0_0_pointRun]
  decide +kernel

theorem p_19_17_17_0_0_valid : p_19_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_17_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_17_0_0

section Prof_p_19_17_1_0_0
def p_19_17_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_17_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_17_1_0_0_seedTab (i : ℕ) : Mass := p_19_17_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_1_0_0.cutWeight 0) i k = p_19_17_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_17_1_0_0.cutWeight 0) p_19_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_1_0_0_seedLimit_eq : p_19_17_1_0_0.seedLimit = (2551580188387 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_17_1_0_0.cutWeight 0) p_19_17_1_0_0.history p_19_17_1_0_0_seedTab p_19_17_1_0_0_seedRun]
  decide +kernel

private def p_19_17_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_17_1_0_0_pointTab (i : ℕ) : Mass := p_19_17_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_1_0_0.cutWeight 2) i k = p_19_17_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_17_1_0_0.cutWeight 2) p_19_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_1_0_0_pointLimit_eq : p_19_17_1_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_17_1_0_0.cutWeight 2) (fun _ => p_19_17_1_0_0.initialMass) p_19_17_1_0_0_pointTab p_19_17_1_0_0_pointRun]
  decide +kernel

theorem p_19_17_1_0_0_valid : p_19_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_1_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_1_0_0

section Prof_p_19_18_0_0_0
def p_19_18_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_18_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_18_0_0_0_seedTab (i : ℕ) : Mass := p_19_18_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_0_0_0.cutWeight 0) i k = p_19_18_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_18_0_0_0.cutWeight 0) p_19_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_0_0_0_seedLimit_eq : p_19_18_0_0_0.seedLimit = (2448846138371 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_18_0_0_0.cutWeight 0) p_19_18_0_0_0.history p_19_18_0_0_0_seedTab p_19_18_0_0_0_seedRun]
  decide +kernel

private def p_19_18_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_18_0_0_0_pointTab (i : ℕ) : Mass := p_19_18_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_0_0_0.cutWeight 2) i k = p_19_18_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_18_0_0_0.cutWeight 2) p_19_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_0_0_0_pointLimit_eq : p_19_18_0_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_18_0_0_0.cutWeight 2) (fun _ => p_19_18_0_0_0.initialMass) p_19_18_0_0_0_pointTab p_19_18_0_0_0_pointRun]
  decide +kernel

theorem p_19_18_0_0_0_valid : p_19_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_0_0_0

section Prof_p_19_18_16_0_0
def p_19_18_16_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_19_18_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_18_16_0_0_seedTab (i : ℕ) : Mass := p_19_18_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_16_0_0.cutWeight 0) i k = p_19_18_16_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_18_16_0_0.cutWeight 0) p_19_18_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_16_0_0_seedLimit_eq : p_19_18_16_0_0.seedLimit = (2441503669943 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_18_16_0_0.cutWeight 0) p_19_18_16_0_0.history p_19_18_16_0_0_seedTab p_19_18_16_0_0_seedRun]
  decide +kernel

private def p_19_18_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_18_16_0_0_pointTab (i : ℕ) : Mass := p_19_18_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_18_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_16_0_0.cutWeight 2) i k = p_19_18_16_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_18_16_0_0.cutWeight 2) p_19_18_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_16_0_0_pointLimit_eq : p_19_18_16_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_18_16_0_0.cutWeight 2) (fun _ => p_19_18_16_0_0.initialMass) p_19_18_16_0_0_pointTab p_19_18_16_0_0_pointRun]
  decide +kernel

theorem p_19_18_16_0_0_valid : p_19_18_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_16_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_16_0_0

section Prof_p_19_18_18_0_0
def p_19_18_18_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_19_18_18_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_18_18_0_0_seedTab (i : ℕ) : Mass := p_19_18_18_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 0) i k = p_19_18_18_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_18_0_0_seedLimit_eq : p_19_18_18_0_0.seedLimit = (2365077341863 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_18_18_0_0.cutWeight 0) p_19_18_18_0_0.history p_19_18_18_0_0_seedTab p_19_18_18_0_0_seedRun]
  decide +kernel

private def p_19_18_18_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_18_18_0_0_pointTab (i : ℕ) : Mass := p_19_18_18_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_18_0_0.cutWeight 2) i k = p_19_18_18_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_18_18_0_0.cutWeight 2) p_19_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_18_0_0_pointLimit_eq : p_19_18_18_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_18_18_0_0.cutWeight 2) (fun _ => p_19_18_18_0_0.initialMass) p_19_18_18_0_0_pointTab p_19_18_18_0_0_pointRun]
  decide +kernel

theorem p_19_18_18_0_0_valid : p_19_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_18_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_18_0_0

section Prof_p_19_18_2_0_0
def p_19_18_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_18_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_18_2_0_0_seedTab (i : ℕ) : Mass := p_19_18_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 0) i k = p_19_18_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_18_2_0_0_seedLimit_eq : p_19_18_2_0_0.seedLimit = (2372419810291 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_18_2_0_0.cutWeight 0) p_19_18_2_0_0.history p_19_18_2_0_0_seedTab p_19_18_2_0_0_seedRun]
  decide +kernel

private def p_19_18_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_18_2_0_0_pointTab (i : ℕ) : Mass := p_19_18_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_18_2_0_0.cutWeight 2) i k = p_19_18_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_18_2_0_0.cutWeight 2) p_19_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_18_2_0_0_pointLimit_eq : p_19_18_2_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_18_2_0_0.cutWeight 2) (fun _ => p_19_18_2_0_0.initialMass) p_19_18_2_0_0_pointTab p_19_18_2_0_0_pointRun]
  decide +kernel

theorem p_19_18_2_0_0_valid : p_19_18_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_18_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_18_2_0_0

section Prof_p_19_19_0_0_0
def p_19_19_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_19_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_19_0_0_0_seedTab (i : ℕ) : Mass := p_19_19_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 0) i k = p_19_19_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_0_0_0_seedLimit_eq : p_19_19_0_0_0.seedLimit = (2433565430019 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_0_0_0.cutWeight 0) p_19_19_0_0_0.history p_19_19_0_0_0_seedTab p_19_19_0_0_0_seedRun]
  decide +kernel

private def p_19_19_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_19_0_0_0_pointTab (i : ℕ) : Mass := p_19_19_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_0_0_0.cutWeight 2) i k = p_19_19_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_19_0_0_0.cutWeight 2) p_19_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_0_0_0_pointLimit_eq : p_19_19_0_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_0_0_0.cutWeight 2) (fun _ => p_19_19_0_0_0.initialMass) p_19_19_0_0_0_pointTab p_19_19_0_0_0_pointRun]
  decide +kernel

theorem p_19_19_0_0_0_valid : p_19_19_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_0_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_19_19_16_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := p_19_19_16_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (2426222961591 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]
  decide +kernel

private def p_19_19_16_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := p_19_19_16_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]
  decide +kernel

theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_17_0_0
def p_19_19_17_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_19_19_17_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_19_17_0_0_seedTab (i : ℕ) : Mass := p_19_19_17_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 0) i k = p_19_19_17_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_17_0_0_seedLimit_eq : p_19_19_17_0_0.seedLimit = (2418703499095 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_17_0_0.cutWeight 0) p_19_19_17_0_0.history p_19_19_17_0_0_seedTab p_19_19_17_0_0_seedRun]
  decide +kernel

private def p_19_19_17_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_19_17_0_0_pointTab (i : ℕ) : Mass := p_19_19_17_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_17_0_0.cutWeight 2) i k = p_19_19_17_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_19_17_0_0.cutWeight 2) p_19_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_17_0_0_pointLimit_eq : p_19_19_17_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_17_0_0.cutWeight 2) (fun _ => p_19_19_17_0_0.initialMass) p_19_19_17_0_0_pointTab p_19_19_17_0_0_pointRun]
  decide +kernel

theorem p_19_19_17_0_0_valid : p_19_19_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_17_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_17_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_19_19_18_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := p_19_19_18_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (2349796633511 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]
  decide +kernel

private def p_19_19_18_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := p_19_19_18_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]
  decide +kernel

theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_19_0_0
def p_19_19_19_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_19_19_19_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_19_19_0_0_seedTab (i : ℕ) : Mass := p_19_19_19_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 0) i k = p_19_19_19_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_19_0_0_seedLimit_eq : p_19_19_19_0_0.seedLimit = (2342277171015 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_19_0_0.cutWeight 0) p_19_19_19_0_0.history p_19_19_19_0_0_seedTab p_19_19_19_0_0_seedRun]
  decide +kernel

private def p_19_19_19_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_19_19_0_0_pointTab (i : ℕ) : Mass := p_19_19_19_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_19_0_0.cutWeight 2) i k = p_19_19_19_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_19_19_0_0.cutWeight 2) p_19_19_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_19_0_0_pointLimit_eq : p_19_19_19_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_19_0_0.cutWeight 2) (fun _ => p_19_19_19_0_0.initialMass) p_19_19_19_0_0_pointTab p_19_19_19_0_0_pointRun]
  decide +kernel

theorem p_19_19_19_0_0_valid : p_19_19_19_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_19_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_19_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_19_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := p_19_19_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (2426045967523 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]
  decide +kernel

private def p_19_19_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := p_19_19_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]
  decide +kernel

theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_19_2_0_0
def p_19_19_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_19_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_19_2_0_0_seedTab (i : ℕ) : Mass := p_19_19_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 0) i k = p_19_19_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_2_0_0_seedLimit_eq : p_19_19_2_0_0.seedLimit = (2357139101939 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_2_0_0.cutWeight 0) p_19_19_2_0_0.history p_19_19_2_0_0_seedTab p_19_19_2_0_0_seedRun]
  decide +kernel

private def p_19_19_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_19_2_0_0_pointTab (i : ℕ) : Mass := p_19_19_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_2_0_0.cutWeight 2) i k = p_19_19_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_19_2_0_0.cutWeight 2) p_19_19_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_2_0_0_pointLimit_eq : p_19_19_2_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_2_0_0.cutWeight 2) (fun _ => p_19_19_2_0_0.initialMass) p_19_19_2_0_0_pointTab p_19_19_2_0_0_pointRun]
  decide +kernel

theorem p_19_19_2_0_0_valid : p_19_19_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_2_0_0

section Prof_p_19_19_3_0_0
def p_19_19_3_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7310, 70832, 438686],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_19_19_3_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_19_3_0_0_seedTab (i : ℕ) : Mass := p_19_19_3_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 0) i k = p_19_19_3_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_3_0_0_seedLimit_eq : p_19_19_3_0_0.seedLimit = (2349619639443 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_3_0_0.cutWeight 0) p_19_19_3_0_0.history p_19_19_3_0_0_seedTab p_19_19_3_0_0_seedRun]
  decide +kernel

private def p_19_19_3_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_19_3_0_0_pointTab (i : ℕ) : Mass := p_19_19_3_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_3_0_0.cutWeight 2) i k = p_19_19_3_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_19_3_0_0.cutWeight 2) p_19_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_3_0_0_pointLimit_eq : p_19_19_3_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_19_3_0_0.cutWeight 2) (fun _ => p_19_19_3_0_0.initialMass) p_19_19_3_0_0_pointTab p_19_19_3_0_0_pointRun]
  decide +kernel

theorem p_19_19_3_0_0_valid : p_19_19_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_3_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_3_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_1_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := p_19_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = (1286301313059 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]
  decide +kernel

private def p_19_1_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := p_19_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]
  decide +kernel

theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0

section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_1_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := p_19_1_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = (1282541581811 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]
  decide +kernel

private def p_19_1_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := p_19_1_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]
  decide +kernel

theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0

section Prof_p_19_2_0_0_0
def p_19_2_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_2_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_2_0_0_0_seedTab (i : ℕ) : Mass := p_19_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_0_0_0.cutWeight 0) i k = p_19_2_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_2_0_0_0.cutWeight 0) p_19_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_2_0_0_0_seedLimit_eq : p_19_2_0_0_0.seedLimit = (1231174556803 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_2_0_0_0.cutWeight 0) p_19_2_0_0_0.history p_19_2_0_0_0_seedTab p_19_2_0_0_0_seedRun]
  decide +kernel

private def p_19_2_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_2_0_0_0_pointTab (i : ℕ) : Mass := p_19_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_0_0_0.cutWeight 2) i k = p_19_2_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_2_0_0_0.cutWeight 2) p_19_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_2_0_0_0_pointLimit_eq : p_19_2_0_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_2_0_0_0.cutWeight 2) (fun _ => p_19_2_0_0_0.initialMass) p_19_2_0_0_0_pointTab p_19_2_0_0_0_pointRun]
  decide +kernel

theorem p_19_2_0_0_0_valid : p_19_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_2_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_2_0_0_0

section Prof_p_19_2_2_0_0
def p_19_2_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_2_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_2_2_0_0_seedTab (i : ℕ) : Mass := p_19_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_2_0_0.cutWeight 0) i k = p_19_2_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_2_2_0_0.cutWeight 0) p_19_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_2_2_0_0_seedLimit_eq : p_19_2_2_0_0.seedLimit = (1192961392763 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_2_2_0_0.cutWeight 0) p_19_2_2_0_0.history p_19_2_2_0_0_seedTab p_19_2_2_0_0_seedRun]
  decide +kernel

private def p_19_2_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_2_2_0_0_pointTab (i : ℕ) : Mass := p_19_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_2_2_0_0.cutWeight 2) i k = p_19_2_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_2_2_0_0.cutWeight 2) p_19_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_2_2_0_0_pointLimit_eq : p_19_2_2_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_2_2_0_0.cutWeight 2) (fun _ => p_19_2_2_0_0.initialMass) p_19_2_2_0_0_pointTab p_19_2_2_0_0_pointRun]
  decide +kernel

theorem p_19_2_2_0_0_valid : p_19_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_2_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_2_2_0_0

section Prof_p_19_3_0_0_0
def p_19_3_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_3_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_3_0_0_0_seedTab (i : ℕ) : Mass := p_19_3_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_0_0_0.cutWeight 0) i k = p_19_3_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_3_0_0_0.cutWeight 0) p_19_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_0_0_0_seedLimit_eq : p_19_3_0_0_0.seedLimit = (1223534202627 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_3_0_0_0.cutWeight 0) p_19_3_0_0_0.history p_19_3_0_0_0_seedTab p_19_3_0_0_0_seedRun]
  decide +kernel

private def p_19_3_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_3_0_0_0_pointTab (i : ℕ) : Mass := p_19_3_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_0_0_0.cutWeight 2) i k = p_19_3_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_3_0_0_0.cutWeight 2) p_19_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_0_0_0_pointLimit_eq : p_19_3_0_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_3_0_0_0.cutWeight 2) (fun _ => p_19_3_0_0_0.initialMass) p_19_3_0_0_0_pointTab p_19_3_0_0_0_pointRun]
  decide +kernel

theorem p_19_3_0_0_0_valid : p_19_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_0_0_0

section Prof_p_19_3_1_0_0
def p_19_3_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_3_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_3_1_0_0_seedTab (i : ℕ) : Mass := p_19_3_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_1_0_0.cutWeight 0) i k = p_19_3_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_3_1_0_0.cutWeight 0) p_19_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_1_0_0_seedLimit_eq : p_19_3_1_0_0.seedLimit = (1219774471379 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_3_1_0_0.cutWeight 0) p_19_3_1_0_0.history p_19_3_1_0_0_seedTab p_19_3_1_0_0_seedRun]
  decide +kernel

private def p_19_3_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_3_1_0_0_pointTab (i : ℕ) : Mass := p_19_3_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_1_0_0.cutWeight 2) i k = p_19_3_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_3_1_0_0.cutWeight 2) p_19_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_1_0_0_pointLimit_eq : p_19_3_1_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_3_1_0_0.cutWeight 2) (fun _ => p_19_3_1_0_0.initialMass) p_19_3_1_0_0_pointTab p_19_3_1_0_0_pointRun]
  decide +kernel

theorem p_19_3_1_0_0_valid : p_19_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_1_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_1_0_0

section Prof_p_19_3_2_0_0
def p_19_3_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_3_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_3_2_0_0_seedTab (i : ℕ) : Mass := p_19_3_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_2_0_0.cutWeight 0) i k = p_19_3_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_3_2_0_0.cutWeight 0) p_19_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_2_0_0_seedLimit_eq : p_19_3_2_0_0.seedLimit = (1185321038587 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_3_2_0_0.cutWeight 0) p_19_3_2_0_0.history p_19_3_2_0_0_seedTab p_19_3_2_0_0_seedRun]
  decide +kernel

private def p_19_3_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_3_2_0_0_pointTab (i : ℕ) : Mass := p_19_3_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_2_0_0.cutWeight 2) i k = p_19_3_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_3_2_0_0.cutWeight 2) p_19_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_2_0_0_pointLimit_eq : p_19_3_2_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_3_2_0_0.cutWeight 2) (fun _ => p_19_3_2_0_0.initialMass) p_19_3_2_0_0_pointTab p_19_3_2_0_0_pointRun]
  decide +kernel

theorem p_19_3_2_0_0_valid : p_19_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_2_0_0

section Prof_p_19_3_3_0_0
def p_19_3_3_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_19_3_3_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_19_3_3_0_0_seedTab (i : ℕ) : Mass := p_19_3_3_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_19_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_3_0_0.cutWeight 0) i k = p_19_3_3_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_19_3_3_0_0.cutWeight 0) p_19_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_3_3_0_0_seedLimit_eq : p_19_3_3_0_0.seedLimit = (1181561307339 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_19_3_3_0_0.cutWeight 0) p_19_3_3_0_0.history p_19_3_3_0_0_seedTab p_19_3_3_0_0_seedRun]
  decide +kernel

private def p_19_3_3_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_19_3_3_0_0_pointTab (i : ℕ) : Mass := p_19_3_3_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_19_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_3_3_0_0.cutWeight 2) i k = p_19_3_3_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_19_3_3_0_0.cutWeight 2) p_19_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_3_3_0_0_pointLimit_eq : p_19_3_3_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_19_3_3_0_0.cutWeight 2) (fun _ => p_19_3_3_0_0.initialMass) p_19_3_3_0_0_pointTab p_19_3_3_0_0_pointRun]
  decide +kernel

theorem p_19_3_3_0_0_valid : p_19_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_3_3_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_3_3_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_1_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := p_1_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = 948516047 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]
  decide +kernel

private def p_1_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := p_1_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 251587978974 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]
  decide +kernel

theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_1_1_0_0_0
def p_1_1_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 151872, 685386, 4260206],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_1_1_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_1_1_0_0_0_seedTab (i : ℕ) : Mass := p_1_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 0) i k = p_1_1_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_seedLimit_eq : p_1_1_0_0_0.seedLimit = 943224943 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 0) p_1_1_0_0_0.history p_1_1_0_0_0_seedTab p_1_1_0_0_0_seedRun]
  decide +kernel

private def p_1_1_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_1_1_0_0_0_pointTab (i : ℕ) : Mass := p_1_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_1_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_0_0_0.cutWeight 2) i k = p_1_1_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_1_1_0_0_0.cutWeight 2) p_1_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_0_0_0_pointLimit_eq : p_1_1_0_0_0.pointLimit = 242690058558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_1_1_0_0_0.cutWeight 2) (fun _ => p_1_1_0_0_0.initialMass) p_1_1_0_0_0_pointTab p_1_1_0_0_0_pointRun]
  decide +kernel

theorem p_1_1_0_0_0_valid : p_1_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_1_0_0_0 [some 0, some 0, some 0, none, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_0_0_0

section Prof_p_1_1_1_0_0
def p_1_1_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![8869, 146870, 685386, 4137050],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_1_1_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_1_1_1_0_0_seedTab (i : ℕ) : Mass := p_1_1_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 0) i k = p_1_1_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_seedLimit_eq : p_1_1_1_0_0.seedLimit = 940621251 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 0) p_1_1_1_0_0.history p_1_1_1_0_0_seedTab p_1_1_1_0_0_seedRun]
  decide +kernel

private def p_1_1_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_1_1_1_0_0_pointTab (i : ℕ) : Mass := p_1_1_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_1_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_1_1_0_0.cutWeight 2) i k = p_1_1_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_1_1_1_0_0.cutWeight 2) p_1_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_1_1_0_0_pointLimit_eq : p_1_1_1_0_0.pointLimit = 238311493290 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_1_1_1_0_0.cutWeight 2) (fun _ => p_1_1_1_0_0.initialMass) p_1_1_1_0_0_pointTab p_1_1_1_0_0_pointRun]
  decide +kernel

theorem p_1_1_1_0_0_valid : p_1_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_1_1_0_0 [some 0, some 0, some 0, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_1_1_0_0

section Prof_p_28_12_12_0_0
def p_28_12_12_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_28_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_28_12_12_0_0_seedTab (i : ℕ) : Mass := p_28_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 0) i k = p_28_12_12_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_12_12_0_0_seedLimit_eq : p_28_12_12_0_0.seedLimit = (1266549674579 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_28_12_12_0_0.cutWeight 0) p_28_12_12_0_0.history p_28_12_12_0_0_seedTab p_28_12_12_0_0_seedRun]
  decide +kernel

private def p_28_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_28_12_12_0_0_pointTab (i : ℕ) : Mass := p_28_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_12_12_0_0.cutWeight 2) i k = p_28_12_12_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_28_12_12_0_0.cutWeight 2) p_28_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_12_12_0_0_pointLimit_eq : p_28_12_12_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_28_12_12_0_0.cutWeight 2) (fun _ => p_28_12_12_0_0.initialMass) p_28_12_12_0_0_pointTab p_28_12_12_0_0_pointRun]
  decide +kernel

theorem p_28_12_12_0_0_valid : p_28_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_12_12_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_12_12_0_0

section Prof_p_28_28_12_0_0
def p_28_28_12_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_28_28_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_28_28_12_0_0_seedTab (i : ℕ) : Mass := p_28_28_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 0) i k = p_28_28_12_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_12_0_0_seedLimit_eq : p_28_28_12_0_0.seedLimit = (2527470390403 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_28_28_12_0_0.cutWeight 0) p_28_28_12_0_0.history p_28_28_12_0_0_seedTab p_28_28_12_0_0_seedRun]
  decide +kernel

private def p_28_28_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_28_28_12_0_0_pointTab (i : ℕ) : Mass := p_28_28_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_12_0_0.cutWeight 2) i k = p_28_28_12_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_28_28_12_0_0.cutWeight 2) p_28_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_12_0_0_pointLimit_eq : p_28_28_12_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_28_28_12_0_0.cutWeight 2) (fun _ => p_28_28_12_0_0.initialMass) p_28_28_12_0_0_pointTab p_28_28_12_0_0_pointRun]
  decide +kernel

theorem p_28_28_12_0_0_valid : p_28_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_12_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_12_0_0

section Prof_p_28_28_28_0_0
def p_28_28_28_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_28_28_28_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_28_28_28_0_0_seedTab (i : ℕ) : Mass := p_28_28_28_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 0) i k = p_28_28_28_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0_seedTab (by decide) (by decide +kernel)
theorem p_28_28_28_0_0_seedLimit_eq : p_28_28_28_0_0.seedLimit = (2523756480263 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_28_28_28_0_0.cutWeight 0) p_28_28_28_0_0.history p_28_28_28_0_0_seedTab p_28_28_28_0_0_seedRun]
  decide +kernel

private def p_28_28_28_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_28_28_28_0_0_pointTab (i : ℕ) : Mass := p_28_28_28_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_28_28_28_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_28_28_28_0_0.cutWeight 2) i k = p_28_28_28_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_28_28_28_0_0.cutWeight 2) p_28_28_28_0_0_pointTab (by decide) (by decide +kernel)
theorem p_28_28_28_0_0_pointLimit_eq : p_28_28_28_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_28_28_28_0_0.cutWeight 2) (fun _ => p_28_28_28_0_0.initialMass) p_28_28_28_0_0_pointTab p_28_28_28_0_0_pointRun]
  decide +kernel

theorem p_28_28_28_0_0_valid : p_28_28_28_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_28_28_28_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_28_28_28_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_28_28_28_0_0

section Prof_p_29_12_12_0_0
def p_29_12_12_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_29_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_29_12_12_0_0_seedTab (i : ℕ) : Mass := p_29_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 0) i k = p_29_12_12_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_12_12_0_0_seedLimit_eq : p_29_12_12_0_0.seedLimit = (1259332441283 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_29_12_12_0_0.cutWeight 0) p_29_12_12_0_0.history p_29_12_12_0_0_seedTab p_29_12_12_0_0_seedRun]
  decide +kernel

private def p_29_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_29_12_12_0_0_pointTab (i : ℕ) : Mass := p_29_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_12_12_0_0.cutWeight 2) i k = p_29_12_12_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_29_12_12_0_0.cutWeight 2) p_29_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_12_12_0_0_pointLimit_eq : p_29_12_12_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_29_12_12_0_0.cutWeight 2) (fun _ => p_29_12_12_0_0.initialMass) p_29_12_12_0_0_pointTab p_29_12_12_0_0_pointRun]
  decide +kernel

theorem p_29_12_12_0_0_valid : p_29_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_12_12_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_12_12_0_0

section Prof_p_29_28_12_0_0
def p_29_28_12_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 151872, 685386, 4492512],
    ![9354, 151872, 685386, 4196952],
    ![8869, 146870, 685386, 4196952],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_29_28_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_29_28_12_0_0_seedTab (i : ℕ) : Mass := p_29_28_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 0) i k = p_29_28_12_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_28_12_0_0_seedLimit_eq : p_29_28_12_0_0.seedLimit = (2513035923811 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_29_28_12_0_0.cutWeight 0) p_29_28_12_0_0.history p_29_28_12_0_0_seedTab p_29_28_12_0_0_seedRun]
  decide +kernel

private def p_29_28_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_29_28_12_0_0_pointTab (i : ℕ) : Mass := p_29_28_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_28_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_28_12_0_0.cutWeight 2) i k = p_29_28_12_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_29_28_12_0_0.cutWeight 2) p_29_28_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_28_12_0_0_pointLimit_eq : p_29_28_12_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_29_28_12_0_0.cutWeight 2) (fun _ => p_29_28_12_0_0.initialMass) p_29_28_12_0_0_pointTab p_29_28_12_0_0_pointRun]
  decide +kernel

theorem p_29_28_12_0_0_valid : p_29_28_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_28_12_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_28_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_28_12_0_0

section Prof_p_29_29_13_0_0
def p_29_29_13_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![8869, 146870, 685386, 4137050],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def p_29_29_13_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_29_29_13_0_0_seedTab (i : ℕ) : Mass := p_29_29_13_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 0) i k = p_29_29_13_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_13_0_0_seedLimit_eq : p_29_29_13_0_0.seedLimit = (2490235752963 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_29_29_13_0_0.cutWeight 0) p_29_29_13_0_0.history p_29_29_13_0_0_seedTab p_29_29_13_0_0_seedRun]
  decide +kernel

private def p_29_29_13_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def p_29_29_13_0_0_pointTab (i : ℕ) : Mass := p_29_29_13_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_29_13_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_13_0_0.cutWeight 2) i k = p_29_29_13_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_29_29_13_0_0.cutWeight 2) p_29_29_13_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_13_0_0_pointLimit_eq : p_29_29_13_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_29_29_13_0_0.cutWeight 2) (fun _ => p_29_29_13_0_0.initialMass) p_29_29_13_0_0_pointTab p_29_29_13_0_0_pointRun]
  decide +kernel

theorem p_29_29_13_0_0_valid : p_29_29_13_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_13_0_0 [some 0, some 0, some 0, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_13_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_13_0_0

section Prof_p_29_29_29_0_0
def p_29_29_29_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![9354, 151872, 685386, 4137050],
    ![8869, 146870, 685386, 4137050],
    ![3154, 47727, 308514, 1738681],
    ![2692, 45336, 305030, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_29_29_29_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 403, 117, 0],
  ![9852, 403, 117, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 806, 234, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_29_29_29_0_0_seedTab (i : ℕ) : Mass := p_29_29_29_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 0) i k = p_29_29_29_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem p_29_29_29_0_0_seedLimit_eq : p_29_29_29_0_0.seedLimit = (2486521842823 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_29_29_29_0_0.cutWeight 0) p_29_29_29_0_0.history p_29_29_29_0_0_seedTab p_29_29_29_0_0_seedRun]
  decide +kernel

private def p_29_29_29_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 520],
  ![0, 0, 9852, 520],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1040],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_29_29_29_0_0_pointTab (i : ℕ) : Mass := p_29_29_29_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_29_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_29_29_29_0_0.cutWeight 2) i k = p_29_29_29_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_29_29_29_0_0.cutWeight 2) p_29_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem p_29_29_29_0_0_pointLimit_eq : p_29_29_29_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_29_29_29_0_0.cutWeight 2) (fun _ => p_29_29_29_0_0.initialMass) p_29_29_29_0_0_pointTab p_29_29_29_0_0_pointRun]
  decide +kernel

theorem p_29_29_29_0_0_valid : p_29_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_29_29_29_0_0 [some 0, some 0, some 0, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_29_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_29_29_29_0_0

section Prof_p_2_0_0_0_0
def p_2_0_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_2_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_2_0_0_0_0_seedTab (i : ℕ) : Mass := p_2_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_0_0_0_0.cutWeight 0) i k = p_2_0_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_2_0_0_0_0.cutWeight 0) p_2_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_0_0_0_0_seedLimit_eq : p_2_0_0_0_0.seedLimit = 908620789 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_2_0_0_0_0.cutWeight 0) p_2_0_0_0_0.history p_2_0_0_0_0_seedTab p_2_0_0_0_0_seedRun]
  decide +kernel

private def p_2_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_2_0_0_0_0_pointTab (i : ℕ) : Mass := p_2_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_2_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_0_0_0_0.cutWeight 2) i k = p_2_0_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_2_0_0_0_0.cutWeight 2) p_2_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_0_0_0_0_pointLimit_eq : p_2_0_0_0_0.pointLimit = 259993134810 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_2_0_0_0_0.cutWeight 2) (fun _ => p_2_0_0_0_0.initialMass) p_2_0_0_0_0_pointTab p_2_0_0_0_0_pointRun]
  decide +kernel

theorem p_2_0_0_0_0_valid : p_2_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_0_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_0_0_0_0

section Prof_p_2_2_0_0_0
def p_2_2_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_2_2_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_2_2_0_0_0_seedTab (i : ℕ) : Mass := p_2_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 0) i k = p_2_2_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_seedLimit_eq : p_2_2_0_0_0.seedLimit = 865153261 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 0) p_2_2_0_0_0.history p_2_2_0_0_0_seedTab p_2_2_0_0_0_seedRun]
  decide +kernel

private def p_2_2_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_2_2_0_0_0_pointTab (i : ℕ) : Mass := p_2_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_2_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_0_0_0.cutWeight 2) i k = p_2_2_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_2_2_0_0_0.cutWeight 2) p_2_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_0_0_0_pointLimit_eq : p_2_2_0_0_0.pointLimit = 259993134810 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_2_2_0_0_0.cutWeight 2) (fun _ => p_2_2_0_0_0.initialMass) p_2_2_0_0_0_pointTab p_2_2_0_0_0_pointRun]
  decide +kernel

theorem p_2_2_0_0_0_valid : p_2_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_2_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_0_0_0

section Prof_p_2_2_2_0_0
def p_2_2_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_2_2_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_2_2_2_0_0_seedTab (i : ℕ) : Mass := p_2_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 0) i k = p_2_2_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_seedLimit_eq : p_2_2_2_0_0.seedLimit = 838689851 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 0) p_2_2_2_0_0.history p_2_2_2_0_0_seedTab p_2_2_2_0_0_seedRun]
  decide +kernel

private def p_2_2_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_2_2_2_0_0_pointTab (i : ℕ) : Mass := p_2_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_2_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_2_2_2_0_0.cutWeight 2) i k = p_2_2_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_2_2_2_0_0.cutWeight 2) p_2_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_2_2_2_0_0_pointLimit_eq : p_2_2_2_0_0.pointLimit = 259993134810 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_2_2_2_0_0.cutWeight 2) (fun _ => p_2_2_2_0_0.initialMass) p_2_2_2_0_0_pointTab p_2_2_2_0_0_pointRun]
  decide +kernel

theorem p_2_2_2_0_0_valid : p_2_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_2_2_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_2_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_2_2_2_0_0

section Prof_p_30_12_12_0_0
def p_30_12_12_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 8146⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_30_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 1066, 310, 0],
  ![16732, 1066, 310, 0],
  ![16732, 1066, 310, 0],
  ![16732, 1066, 310, 0],
  ![16732, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_30_12_12_0_0_seedTab (i : ℕ) : Mass := p_30_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_12_12_0_0.cutWeight 0) i k = p_30_12_12_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_30_12_12_0_0.cutWeight 0) p_30_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_12_12_0_0_seedLimit_eq : p_30_12_12_0_0.seedLimit = (1201260199387 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_30_12_12_0_0.cutWeight 0) p_30_12_12_0_0.history p_30_12_12_0_0_seedTab p_30_12_12_0_0_seedRun]
  decide +kernel

private def p_30_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1376],
  ![0, 0, 16732, 1376],
  ![0, 0, 16732, 1376],
  ![0, 0, 16732, 1376],
  ![0, 0, 16732, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_30_12_12_0_0_pointTab (i : ℕ) : Mass := p_30_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_30_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_12_12_0_0.cutWeight 2) i k = p_30_12_12_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_30_12_12_0_0.cutWeight 2) p_30_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_12_12_0_0_pointLimit_eq : p_30_12_12_0_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_30_12_12_0_0.cutWeight 2) (fun _ => p_30_12_12_0_0.initialMass) p_30_12_12_0_0_pointTab p_30_12_12_0_0_pointRun]
  decide +kernel

theorem p_30_12_12_0_0_valid : p_30_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_12_12_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_12_12_0_0

section Prof_p_31_12_12_0_0
def p_31_12_12_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def p_31_12_12_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 1066, 310, 0],
  ![16732, 1066, 310, 0],
  ![16732, 1066, 310, 0],
  ![16732, 1066, 310, 0],
  ![16732, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_31_12_12_0_0_seedTab (i : ℕ) : Mass := p_31_12_12_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 0) i k = p_31_12_12_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_12_12_0_0_seedLimit_eq : p_31_12_12_0_0.seedLimit = (1194042966091 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_31_12_12_0_0.cutWeight 0) p_31_12_12_0_0.history p_31_12_12_0_0_seedTab p_31_12_12_0_0_seedRun]
  decide +kernel

private def p_31_12_12_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1376],
  ![0, 0, 16732, 1376],
  ![0, 0, 16732, 1376],
  ![0, 0, 16732, 1376],
  ![0, 0, 16732, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def p_31_12_12_0_0_pointTab (i : ℕ) : Mass := p_31_12_12_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_12_12_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_12_12_0_0.cutWeight 2) i k = p_31_12_12_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_31_12_12_0_0.cutWeight 2) p_31_12_12_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_12_12_0_0_pointLimit_eq : p_31_12_12_0_0.pointLimit = 240942813654 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_31_12_12_0_0.cutWeight 2) (fun _ => p_31_12_12_0_0.initialMass) p_31_12_12_0_0_pointTab p_31_12_12_0_0_pointRun]
  decide +kernel

theorem p_31_12_12_0_0_valid : p_31_12_12_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_12_12_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_12_12_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_12_12_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def p_31_31_31_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![15636, 1066, 310, 0],
  ![15636, 1066, 310, 0],
  ![15636, 1066, 310, 0],
  ![15636, 1066, 310, 0],
  ![15636, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := p_31_31_31_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (2147365802647 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]
  decide +kernel

private def p_31_31_31_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 15636, 1376],
  ![0, 0, 15636, 1376],
  ![0, 0, 15636, 1376],
  ![0, 0, 15636, 1376],
  ![0, 0, 15636, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := p_31_31_31_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]
  decide +kernel

theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_3_0_0_0_0
def p_3_0_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_0_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_0_0_0_0_seedTab (i : ℕ) : Mass := p_3_0_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_0_0_0_0.cutWeight 0) i k = p_3_0_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_0_0_0_0.cutWeight 0) p_3_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_0_0_0_0_seedLimit_eq : p_3_0_0_0_0.seedLimit = 903622705 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_0_0_0_0.cutWeight 0) p_3_0_0_0_0.history p_3_0_0_0_0_seedTab p_3_0_0_0_0_seedRun]
  decide +kernel

private def p_3_0_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_0_0_0_0_pointTab (i : ℕ) : Mass := p_3_0_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_0_0_0_0.cutWeight 2) i k = p_3_0_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_0_0_0_0.cutWeight 2) p_3_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_0_0_0_0_pointLimit_eq : p_3_0_0_0_0.pointLimit = 251587978974 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_0_0_0_0.cutWeight 2) (fun _ => p_3_0_0_0_0.initialMass) p_3_0_0_0_0_pointTab p_3_0_0_0_0_pointRun]
  decide +kernel

theorem p_3_0_0_0_0_valid : p_3_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_0_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_0_0_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_1_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := p_3_1_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = 898331601 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]
  decide +kernel

private def p_3_1_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := p_3_1_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 242690058558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]
  decide +kernel

theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_3_1_1_0_0
def p_3_1_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_1_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_1_1_0_0_seedTab (i : ℕ) : Mass := p_3_1_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_1_0_0.cutWeight 0) i k = p_3_1_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_1_1_0_0.cutWeight 0) p_3_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_1_0_0_seedLimit_eq : p_3_1_1_0_0.seedLimit = 895727909 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_1_1_0_0.cutWeight 0) p_3_1_1_0_0.history p_3_1_1_0_0_seedTab p_3_1_1_0_0_seedRun]
  decide +kernel

private def p_3_1_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_1_1_0_0_pointTab (i : ℕ) : Mass := p_3_1_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_1_0_0.cutWeight 2) i k = p_3_1_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_1_1_0_0.cutWeight 2) p_3_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_1_0_0_pointLimit_eq : p_3_1_1_0_0.pointLimit = 238311493290 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_1_1_0_0.cutWeight 2) (fun _ => p_3_1_1_0_0.initialMass) p_3_1_1_0_0_pointTab p_3_1_1_0_0_pointRun]
  decide +kernel

theorem p_3_1_1_0_0_valid : p_3_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_1_1_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_1_0_0

section Prof_p_3_2_0_0_0
def p_3_2_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_2_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_2_0_0_0_seedTab (i : ℕ) : Mass := p_3_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_0_0_0.cutWeight 0) i k = p_3_2_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_2_0_0_0.cutWeight 0) p_3_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_2_0_0_0_seedLimit_eq : p_3_2_0_0_0.seedLimit = 860155177 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_2_0_0_0.cutWeight 0) p_3_2_0_0_0.history p_3_2_0_0_0_seedTab p_3_2_0_0_0_seedRun]
  decide +kernel

private def p_3_2_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_2_0_0_0_pointTab (i : ℕ) : Mass := p_3_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_0_0_0.cutWeight 2) i k = p_3_2_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_2_0_0_0.cutWeight 2) p_3_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_2_0_0_0_pointLimit_eq : p_3_2_0_0_0.pointLimit = 251587978974 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_2_0_0_0.cutWeight 2) (fun _ => p_3_2_0_0_0.initialMass) p_3_2_0_0_0_pointTab p_3_2_0_0_0_pointRun]
  decide +kernel

theorem p_3_2_0_0_0_valid : p_3_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_2_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_2_0_0_0

section Prof_p_3_2_2_0_0
def p_3_2_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 6952⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 200381, 922458, 4510478],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_2_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_2_2_0_0_seedTab (i : ℕ) : Mass := p_3_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_2_0_0.cutWeight 0) i k = p_3_2_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_2_2_0_0.cutWeight 0) p_3_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_2_2_0_0_seedLimit_eq : p_3_2_2_0_0.seedLimit = 833691767 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_2_2_0_0.cutWeight 0) p_3_2_2_0_0.history p_3_2_2_0_0_seedTab p_3_2_2_0_0_seedRun]
  decide +kernel

private def p_3_2_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_2_2_0_0_pointTab (i : ℕ) : Mass := p_3_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_2_2_0_0.cutWeight 2) i k = p_3_2_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_2_2_0_0.cutWeight 2) p_3_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_2_2_0_0_pointLimit_eq : p_3_2_2_0_0.pointLimit = 251587978974 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_2_2_0_0.cutWeight 2) (fun _ => p_3_2_2_0_0.initialMass) p_3_2_2_0_0_pointTab p_3_2_2_0_0_pointRun]
  decide +kernel

theorem p_3_2_2_0_0_valid : p_3_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_2_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_2_2_0_0

section Prof_p_3_3_0_0_0
def p_3_3_0_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_3_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_3_0_0_0_seedTab (i : ℕ) : Mass := p_3_3_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_0_0_0.cutWeight 0) i k = p_3_3_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_3_0_0_0.cutWeight 0) p_3_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_0_0_0_seedLimit_eq : p_3_3_0_0_0.seedLimit = 854864073 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_3_0_0_0.cutWeight 0) p_3_3_0_0_0.history p_3_3_0_0_0_seedTab p_3_3_0_0_0_seedRun]
  decide +kernel

private def p_3_3_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_3_0_0_0_pointTab (i : ℕ) : Mass := p_3_3_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_0_0_0.cutWeight 2) i k = p_3_3_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_3_0_0_0.cutWeight 2) p_3_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_0_0_0_pointLimit_eq : p_3_3_0_0_0.pointLimit = 242690058558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_3_0_0_0.cutWeight 2) (fun _ => p_3_3_0_0_0.initialMass) p_3_3_0_0_0_pointTab p_3_3_0_0_0_pointRun]
  decide +kernel

theorem p_3_3_0_0_0_valid : p_3_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_0_0_0

section Prof_p_3_3_1_0_0
def p_3_3_1_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_3_1_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_3_1_0_0_seedTab (i : ℕ) : Mass := p_3_3_1_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_1_0_0.cutWeight 0) i k = p_3_3_1_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_3_1_0_0.cutWeight 0) p_3_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_1_0_0_seedLimit_eq : p_3_3_1_0_0.seedLimit = 852260381 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_3_1_0_0.cutWeight 0) p_3_3_1_0_0.history p_3_3_1_0_0_seedTab p_3_3_1_0_0_seedRun]
  decide +kernel

private def p_3_3_1_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_3_1_0_0_pointTab (i : ℕ) : Mass := p_3_3_1_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_1_0_0.cutWeight 2) i k = p_3_3_1_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_3_1_0_0.cutWeight 2) p_3_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_1_0_0_pointLimit_eq : p_3_3_1_0_0.pointLimit = 238311493290 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_3_1_0_0.cutWeight 2) (fun _ => p_3_3_1_0_0.initialMass) p_3_3_1_0_0_pointTab p_3_3_1_0_0_pointRun]
  decide +kernel

theorem p_3_3_1_0_0_valid : p_3_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_1_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_1_0_0

section Prof_p_3_3_2_0_0
def p_3_3_2_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_3_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_3_2_0_0_seedTab (i : ℕ) : Mass := p_3_3_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 0) i k = p_3_3_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_2_0_0_seedLimit_eq : p_3_3_2_0_0.seedLimit = 828400663 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_3_2_0_0.cutWeight 0) p_3_3_2_0_0.history p_3_3_2_0_0_seedTab p_3_3_2_0_0_seedRun]
  decide +kernel

private def p_3_3_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_3_2_0_0_pointTab (i : ℕ) : Mass := p_3_3_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_2_0_0.cutWeight 2) i k = p_3_3_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_3_2_0_0.cutWeight 2) p_3_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_2_0_0_pointLimit_eq : p_3_3_2_0_0.pointLimit = 242690058558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_3_2_0_0.cutWeight 2) (fun _ => p_3_3_2_0_0.initialMass) p_3_3_2_0_0_pointTab p_3_3_2_0_0_pointRun]
  decide +kernel

theorem p_3_3_2_0_0_valid : p_3_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_2_0_0

section Prof_p_3_3_3_0_0
def p_3_3_3_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def p_3_3_3_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def p_3_3_3_0_0_seedTab (i : ℕ) : Mass := p_3_3_3_0_0_seedTabList.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 0) i k = p_3_3_3_0_0_seedTab i k :=
  running_eq_table_fast 25 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_3_3_0_0_seedLimit_eq : p_3_3_3_0_0.seedLimit = 825796971 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (p_3_3_3_0_0.cutWeight 0) p_3_3_3_0_0.history p_3_3_3_0_0_seedTab p_3_3_3_0_0_seedRun]
  decide +kernel

private def p_3_3_3_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def p_3_3_3_0_0_pointTab (i : ℕ) : Mass := p_3_3_3_0_0_pointTabList.getD i (fun _ => 0)
private theorem p_3_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_3_3_0_0.cutWeight 2) i k = p_3_3_3_0_0_pointTab i k :=
  running_eq_table_fast 25 (p_3_3_3_0_0.cutWeight 2) p_3_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_3_3_0_0_pointLimit_eq : p_3_3_3_0_0.pointLimit = 238311493290 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (p_3_3_3_0_0.cutWeight 2) (fun _ => p_3_3_3_0_0.initialMass) p_3_3_3_0_0_pointTab p_3_3_3_0_0_pointRun]
  decide +kernel

theorem p_3_3_3_0_0_valid : p_3_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_3_3_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_3_3_0_0

section Prof_pk1_18_0_0_0
def pk1_18_0_0_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8366⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 206037, 953566, 4790450],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7769, 70832, 438686],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def pk1_18_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_18_0_0_0_seedTab (i : ℕ) : Mass := pk1_18_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 0) i k = pk1_18_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_0_0_0_seedLimit_eq : pk1_18_0_0_0.seedLimit = (1302488709011 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_18_0_0_0.cutWeight 0) pk1_18_0_0_0.history pk1_18_0_0_0_seedTab pk1_18_0_0_0_seedRun]
  decide +kernel

private def pk1_18_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_18_0_0_0_pointTab (i : ℕ) : Mass := pk1_18_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_18_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_0_0_0.cutWeight 2) i k = pk1_18_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_18_0_0_0.cutWeight 2) pk1_18_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_0_0_0_pointLimit_eq : pk1_18_0_0_0.pointLimit = 250537671850 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_18_0_0_0.cutWeight 2) (fun _ => pk1_18_0_0_0.initialMass) pk1_18_0_0_0_pointTab pk1_18_0_0_0_pointRun]
  decide +kernel

theorem pk1_18_0_0_0_valid : pk1_18_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_0_0_0

section Prof_pk1_18_16_16_0
def pk1_18_16_16_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8366⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 206037, 953566, 4790450],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk1_18_16_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_18_16_16_0_seedTab (i : ℕ) : Mass := pk1_18_16_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 0) i k = pk1_18_16_16_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_16_16_0_seedLimit_eq : pk1_18_16_16_0.seedLimit = (2584131974359 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_18_16_16_0.cutWeight 0) pk1_18_16_16_0.history pk1_18_16_16_0_seedTab pk1_18_16_16_0_seedRun]
  decide +kernel

private def pk1_18_16_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_18_16_16_0_pointTab (i : ℕ) : Mass := pk1_18_16_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_18_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_16_16_0.cutWeight 2) i k = pk1_18_16_16_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_18_16_16_0.cutWeight 2) pk1_18_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_16_16_0_pointLimit_eq : pk1_18_16_16_0.pointLimit = 250537671850 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_18_16_16_0.cutWeight 2) (fun _ => pk1_18_16_16_0.initialMass) pk1_18_16_16_0_pointTab pk1_18_16_16_0_pointRun]
  decide +kernel

theorem pk1_18_16_16_0_valid : pk1_18_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_16_16_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_16_16_0

section Prof_pk1_18_18_16_0
def pk1_18_18_16_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8146⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk1_18_18_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_18_18_16_0_seedTab (i : ℕ) : Mass := pk1_18_18_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 0) i k = pk1_18_18_16_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_16_0_seedLimit_eq : pk1_18_18_16_0.seedLimit = (2455938136535 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_18_18_16_0.cutWeight 0) pk1_18_18_16_0.history pk1_18_18_16_0_seedTab pk1_18_18_16_0_seedRun]
  decide +kernel

private def pk1_18_18_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_18_18_16_0_pointTab (i : ℕ) : Mass := pk1_18_18_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_18_18_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_16_0.cutWeight 2) i k = pk1_18_18_16_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_18_18_16_0.cutWeight 2) pk1_18_18_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_16_0_pointLimit_eq : pk1_18_18_16_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_18_18_16_0.cutWeight 2) (fun _ => pk1_18_18_16_0.initialMass) pk1_18_18_16_0_pointTab pk1_18_18_16_0_pointRun]
  decide +kernel

theorem pk1_18_18_16_0_valid : pk1_18_18_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_16_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_16_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8146⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 7007, 70832, 438686],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk1_18_18_18_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![48728, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := pk1_18_18_18_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (2379511808455 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]
  decide +kernel

private def pk1_18_18_18_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := pk1_18_18_18_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]
  decide +kernel

theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_2_0_0_0
def pk1_2_0_0_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8366⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 206037, 953566, 4790450],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def pk1_2_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def pk1_2_0_0_0_seedTab (i : ℕ) : Mass := pk1_2_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 0) i k = pk1_2_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_0_0_0_seedLimit_eq : pk1_2_0_0_0.seedLimit = 909541709 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_2_0_0_0.cutWeight 0) pk1_2_0_0_0.history pk1_2_0_0_0_seedTab pk1_2_0_0_0_seedRun]
  decide +kernel

private def pk1_2_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def pk1_2_0_0_0_pointTab (i : ℕ) : Mass := pk1_2_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_0_0_0.cutWeight 2) i k = pk1_2_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_2_0_0_0.cutWeight 2) pk1_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_0_0_0_pointLimit_eq : pk1_2_0_0_0.pointLimit = 261541823490 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_2_0_0_0.cutWeight 2) (fun _ => pk1_2_0_0_0.initialMass) pk1_2_0_0_0_pointTab pk1_2_0_0_0_pointRun]
  decide +kernel

theorem pk1_2_0_0_0_valid : pk1_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_0_0_0

section Prof_pk1_2_2_0_0
def pk1_2_2_0_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8146⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def pk1_2_2_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def pk1_2_2_0_0_seedTab (i : ℕ) : Mass := pk1_2_2_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 0) i k = pk1_2_2_0_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_seedLimit_eq : pk1_2_2_0_0.seedLimit = 865153261 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 0) pk1_2_2_0_0.history pk1_2_2_0_0_seedTab pk1_2_2_0_0_seedRun]
  decide +kernel

private def pk1_2_2_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def pk1_2_2_0_0_pointTab (i : ℕ) : Mass := pk1_2_2_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_2_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_0_0.cutWeight 2) i k = pk1_2_2_0_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_2_2_0_0.cutWeight 2) pk1_2_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_0_0_pointLimit_eq : pk1_2_2_0_0.pointLimit = 259993134810 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_2_2_0_0.cutWeight 2) (fun _ => pk1_2_2_0_0.initialMass) pk1_2_2_0_0_pointTab pk1_2_2_0_0_pointRun]
  decide +kernel

theorem pk1_2_2_0_0_valid : pk1_2_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_0_0

section Prof_pk1_2_2_2_0
def pk1_2_2_2_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8146⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 13218⟩, ⟨913, 1271, 286, 24364⟩, ⟨2748, 3831, 861, 72180⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 29933, 259728, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1692, 25619, 222441, 1170587],
    ![1283, 24039, 211046, 1170587],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 908341],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![1175, 18974, 155479, 829562],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![736, 10821, 97620, 438686],
    ![508, 8385, 70832, 438686],
    ![384, 8385, 70832, 438686],
    ![287, 8214, 70832, 438686],
    ![287, (8110489 / 1444 : ℚ), 48782, 318036],
    ![(1504741 / 5776 : ℚ), (8110489 / 1444 : ℚ), 48782, 318036]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5616

private def pk1_2_2_2_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![13218, 806, 234, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![26436, 1066, 310, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![39654, 1599, 465, 0],
  ![48728, 1970, 572, 0],
  ![48728, 1970, 572, 0],
  ![72180, 2970, 861, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0],
  ![216540, 8910, 2583, 0]
]
private def pk1_2_2_2_0_seedTab (i : ℕ) : Mass := pk1_2_2_2_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 0) i k = pk1_2_2_2_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_seedLimit_eq : pk1_2_2_2_0.seedLimit = 838689851 := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 0) pk1_2_2_2_0.history pk1_2_2_2_0_seedTab pk1_2_2_2_0_seedRun]
  decide +kernel

private def pk1_2_2_2_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 13218, 1040],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 26436, 1376],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 39654, 2064],
  ![0, 0, 48728, 2542],
  ![0, 0, 48728, 2542],
  ![0, 0, 72180, 3831],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493],
  ![0, 0, 216540, 11493]
]
private def pk1_2_2_2_0_pointTab (i : ℕ) : Mass := pk1_2_2_2_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_2_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_2_2_2_0.cutWeight 2) i k = pk1_2_2_2_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_2_2_2_0.cutWeight 2) pk1_2_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_2_2_2_0_pointLimit_eq : pk1_2_2_2_0.pointLimit = 259993134810 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_2_2_2_0.cutWeight 2) (fun _ => pk1_2_2_2_0.initialMass) pk1_2_2_2_0_pointTab pk1_2_2_2_0_pointRun]
  decide +kernel

theorem pk1_2_2_2_0_valid : pk1_2_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_2_2_2_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 5, none, none, none, none, none, none, none, none, some 2, some 2, some 13, none, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 80, some 74, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_2_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_2_2_2_0

section Prof_pk1_30_0_0_0
def pk1_30_0_0_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8366⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 11204⟩, ⟨913, 1271, 286, 20676⟩, ⟨2748, 3831, 861, 61460⟩]
  historyTable := [
    ![17704, 206037, 953566, 4790450],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 26439, 229438, 992227],
    ![1692, 22824, 198193, 992227],
    ![1692, 22824, 198193, 992227],
    ![1283, 21942, 192517, 992227],
    ![1175, 17043, 155479, 769939],
    ![1175, 17043, 155479, 769939],
    ![1175, 17043, 155479, 769939],
    ![1175, 17043, 155479, 703164],
    ![1175, 17043, 155479, 703164],
    ![1175, 17043, 155479, 703164],
    ![1175, 17043, 155479, 703164],
    ![736, 9613, 93754, 419217],
    ![736, 9613, 93754, 419217],
    ![736, 9613, 93754, 419217],
    ![508, 7555, 66187, 389953],
    ![384, 7555, 66187, 389953],
    ![287, 7555, 66187, 389953],
    ![287, (22058827 / 4332 : ℚ), 45779, 284091],
    ![(1504741 / 5776 : ℚ), (22058827 / 4332 : ℚ), 45779, 284091]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 5092

private def pk1_30_0_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![22408, 1066, 310, 0],
  ![22408, 1066, 310, 0],
  ![22408, 1066, 310, 0],
  ![22408, 1066, 310, 0],
  ![22408, 1066, 310, 0],
  ![33612, 1599, 465, 0],
  ![33612, 1599, 465, 0],
  ![33612, 1599, 465, 0],
  ![33612, 1599, 465, 0],
  ![33612, 1599, 465, 0],
  ![41352, 1970, 572, 0],
  ![41352, 1970, 572, 0],
  ![61460, 2970, 861, 0],
  ![184380, 8910, 2583, 0],
  ![184380, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_30_0_0_0_seedTab (i : ℕ) : Mass := pk1_30_0_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 0) i k = pk1_30_0_0_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_0_0_0_seedLimit_eq : pk1_30_0_0_0.seedLimit = (1272207240587 / 1444 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_0_0_0.cutWeight 0) pk1_30_0_0_0.history pk1_30_0_0_0_seedTab pk1_30_0_0_0_seedRun]
  decide +kernel

private def pk1_30_0_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 22408, 1376],
  ![0, 0, 22408, 1376],
  ![0, 0, 22408, 1376],
  ![0, 0, 22408, 1376],
  ![0, 0, 22408, 1376],
  ![0, 0, 33612, 2064],
  ![0, 0, 33612, 2064],
  ![0, 0, 33612, 2064],
  ![0, 0, 33612, 2064],
  ![0, 0, 33612, 2064],
  ![0, 0, 41352, 2542],
  ![0, 0, 41352, 2542],
  ![0, 0, 61460, 3831],
  ![0, 0, 184380, 11493],
  ![0, 0, 184380, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_30_0_0_0_pointTab (i : ℕ) : Mass := pk1_30_0_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_0_0_0.cutWeight 2) i k = pk1_30_0_0_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_30_0_0_0.cutWeight 2) pk1_30_0_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_0_0_0_pointLimit_eq : pk1_30_0_0_0.pointLimit = 250537671850 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_0_0_0.cutWeight 2) (fun _ => pk1_30_0_0_0.initialMass) pk1_30_0_0_0_pointTab pk1_30_0_0_0_pointRun]
  decide +kernel

theorem pk1_30_0_0_0_valid : pk1_30_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_0_0_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 13, some 12, some 2, none, none, none, some 5, none, none, none, none, some 15, some 82, some 78, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_0_0_0

section Prof_pk1_30_16_16_0
def pk1_30_16_16_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8366⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 11204⟩, ⟨913, 1271, 286, 20676⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 206037, 953566, 4790450],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 26439, 229438, 992227],
    ![1692, 22824, 198193, 992227],
    ![1692, 22824, 198193, 992227],
    ![1283, 21942, 192517, 992227],
    ![1175, 17043, 155479, 769939],
    ![1175, 17043, 155479, 769939],
    ![1175, 17043, 155479, 769939],
    ![1175, 17043, 155479, 703164],
    ![1175, 17043, 155479, 703164],
    ![1175, 17043, 155479, 703164],
    ![1175, 17043, 155479, 703164],
    ![736, 9613, 93754, 419217],
    ![736, 9613, 93754, 419217],
    ![736, 9613, 93754, 419217],
    ![508, 7555, 66187, 389953],
    ![384, 7555, 66187, 389953],
    ![287, 7007, 66187, 389953],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk1_30_16_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![22408, 1066, 310, 0],
  ![22408, 1066, 310, 0],
  ![22408, 1066, 310, 0],
  ![22408, 1066, 310, 0],
  ![22408, 1066, 310, 0],
  ![33612, 1599, 465, 0],
  ![33612, 1599, 465, 0],
  ![33612, 1599, 465, 0],
  ![33612, 1599, 465, 0],
  ![33612, 1599, 465, 0],
  ![41352, 1970, 572, 0],
  ![41352, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_30_16_16_0_seedTab (i : ℕ) : Mass := pk1_30_16_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 0) i k = pk1_30_16_16_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_16_16_0_seedLimit_eq : pk1_30_16_16_0.seedLimit = (2525670825719 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_16_16_0.cutWeight 0) pk1_30_16_16_0.history pk1_30_16_16_0_seedTab pk1_30_16_16_0_seedRun]
  decide +kernel

private def pk1_30_16_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 22408, 1376],
  ![0, 0, 22408, 1376],
  ![0, 0, 22408, 1376],
  ![0, 0, 22408, 1376],
  ![0, 0, 22408, 1376],
  ![0, 0, 33612, 2064],
  ![0, 0, 33612, 2064],
  ![0, 0, 33612, 2064],
  ![0, 0, 33612, 2064],
  ![0, 0, 33612, 2064],
  ![0, 0, 41352, 2542],
  ![0, 0, 41352, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_30_16_16_0_pointTab (i : ℕ) : Mass := pk1_30_16_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_16_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_16_16_0.cutWeight 2) i k = pk1_30_16_16_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_30_16_16_0.cutWeight 2) pk1_30_16_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_16_16_0_pointLimit_eq : pk1_30_16_16_0.pointLimit = 250537671850 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_16_16_0.cutWeight 2) (fun _ => pk1_30_16_16_0.initialMass) pk1_30_16_16_0_pointTab pk1_30_16_16_0_pointRun]
  decide +kernel

theorem pk1_30_16_16_0_valid : pk1_30_16_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_16_16_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, some 2, none, some 0, some 0, some 3, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 13, some 12, some 2, none, none, none, some 5, some 5, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_16_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_16_16_0

section Prof_pk1_30_28_16_0
def pk1_30_28_16_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8366⟩, ⟨374, 520, 117, 8366⟩, ⟨494, 688, 155, 9164⟩, ⟨913, 1271, 286, 16934⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 206037, 953566, 4790450],
    ![9354, 137012, 663936, 3814896],
    ![9354, 137012, 663936, 3563916],
    ![8869, 132670, 663936, 3563916],
    ![3154, 42691, 303325, 1476432],
    ![2692, 41043, 303325, 1476432],
    ![2114, 22901, 198756, 811564],
    ![1692, 19993, 173631, 811564],
    ![1692, 19993, 173631, 811564],
    ![1283, 19819, 173631, 811564],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![736, 8388, 87804, 343346],
    ![736, 8388, 87804, 343346],
    ![736, 8388, 87804, 343346],
    ![508, 6713, 60838, 336235],
    ![384, 6713, 60838, 336235],
    ![287, 6713, 60838, 336235],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk1_30_28_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8366, 403, 117, 0],
  ![8366, 403, 117, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![16732, 806, 234, 0],
  ![18328, 1066, 310, 0],
  ![18328, 1066, 310, 0],
  ![18328, 1066, 310, 0],
  ![18328, 1066, 310, 0],
  ![18328, 1066, 310, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![33868, 1970, 572, 0],
  ![33868, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_30_28_16_0_seedTab (i : ℕ) : Mass := pk1_30_28_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 0) i k = pk1_30_28_16_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_28_16_0_seedLimit_eq : pk1_30_28_16_0.seedLimit = (2451786578775 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_28_16_0.cutWeight 0) pk1_30_28_16_0.history pk1_30_28_16_0_seedTab pk1_30_28_16_0_seedRun]
  decide +kernel

private def pk1_30_28_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8366, 520],
  ![0, 0, 8366, 520],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 16732, 1040],
  ![0, 0, 18328, 1376],
  ![0, 0, 18328, 1376],
  ![0, 0, 18328, 1376],
  ![0, 0, 18328, 1376],
  ![0, 0, 18328, 1376],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 33868, 2542],
  ![0, 0, 33868, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_30_28_16_0_pointTab (i : ℕ) : Mass := pk1_30_28_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_28_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_28_16_0.cutWeight 2) i k = pk1_30_28_16_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_30_28_16_0.cutWeight 2) pk1_30_28_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_28_16_0_pointLimit_eq : pk1_30_28_16_0.pointLimit = 250537671850 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_28_16_0.cutWeight 2) (fun _ => pk1_30_28_16_0.initialMass) pk1_30_28_16_0_pointTab pk1_30_28_16_0_pointRun]
  decide +kernel

theorem pk1_30_28_16_0_valid : pk1_30_28_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_28_16_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 13, some 2, none, none, none, some 5, none, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_28_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_28_16_0

section Prof_pk1_30_30_16_0
def pk1_30_30_16_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8146⟩, ⟨374, 520, 117, 6842⟩, ⟨494, 688, 155, 9164⟩, ⟨913, 1271, 286, 16934⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 121772, 663936, 3326976],
    ![9354, 121772, 663936, 2914692],
    ![8869, 118108, 663936, 2914692],
    ![3154, 37526, 303325, 1216609],
    ![2692, 36640, 303325, 1216609],
    ![2114, 22901, 198756, 811564],
    ![1692, 19993, 173631, 811564],
    ![1692, 19993, 173631, 811564],
    ![1283, 19819, 173631, 811564],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![736, 8388, 87804, 343346],
    ![736, 8388, 87804, 343346],
    ![736, 8388, 87804, 343346],
    ![508, 6713, 60838, 336235],
    ![384, 6713, 60838, 336235],
    ![287, 6713, 60838, 336235],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk1_30_30_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6842, 403, 117, 0],
  ![6842, 403, 117, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![13684, 806, 234, 0],
  ![18328, 1066, 310, 0],
  ![18328, 1066, 310, 0],
  ![18328, 1066, 310, 0],
  ![18328, 1066, 310, 0],
  ![18328, 1066, 310, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![33868, 1970, 572, 0],
  ![33868, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_30_30_16_0_seedTab (i : ℕ) : Mass := pk1_30_30_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 0) i k = pk1_30_30_16_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_seedLimit_eq : pk1_30_30_16_0.seedLimit = (2323592740951 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 0) pk1_30_30_16_0.history pk1_30_30_16_0_seedTab pk1_30_30_16_0_seedRun]
  decide +kernel

private def pk1_30_30_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6842, 520],
  ![0, 0, 6842, 520],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 13684, 1040],
  ![0, 0, 18328, 1376],
  ![0, 0, 18328, 1376],
  ![0, 0, 18328, 1376],
  ![0, 0, 18328, 1376],
  ![0, 0, 18328, 1376],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 33868, 2542],
  ![0, 0, 33868, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_30_30_16_0_pointTab (i : ℕ) : Mass := pk1_30_30_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_30_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_16_0.cutWeight 2) i k = pk1_30_30_16_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_30_30_16_0.cutWeight 2) pk1_30_30_16_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_16_0_pointLimit_eq : pk1_30_30_16_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_30_16_0.cutWeight 2) (fun _ => pk1_30_30_16_0.initialMass) pk1_30_30_16_0_pointTab pk1_30_30_16_0_pointRun]
  decide +kernel

theorem pk1_30_30_16_0_valid : pk1_30_30_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_16_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 13, some 2, none, none, none, some 5, none, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_16_0

section Prof_pk1_30_30_30_0
def pk1_30_30_30_0 : Profile where
  helperShape := ![⟨374, 520, 117, 8146⟩, ⟨374, 520, 117, 5838⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 205157, 948726, 4746890],
    ![9354, 111732, 663936, 3326976],
    ![9354, 111732, 663936, 2903616],
    ![8869, 108514, 663936, 2903616],
    ![3154, 34124, 303325, 1216609],
    ![2692, 33740, 303325, 1216609],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk1_30_30_30_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5838, 403, 117, 0],
  ![5838, 403, 117, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![11676, 806, 234, 0],
  ![15636, 1066, 310, 0],
  ![15636, 1066, 310, 0],
  ![15636, 1066, 310, 0],
  ![15636, 1066, 310, 0],
  ![15636, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk1_30_30_30_0_seedTab (i : ℕ) : Mass := pk1_30_30_30_0_seedTabList.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 0) i k = pk1_30_30_30_0_seedTab i k :=
  running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0_seedTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_seedLimit_eq : pk1_30_30_30_0.seedLimit = (2184600440087 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 0) pk1_30_30_30_0.history pk1_30_30_30_0_seedTab pk1_30_30_30_0_seedRun]
  decide +kernel

private def pk1_30_30_30_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5838, 520],
  ![0, 0, 5838, 520],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 11676, 1040],
  ![0, 0, 15636, 1376],
  ![0, 0, 15636, 1376],
  ![0, 0, 15636, 1376],
  ![0, 0, 15636, 1376],
  ![0, 0, 15636, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk1_30_30_30_0_pointTab (i : ℕ) : Mass := pk1_30_30_30_0_pointTabList.getD i (fun _ => 0)
private theorem pk1_30_30_30_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_30_30_30_0.cutWeight 2) i k = pk1_30_30_30_0_pointTab i k :=
  running_eq_table_fast 25 (pk1_30_30_30_0.cutWeight 2) pk1_30_30_30_0_pointTab (by decide) (by decide +kernel)
theorem pk1_30_30_30_0_pointLimit_eq : pk1_30_30_30_0.pointLimit = 249044836770 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk1_30_30_30_0.cutWeight 2) (fun _ => pk1_30_30_30_0.initialMass) pk1_30_30_30_0_pointTab pk1_30_30_30_0_pointRun]
  decide +kernel

theorem pk1_30_30_30_0_valid : pk1_30_30_30_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_30_30_30_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_30_30_30_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_30_30_30_0

section Prof_pk2_29_29_0_0
def pk2_29_29_0_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨494, 688, 155, 9852⟩, ⟨494, 688, 155, 9164⟩, ⟨913, 1271, 286, 16934⟩, ⟨2748, 3831, 861, 50414⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![12383, 169200, 761994, 4260206],
    ![12383, 169200, 761994, 4196952],
    ![11741, 163995, 761994, 4196952],
    ![4175, 52384, 338163, 1738681],
    ![3564, 50816, 328102, 1738681],
    ![2114, 22901, 198756, 811564],
    ![1692, 19993, 173631, 811564],
    ![1692, 19993, 173631, 811564],
    ![1283, 19819, 173631, 811564],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![736, 8388, 87804, 343346],
    ![736, 8388, 87804, 343346],
    ![736, 8388, 87804, 343346],
    ![508, 6713, 60838, 336235],
    ![384, 6713, 60838, 336235],
    ![287, 6713, 60838, 336235],
    ![287, (19717075 / 4332 : ℚ), 42624, 249382],
    ![(1504741 / 5776 : ℚ), (19717075 / 4332 : ℚ), 42624, 249382]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4551

private def pk2_29_29_0_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 533, 155, 0],
  ![9852, 533, 155, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![33868, 1970, 572, 0],
  ![33868, 1970, 572, 0],
  ![50414, 2970, 861, 0],
  ![151242, 8910, 2583, 0],
  ![151242, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk2_29_29_0_0_seedTab (i : ℕ) : Mass := pk2_29_29_0_0_seedTabList.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 0) i k = pk2_29_29_0_0_seedTab i k :=
  running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_seedLimit_eq : pk2_29_29_0_0.seedLimit = (2951115066963 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 0) pk2_29_29_0_0.history pk2_29_29_0_0_seedTab pk2_29_29_0_0_seedRun]
  decide +kernel

private def pk2_29_29_0_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 688],
  ![0, 0, 9852, 688],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 33868, 2542],
  ![0, 0, 33868, 2542],
  ![0, 0, 50414, 3831],
  ![0, 0, 151242, 11493],
  ![0, 0, 151242, 11493],
  ![0, 0, 205000, 11493]
]
private def pk2_29_29_0_0_pointTab (i : ℕ) : Mass := pk2_29_29_0_0_pointTabList.getD i (fun _ => 0)
private theorem pk2_29_29_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_0_0.cutWeight 2) i k = pk2_29_29_0_0_pointTab i k :=
  running_eq_table_fast 25 (pk2_29_29_0_0.cutWeight 2) pk2_29_29_0_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_0_0_pointLimit_eq : pk2_29_29_0_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk2_29_29_0_0.cutWeight 2) (fun _ => pk2_29_29_0_0.initialMass) pk2_29_29_0_0_pointTab pk2_29_29_0_0_pointRun]
  decide +kernel

theorem pk2_29_29_0_0_valid : pk2_29_29_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_0_0 [some 0, some 0, some 0, none, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 13, some 2, none, none, none, some 5, none, none, none, none, some 15, some 86, some 83, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_0_0

section Prof_pk2_29_29_16_0
def pk2_29_29_16_0 : Profile where
  helperShape := ![⟨320, 445, 100, 5688⟩, ⟨494, 688, 155, 9852⟩, ⟨494, 688, 155, 9164⟩, ⟨913, 1271, 286, 16934⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 195325, 894650, 4260206],
    ![12383, 169200, 761994, 4260206],
    ![12383, 169200, 761994, 4196952],
    ![11741, 163995, 761994, 4196952],
    ![4175, 52384, 338163, 1738681],
    ![3564, 50816, 328102, 1738681],
    ![2114, 22901, 198756, 811564],
    ![1692, 19993, 173631, 811564],
    ![1692, 19993, 173631, 811564],
    ![1283, 19819, 173631, 811564],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 737881],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![1175, 15088, 140280, 615441],
    ![736, 8388, 87804, 343346],
    ![736, 8388, 87804, 343346],
    ![736, 8388, 87804, 343346],
    ![508, 6713, 60838, 336235],
    ![384, 6713, 60838, 336235],
    ![287, 6713, 60838, 336235],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk2_29_29_16_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 533, 155, 0],
  ![9852, 533, 155, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![27492, 1599, 465, 0],
  ![33868, 1970, 572, 0],
  ![33868, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk2_29_29_16_0_seedTab (i : ℕ) : Mass := pk2_29_29_16_0_seedTabList.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 0) i k = pk2_29_29_16_0_seedTab i k :=
  running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_seedLimit_eq : pk2_29_29_16_0.seedLimit = (2947401156823 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 0) pk2_29_29_16_0.history pk2_29_29_16_0_seedTab pk2_29_29_16_0_seedRun]
  decide +kernel

private def pk2_29_29_16_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 688],
  ![0, 0, 9852, 688],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 27492, 2064],
  ![0, 0, 33868, 2542],
  ![0, 0, 33868, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk2_29_29_16_0_pointTab (i : ℕ) : Mass := pk2_29_29_16_0_pointTabList.getD i (fun _ => 0)
private theorem pk2_29_29_16_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_16_0.cutWeight 2) i k = pk2_29_29_16_0_pointTab i k :=
  running_eq_table_fast 25 (pk2_29_29_16_0.cutWeight 2) pk2_29_29_16_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_16_0_pointLimit_eq : pk2_29_29_16_0.pointLimit = 232365797558 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk2_29_29_16_0.cutWeight 2) (fun _ => pk2_29_29_16_0.initialMass) pk2_29_29_16_0_pointTab pk2_29_29_16_0_pointRun]
  decide +kernel

theorem pk2_29_29_16_0_valid : pk2_29_29_16_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_16_0 [some 0, some 0, some 0, none, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 13, some 2, none, none, none, some 5, none, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_16_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_16_0

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile where
  helperShape := ![⟨320, 445, 100, 4856⟩, ⟨494, 688, 155, 9852⟩, ⟨494, 688, 155, 7818⟩, ⟨913, 1271, 286, 14462⟩, ⟨2748, 3831, 861, 43126⟩]
  historyTable := [
    ![17704, 192837, 880966, 4137050],
    ![12383, 169200, 761994, 4137050],
    ![12383, 169200, 761994, 4137050],
    ![11741, 163995, 761994, 4137050],
    ![4175, 52384, 338163, 1738681],
    ![3564, 50816, 328102, 1738681],
    ![2114, 20566, 184992, 692363],
    ![1692, 18125, 157425, 692363],
    ![1692, 18125, 157425, 692363],
    ![1283, 18125, 157425, 692363],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 663276],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![1175, 13797, 128249, 605751],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![736, 7578, 79350, 322300],
    ![508, 6157, 57656, 299497],
    ![384, 6157, 57656, 299497],
    ![287, 6157, 57656, 299497],
    ![287, (18172019 / 4332 : ℚ), 40310, 225896],
    ![(1504741 / 5776 : ℚ), (18172019 / 4332 : ℚ), 40310, 225896]
  ]
  degreeRates := []
  heightRates := []
  retainedCredit := ![0, 0, 0, 0]
  lossCap := 0
  prefixCap := 0
  degCap := 260
  widCap := 4194

private def pk2_29_29_29_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9852, 533, 155, 0],
  ![9852, 533, 155, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![19704, 1066, 310, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![23454, 1599, 465, 0],
  ![28924, 1970, 572, 0],
  ![28924, 1970, 572, 0],
  ![43126, 2970, 861, 0],
  ![129378, 8910, 2583, 0],
  ![129378, 8910, 2583, 0],
  ![205000, 8910, 2583, 0]
]
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := pk2_29_29_29_0_seedTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k :=
  running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (2886823242807 / 2888 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]
  decide +kernel

private def pk2_29_29_29_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9852, 688],
  ![0, 0, 9852, 688],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 19704, 1376],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 23454, 2064],
  ![0, 0, 28924, 2542],
  ![0, 0, 28924, 2542],
  ![0, 0, 43126, 3831],
  ![0, 0, 129378, 11493],
  ![0, 0, 129378, 11493],
  ![0, 0, 205000, 11493]
]
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := pk2_29_29_29_0_pointTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k :=
  running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 228145145650 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]
  decide +kernel

theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk2_29_29_29_0 [some 0, some 0, some 0, none, none, none, none, none, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, some 0, some 1, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, none, none, none, none, none, none, none, none, some 2, some 2, some 14, some 14, some 2, none, none, none, some 5, none, none, none, none, some 15, some 88, some 88, some 15, none, none, none] (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_29_29_29_0

end
end Koala6978.Band78D.WideProfiles
