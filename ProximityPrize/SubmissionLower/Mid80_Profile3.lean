import ProximityPrize.SubmissionLower.WideProfData80
import ProximityPrize.SubmissionLower.Band78A1_WideShrink
import ProximityPrize.SubmissionLower.Permit80


set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Koala6978.Band78A1.WideShrink
  (Profile weightedBill_eq_of_table running_eq_table_fast history_step_of_fast)

section Prof_p_31_25_0_0_0
def p_31_25_0_0_0 : Profile := ⟨HS132, ML258, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_25_0_0_0_seedTab (i : ℕ) : Mass := ML255.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 0) i k = p_31_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_seedLimit_eq : p_31_25_0_0_0.seedLimit = (64132401028207 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0.history p_31_25_0_0_0_seedTab p_31_25_0_0_0_seedRun]; decide +kernel
private def p_31_25_0_0_0_pointTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 2) i k = p_31_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 2) p_31_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_pointLimit_eq : p_31_25_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 2) (fun _ => p_31_25_0_0_0.initialMass) p_31_25_0_0_0_pointTab p_31_25_0_0_0_pointRun]; decide +kernel
theorem p_31_25_0_0_0_valid : p_31_25_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_25_0_0_0 W89 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_0_0_0

section Prof_p_31_25_25_0_0
def p_31_25_25_0_0 : Profile := ⟨HS133, ML259, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_25_25_0_0_seedTab (i : ℕ) : Mass := ML201.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 0) i k = p_31_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_seedLimit_eq : p_31_25_25_0_0.seedLimit = (62398883588626 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0.history p_31_25_25_0_0_seedTab p_31_25_25_0_0_seedRun]; decide +kernel
private def p_31_25_25_0_0_pointTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 2) i k = p_31_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 2) p_31_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_pointLimit_eq : p_31_25_25_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 2) (fun _ => p_31_25_25_0_0.initialMass) p_31_25_25_0_0_pointTab p_31_25_25_0_0_pointRun]; decide +kernel
theorem p_31_25_25_0_0_valid : p_31_25_25_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_25_25_0_0 W91 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_25_0_0

section Prof_p_31_25_8_0_0
def p_31_25_8_0_0 : Profile := ⟨HS134, ML260, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_25_8_0_0_seedTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 0) i k = p_31_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_seedLimit_eq : p_31_25_8_0_0.seedLimit = (62555229788686 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0.history p_31_25_8_0_0_seedTab p_31_25_8_0_0_seedRun]; decide +kernel
private def p_31_25_8_0_0_pointTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 2) i k = p_31_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 2) p_31_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_pointLimit_eq : p_31_25_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 2) (fun _ => p_31_25_8_0_0.initialMass) p_31_25_8_0_0_pointTab p_31_25_8_0_0_pointRun]; decide +kernel
theorem p_31_25_8_0_0_valid : p_31_25_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_25_8_0_0 W90 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_8_0_0

section Prof_p_31_27_24_0_0
def p_31_27_24_0_0 : Profile := ⟨HS135, ML261, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_27_24_0_0_seedTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 0) i k = p_31_27_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_seedLimit_eq : p_31_27_24_0_0.seedLimit = (58501703580136 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0.history p_31_27_24_0_0_seedTab p_31_27_24_0_0_seedRun]; decide +kernel
private def p_31_27_24_0_0_pointTab (i : ℕ) : Mass := ML263.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 2) i k = p_31_27_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 2) p_31_27_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_pointLimit_eq : p_31_27_24_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 2) (fun _ => p_31_27_24_0_0.initialMass) p_31_27_24_0_0_pointTab p_31_27_24_0_0_pointRun]; decide +kernel
theorem p_31_27_24_0_0_valid : p_31_27_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_27_24_0_0 W92 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_24_0_0

section Prof_p_31_27_3_0_0
def p_31_27_3_0_0 : Profile := ⟨HS136, ML264, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_27_3_0_0_seedTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 0) i k = p_31_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_seedLimit_eq : p_31_27_3_0_0.seedLimit = (56099950236147 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0.history p_31_27_3_0_0_seedTab p_31_27_3_0_0_seedRun]; decide +kernel
private def p_31_27_3_0_0_pointTab (i : ℕ) : Mass := ML266.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 2) i k = p_31_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 2) p_31_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_pointLimit_eq : p_31_27_3_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 2) (fun _ => p_31_27_3_0_0.initialMass) p_31_27_3_0_0_pointTab p_31_27_3_0_0_pointRun]; decide +kernel
theorem p_31_27_3_0_0_valid : p_31_27_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_27_3_0_0 W93 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_3_0_0

section Prof_p_31_27_9_0_0
def p_31_27_9_0_0 : Profile := ⟨HS137, ML267, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_27_9_0_0_seedTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 0) i k = p_31_27_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_seedLimit_eq : p_31_27_9_0_0.seedLimit = (58345357380076 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0.history p_31_27_9_0_0_seedTab p_31_27_9_0_0_seedRun]; decide +kernel
private def p_31_27_9_0_0_pointTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 2) i k = p_31_27_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 2) p_31_27_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_pointLimit_eq : p_31_27_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 2) (fun _ => p_31_27_9_0_0.initialMass) p_31_27_9_0_0_pointTab p_31_27_9_0_0_pointRun]; decide +kernel
theorem p_31_27_9_0_0_valid : p_31_27_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_27_9_0_0 W94 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_9_0_0

section Prof_p_31_31_0_0_0
def p_31_31_0_0_0 : Profile := ⟨HS138, ML270, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ML271.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = (59746412906455 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ML272.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
theorem p_31_31_0_0_0_valid : p_31_31_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_0_0_0 W95 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_0_0_0

section Prof_p_31_31_11_0_0
def p_31_31_11_0_0 : Profile := ⟨HS139, ML273, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_31_11_0_0_seedTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 0) i k = p_31_31_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_seedLimit_eq : p_31_31_11_0_0.seedLimit = (54123937322566 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0.history p_31_31_11_0_0_seedTab p_31_31_11_0_0_seedRun]; decide +kernel
private def p_31_31_11_0_0_pointTab (i : ℕ) : Mass := ML275.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 2) i k = p_31_31_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 2) p_31_31_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_pointLimit_eq : p_31_31_11_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 2) (fun _ => p_31_31_11_0_0.initialMass) p_31_31_11_0_0_pointTab p_31_31_11_0_0_pointRun]; decide +kernel
theorem p_31_31_11_0_0_valid : p_31_31_11_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_11_0_0 W96 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_11_0_0

section Prof_p_31_31_15_0_0
def p_31_31_15_0_0 : Profile := ⟨HS140, ML276, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_31_15_0_0_seedTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 0) i k = p_31_31_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_seedLimit_eq : p_31_31_15_0_0.seedLimit = (53530969931516 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0.history p_31_31_15_0_0_seedTab p_31_31_15_0_0_seedRun]; decide +kernel
private def p_31_31_15_0_0_pointTab (i : ℕ) : Mass := ML278.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 2) i k = p_31_31_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 2) p_31_31_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_pointLimit_eq : p_31_31_15_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 2) (fun _ => p_31_31_15_0_0.initialMass) p_31_31_15_0_0_pointTab p_31_31_15_0_0_pointRun]; decide +kernel
theorem p_31_31_15_0_0_valid : p_31_31_15_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_15_0_0 W97 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_15_0_0

section Prof_p_31_31_16_0_0
def p_31_31_16_0_0 : Profile := ⟨HS141, ML279, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ML280.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = (59746412906455 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ML281.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
theorem p_31_31_16_0_0_valid : p_31_31_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_16_0_0 W98 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_16_0_0

section Prof_p_31_31_17_0_0
def p_31_31_17_0_0 : Profile := ⟨HS142, ML282, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_17_0_0_seedTab (i : ℕ) : Mass := ML280.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 0) i k = p_31_31_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_seedLimit_eq : p_31_31_17_0_0.seedLimit = (59590066706395 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0.history p_31_31_17_0_0_seedTab p_31_31_17_0_0_seedRun]; decide +kernel
private def p_31_31_17_0_0_pointTab (i : ℕ) : Mass := ML281.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 2) i k = p_31_31_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 2) p_31_31_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_pointLimit_eq : p_31_31_17_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 2) (fun _ => p_31_31_17_0_0.initialMass) p_31_31_17_0_0_pointTab p_31_31_17_0_0_pointRun]; decide +kernel
theorem p_31_31_17_0_0_valid : p_31_31_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_17_0_0 W98 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_17_0_0

section Prof_p_31_31_23_0_0
def p_31_31_23_0_0 : Profile := ⟨HS143, ML283, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := ML284.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = (55203561645715 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]; decide +kernel
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := ML285.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]; decide +kernel
theorem p_31_31_23_0_0_valid : p_31_31_23_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_23_0_0 W99 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_23_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_23_0_0

section Prof_p_31_31_27_0_0
def p_31_31_27_0_0 : Profile := ⟨HS144, ML286, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_27_0_0_seedTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 0) i k = p_31_31_27_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_seedLimit_eq : p_31_31_27_0_0.seedLimit = (54123937322566 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0.history p_31_31_27_0_0_seedTab p_31_31_27_0_0_seedRun]; decide +kernel
private def p_31_31_27_0_0_pointTab (i : ℕ) : Mass := ML288.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 2) i k = p_31_31_27_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 2) p_31_31_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_pointLimit_eq : p_31_31_27_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 2) (fun _ => p_31_31_27_0_0.initialMass) p_31_31_27_0_0_pointTab p_31_31_27_0_0_pointRun]; decide +kernel
theorem p_31_31_27_0_0_valid : p_31_31_27_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_27_0_0 W100 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_27_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_27_0_0

section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS145, ML289, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = (53687316131576 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
theorem p_31_31_30_0_0_valid : p_31_31_30_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS146, ML292, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (53530969931516 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W101 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_31_31_7_0_0
def p_31_31_7_0_0 : Profile := ⟨HS147, ML293, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_31_7_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 0) i k = p_31_31_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_seedLimit_eq : p_31_31_7_0_0.seedLimit = (55203561645715 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0.history p_31_31_7_0_0_seedTab p_31_31_7_0_0_seedRun]; decide +kernel
private def p_31_31_7_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 2) i k = p_31_31_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 2) p_31_31_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_pointLimit_eq : p_31_31_7_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 2) (fun _ => p_31_31_7_0_0.initialMass) p_31_31_7_0_0_pointTab p_31_31_7_0_0_pointRun]; decide +kernel
theorem p_31_31_7_0_0_valid : p_31_31_7_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_31_7_0_0 W102 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_7_0_0

section Prof_p_31_3_0_0_0
def p_31_3_0_0_0 : Profile := ⟨HS148, ML296, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_3_0_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 0) i k = p_31_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_seedLimit_eq : p_31_3_0_0_0.seedLimit = (61201135216457 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0.history p_31_3_0_0_0_seedTab p_31_3_0_0_0_seedRun]; decide +kernel
private def p_31_3_0_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 2) i k = p_31_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 2) p_31_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_pointLimit_eq : p_31_3_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 2) (fun _ => p_31_3_0_0_0.initialMass) p_31_3_0_0_0_pointTab p_31_3_0_0_0_pointRun]; decide +kernel
theorem p_31_3_0_0_0_valid : p_31_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_3_0_0_0 W103 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_0_0_0

section Prof_p_31_3_1_0_0
def p_31_3_1_0_0 : Profile := ⟨HS149, ML299, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_3_1_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 0) i k = p_31_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_seedLimit_eq : p_31_3_1_0_0.seedLimit = (61044789016397 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0.history p_31_3_1_0_0_seedTab p_31_3_1_0_0_seedRun]; decide +kernel
private def p_31_3_1_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 2) i k = p_31_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 2) p_31_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_pointLimit_eq : p_31_3_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 2) (fun _ => p_31_3_1_0_0.initialMass) p_31_3_1_0_0_pointTab p_31_3_1_0_0_pointRun]; decide +kernel
theorem p_31_3_1_0_0_valid : p_31_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_3_1_0_0 W103 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_1_0_0

section Prof_p_31_3_3_0_0
def p_31_3_3_0_0 : Profile := ⟨HS150, ML300, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = (57222210632947 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ML302.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
theorem p_31_3_3_0_0_valid : p_31_3_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_3_3_0_0 W104 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_3_0_0

section Prof_p_31_8_0_0_0
def p_31_8_0_0_0 : Profile := ⟨HS151, ML303, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_8_0_0_0_seedTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 0) i k = p_31_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_seedLimit_eq : p_31_8_0_0_0.seedLimit = (64578164803551 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0.history p_31_8_0_0_0_seedTab p_31_8_0_0_0_seedRun]; decide +kernel
private def p_31_8_0_0_0_pointTab (i : ℕ) : Mass := ML305.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 2) i k = p_31_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 2) p_31_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_pointLimit_eq : p_31_8_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 2) (fun _ => p_31_8_0_0_0.initialMass) p_31_8_0_0_0_pointTab p_31_8_0_0_0_pointRun]; decide +kernel
theorem p_31_8_0_0_0_valid : p_31_8_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_8_0_0_0 W105 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_0_0_0

section Prof_p_31_8_8_0_0
def p_31_8_8_0_0 : Profile := ⟨HS152, ML306, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = (63000993564030 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
theorem p_31_8_8_0_0_valid : p_31_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_8_8_0_0 W106 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_8_0_0

section Prof_p_31_9_1_0_0
def p_31_9_1_0_0 : Profile := ⟨HS153, ML307, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_9_1_0_0_seedTab (i : ℕ) : Mass := ML304.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 0) i k = p_31_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_seedLimit_eq : p_31_9_1_0_0.seedLimit = (64029158966619 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0.history p_31_9_1_0_0_seedTab p_31_9_1_0_0_seedRun]; decide +kernel
private def p_31_9_1_0_0_pointTab (i : ℕ) : Mass := ML305.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 2) i k = p_31_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 2) p_31_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_pointLimit_eq : p_31_9_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 2) (fun _ => p_31_9_1_0_0.initialMass) p_31_9_1_0_0_pointTab p_31_9_1_0_0_pointRun]; decide +kernel
theorem p_31_9_1_0_0_valid : p_31_9_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_9_1_0_0 W107 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_1_0_0

end
end Koala6978.Band78A1.WideProfiles

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Koala6978.Band78A1.WideShrink
  (Profile weightedBill_eq_of_table running_eq_table_fast history_step_of_fast)

section Prof_p_31_9_8_0_0
def p_31_9_8_0_0 : Profile := ⟨HS154, ML308, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_9_8_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 0) i k = p_31_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_seedLimit_eq : p_31_9_8_0_0.seedLimit = (62608333927158 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0.history p_31_9_8_0_0_seedTab p_31_9_8_0_0_seedRun]; decide +kernel
private def p_31_9_8_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 2) i k = p_31_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 2) p_31_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_pointLimit_eq : p_31_9_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 2) (fun _ => p_31_9_8_0_0.initialMass) p_31_9_8_0_0_pointTab p_31_9_8_0_0_pointRun]; decide +kernel
theorem p_31_9_8_0_0_valid : p_31_9_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_9_8_0_0 W106 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_8_0_0

section Prof_p_31_9_9_0_0
def p_31_9_9_0_0 : Profile := ⟨HS155, ML309, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_9_9_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 0) i k = p_31_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_seedLimit_eq : p_31_9_9_0_0.seedLimit = (62451987727098 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0.history p_31_9_9_0_0_seedTab p_31_9_9_0_0_seedRun]; decide +kernel
private def p_31_9_9_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 2) i k = p_31_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 2) p_31_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_pointLimit_eq : p_31_9_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 2) (fun _ => p_31_9_9_0_0.initialMass) p_31_9_9_0_0_pointTab p_31_9_9_0_0_pointRun]; decide +kernel
theorem p_31_9_9_0_0_valid : p_31_9_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_9_9_0_0 W108 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_9_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS156, ML310, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = (67231832452863 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML312.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 W109 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_9_0_0_0_0
def p_9_0_0_0_0 : Profile := ⟨HS157, ML313, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_9_0_0_0_0_seedTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 0) i k = p_9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_seedLimit_eq : p_9_0_0_0_0.seedLimit = (71086747293444 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0.history p_9_0_0_0_0_seedTab p_9_0_0_0_0_seedRun]; decide +kernel
private def p_9_0_0_0_0_pointTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 2) i k = p_9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 2) p_9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_pointLimit_eq : p_9_0_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 2) (fun _ => p_9_0_0_0_0.initialMass) p_9_0_0_0_0_pointTab p_9_0_0_0_0_pointRun]; decide +kernel
theorem p_9_0_0_0_0_valid : p_9_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_9_0_0_0_0 W110 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_0_0_0_0

section Prof_p_9_1_1_0_0
def p_9_1_1_0_0 : Profile := ⟨HS158, ML316, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_9_1_1_0_0_seedTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 0) i k = p_9_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_seedLimit_eq : p_9_1_1_0_0.seedLimit = (70537741456512 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0.history p_9_1_1_0_0_seedTab p_9_1_1_0_0_seedRun]; decide +kernel
private def p_9_1_1_0_0_pointTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 2) i k = p_9_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 2) p_9_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_pointLimit_eq : p_9_1_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 2) (fun _ => p_9_1_1_0_0.initialMass) p_9_1_1_0_0_pointTab p_9_1_1_0_0_pointRun]; decide +kernel
theorem p_9_1_1_0_0_valid : p_9_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_9_1_1_0_0 W110 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_1_1_0_0

section Prof_p_9_8_8_0_0
def p_9_8_8_0_0 : Profile := ⟨HS159, ML317, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_9_8_8_0_0_seedTab (i : ℕ) : Mass := ML318.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 0) i k = p_9_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_seedLimit_eq : p_9_8_8_0_0.seedLimit = (68447268257340 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0.history p_9_8_8_0_0_seedTab p_9_8_8_0_0_seedRun]; decide +kernel
private def p_9_8_8_0_0_pointTab (i : ℕ) : Mass := ML319.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 2) i k = p_9_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 2) p_9_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_pointLimit_eq : p_9_8_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 2) (fun _ => p_9_8_8_0_0.initialMass) p_9_8_8_0_0_pointTab p_9_8_8_0_0_pointRun]; decide +kernel
theorem p_9_8_8_0_0_valid : p_9_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_9_8_8_0_0 W111 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_8_8_0_0

section Prof_p_9_9_0_0_0
def p_9_9_0_0_0 : Profile := ⟨HS160, ML320, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_9_9_0_0_0_seedTab (i : ℕ) : Mass := ML318.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 0) i k = p_9_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_seedLimit_eq : p_9_9_0_0_0.seedLimit = (69702739879070 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0.history p_9_9_0_0_0_seedTab p_9_9_0_0_0_seedRun]; decide +kernel
private def p_9_9_0_0_0_pointTab (i : ℕ) : Mass := ML319.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 2) i k = p_9_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 2) p_9_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_pointLimit_eq : p_9_9_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 2) (fun _ => p_9_9_0_0_0.initialMass) p_9_9_0_0_0_pointTab p_9_9_0_0_0_pointRun]; decide +kernel
theorem p_9_9_0_0_0_valid : p_9_9_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_9_9_0_0_0 W112 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_0_0_0

section Prof_p_9_9_8_0_0
def p_9_9_8_0_0 : Profile := ⟨HS161, ML321, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_9_9_8_0_0_seedTab (i : ℕ) : Mass := ML318.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 0) i k = p_9_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_seedLimit_eq : p_9_9_8_0_0.seedLimit = (68054608620468 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0.history p_9_9_8_0_0_seedTab p_9_9_8_0_0_seedRun]; decide +kernel
private def p_9_9_8_0_0_pointTab (i : ℕ) : Mass := ML319.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 2) i k = p_9_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 2) p_9_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_pointLimit_eq : p_9_9_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 2) (fun _ => p_9_9_8_0_0.initialMass) p_9_9_8_0_0_pointTab p_9_9_8_0_0_pointRun]; decide +kernel
theorem p_9_9_8_0_0_valid : p_9_9_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_9_9_8_0_0 W111 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_8_0_0

section Prof_pk1_10_10_0_0
def pk1_10_10_0_0 : Profile := ⟨HS162, ML322, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_10_10_0_0_seedTab (i : ℕ) : Mass := ML323.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 0) i k = pk1_10_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_seedLimit_eq : pk1_10_10_0_0.seedLimit = (61774648864137 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0.history pk1_10_10_0_0_seedTab pk1_10_10_0_0_seedRun]; decide +kernel
private def pk1_10_10_0_0_pointTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 2) i k = pk1_10_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 2) pk1_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_pointLimit_eq : pk1_10_10_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 2) (fun _ => pk1_10_10_0_0.initialMass) pk1_10_10_0_0_pointTab pk1_10_10_0_0_pointRun]; decide +kernel
theorem pk1_10_10_0_0_valid : pk1_10_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_0_0 W113 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_0_0

section Prof_pk1_10_10_2_0
def pk1_10_10_2_0 : Profile := ⟨HS163, ML325, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_10_10_2_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 0) i k = pk1_10_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_seedLimit_eq : pk1_10_10_2_0.seedLimit = (57508518536139 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0.history pk1_10_10_2_0_seedTab pk1_10_10_2_0_seedRun]; decide +kernel
private def pk1_10_10_2_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 2) i k = pk1_10_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 2) pk1_10_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_pointLimit_eq : pk1_10_10_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 2) (fun _ => pk1_10_10_2_0.initialMass) pk1_10_10_2_0_pointTab pk1_10_10_2_0_pointRun]; decide +kernel
theorem pk1_10_10_2_0_valid : pk1_10_10_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_2_0 W114 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_2_0

section Prof_pk1_10_10_8_0
def pk1_10_10_8_0 : Profile := ⟨HS164, ML326, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk1_10_10_8_0_seedTab (i : ℕ) : Mass := ML323.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 0) i k = pk1_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_seedLimit_eq : pk1_10_10_8_0.seedLimit = (60126517605535 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0.history pk1_10_10_8_0_seedTab pk1_10_10_8_0_seedRun]; decide +kernel
private def pk1_10_10_8_0_pointTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 2) i k = pk1_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 2) pk1_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_pointLimit_eq : pk1_10_10_8_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 2) (fun _ => pk1_10_10_8_0.initialMass) pk1_10_10_8_0_pointTab pk1_10_10_8_0_pointRun]; decide +kernel
theorem pk1_10_10_8_0_valid : pk1_10_10_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_8_0 W115 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_8_0

section Prof_pk1_10_2_0_0
def pk1_10_2_0_0 : Profile := ⟨HS165, ML327, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_10_2_0_0_seedTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 0) i k = pk1_10_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_seedLimit_eq : pk1_10_2_0_0.seedLimit = (62765996641639 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0.history pk1_10_2_0_0_seedTab pk1_10_2_0_0_seedRun]; decide +kernel
private def pk1_10_2_0_0_pointTab (i : ℕ) : Mass := ML14.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 2) i k = pk1_10_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 2) pk1_10_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_pointLimit_eq : pk1_10_2_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 2) (fun _ => pk1_10_2_0_0.initialMass) pk1_10_2_0_0_pointTab pk1_10_2_0_0_pointRun]; decide +kernel
theorem pk1_10_2_0_0_valid : pk1_10_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_10_2_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_2_0_0

section Prof_pk1_14_10_0_0
def pk1_14_10_0_0 : Profile := ⟨HS166, ML328, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_14_10_0_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 0) i k = pk1_14_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_seedLimit_eq : pk1_14_10_0_0.seedLimit = (61279749250140 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0.history pk1_14_10_0_0_seedTab pk1_14_10_0_0_seedRun]; decide +kernel
private def pk1_14_10_0_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 2) i k = pk1_14_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 2) pk1_14_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_pointLimit_eq : pk1_14_10_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 2) (fun _ => pk1_14_10_0_0.initialMass) pk1_14_10_0_0_pointTab pk1_14_10_0_0_pointRun]; decide +kernel
theorem pk1_14_10_0_0_valid : pk1_14_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_0_0

section Prof_pk1_14_10_10_0
def pk1_14_10_10_0 : Profile := ⟨HS167, ML329, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk1_14_10_10_0_seedTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 0) i k = pk1_14_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_seedLimit_eq : pk1_14_10_10_0.seedLimit = (55254468484569 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0.history pk1_14_10_10_0_seedTab pk1_14_10_10_0_seedRun]; decide +kernel
private def pk1_14_10_10_0_pointTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 2) i k = pk1_14_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 2) pk1_14_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_pointLimit_eq : pk1_14_10_10_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 2) (fun _ => pk1_14_10_10_0.initialMass) pk1_14_10_10_0_pointTab pk1_14_10_10_0_pointRun]; decide +kernel
theorem pk1_14_10_10_0_valid : pk1_14_10_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_10_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_10_0

section Prof_pk1_14_14_0_0
def pk1_14_14_0_0 : Profile := ⟨HS168, ML330, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_14_14_0_0_seedTab (i : ℕ) : Mass := ML331.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 0) i k = pk1_14_14_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_seedLimit_eq : pk1_14_14_0_0.seedLimit = (60947287336938 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0.history pk1_14_14_0_0_seedTab pk1_14_14_0_0_seedRun]; decide +kernel
private def pk1_14_14_0_0_pointTab (i : ℕ) : Mass := ML332.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 2) i k = pk1_14_14_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 2) pk1_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_pointLimit_eq : pk1_14_14_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 2) (fun _ => pk1_14_14_0_0.initialMass) pk1_14_14_0_0_pointTab pk1_14_14_0_0_pointRun]; decide +kernel
theorem pk1_14_14_0_0_valid : pk1_14_14_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_0_0 W116 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_0_0

section Prof_pk1_14_14_10_0
def pk1_14_14_10_0 : Profile := ⟨HS169, ML333, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk1_14_14_10_0_seedTab (i : ℕ) : Mass := ML334.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 0) i k = pk1_14_14_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_seedLimit_eq : pk1_14_14_10_0.seedLimit = (54855626810509 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0.history pk1_14_14_10_0_seedTab pk1_14_14_10_0_seedRun]; decide +kernel
private def pk1_14_14_10_0_pointTab (i : ℕ) : Mass := ML335.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 2) i k = pk1_14_14_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 2) pk1_14_14_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_pointLimit_eq : pk1_14_14_10_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 2) (fun _ => pk1_14_14_10_0.initialMass) pk1_14_14_10_0_pointTab pk1_14_14_10_0_pointRun]; decide +kernel
theorem pk1_14_14_10_0_valid : pk1_14_14_10_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_10_0 W117 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_10_0

section Prof_pk1_14_14_12_0
def pk1_14_14_12_0 : Profile := ⟨HS170, ML336, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk1_14_14_12_0_seedTab (i : ℕ) : Mass := ML337.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 0) i k = pk1_14_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_seedLimit_eq : pk1_14_14_12_0.seedLimit = (58722087805649 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0.history pk1_14_14_12_0_seedTab pk1_14_14_12_0_seedRun]; decide +kernel
private def pk1_14_14_12_0_pointTab (i : ℕ) : Mass := ML338.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 2) i k = pk1_14_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 2) pk1_14_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_pointLimit_eq : pk1_14_14_12_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 2) (fun _ => pk1_14_14_12_0.initialMass) pk1_14_14_12_0_pointTab pk1_14_14_12_0_pointRun]; decide +kernel
theorem pk1_14_14_12_0_valid : pk1_14_14_12_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_12_0 W118 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_12_0

section Prof_pk1_14_14_8_0
def pk1_14_14_8_0 : Profile := ⟨HS171, ML339, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk1_14_14_8_0_seedTab (i : ℕ) : Mass := ML340.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 0) i k = pk1_14_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_seedLimit_eq : pk1_14_14_8_0.seedLimit = (59303736336559 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0.history pk1_14_14_8_0_seedTab pk1_14_14_8_0_seedRun]; decide +kernel
private def pk1_14_14_8_0_pointTab (i : ℕ) : Mass := ML341.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 2) i k = pk1_14_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 2) pk1_14_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_pointLimit_eq : pk1_14_14_8_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 2) (fun _ => pk1_14_14_8_0.initialMass) pk1_14_14_8_0_pointTab pk1_14_14_8_0_pointRun]; decide +kernel
theorem pk1_14_14_8_0_valid : pk1_14_14_8_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_8_0 W119 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_8_0

section Prof_pk1_14_2_2_0
def pk1_14_2_2_0 : Profile := ⟨HS172, ML342, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_14_2_2_0_seedTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 0) i k = pk1_14_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_seedLimit_eq : pk1_14_2_2_0.seedLimit = (57900795982418 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0.history pk1_14_2_2_0_seedTab pk1_14_2_2_0_seedRun]; decide +kernel
private def pk1_14_2_2_0_pointTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 2) i k = pk1_14_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 2) pk1_14_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_pointLimit_eq : pk1_14_2_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 2) (fun _ => pk1_14_2_2_0.initialMass) pk1_14_2_2_0_pointTab pk1_14_2_2_0_pointRun]; decide +kernel
theorem pk1_14_2_2_0_valid : pk1_14_2_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_14_2_2_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_2_2_0

section Prof_pk1_18_18_0_0
def pk1_18_18_0_0 : Profile := ⟨HS173, ML343, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_18_18_0_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 0) i k = pk1_18_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_seedLimit_eq : pk1_18_18_0_0.seedLimit = (64095743143020 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0.history pk1_18_18_0_0_seedTab pk1_18_18_0_0_seedRun]; decide +kernel
private def pk1_18_18_0_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 2) i k = pk1_18_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 2) pk1_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_pointLimit_eq : pk1_18_18_0_0.pointLimit = 545787794896 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 2) (fun _ => pk1_18_18_0_0.initialMass) pk1_18_18_0_0_pointTab pk1_18_18_0_0_pointRun]; decide +kernel
theorem pk1_18_18_0_0_valid : pk1_18_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_0_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS174, ML344, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (59829612815022 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_18_18_2_0
def pk1_18_18_2_0 : Profile := ⟨HS175, ML345, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_18_18_2_0_seedTab (i : ℕ) : Mass := ML346.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 0) i k = pk1_18_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_seedLimit_eq : pk1_18_18_2_0.seedLimit = (59829612815022 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0.history pk1_18_18_2_0_seedTab pk1_18_18_2_0_seedRun]; decide +kernel
private def pk1_18_18_2_0_pointTab (i : ℕ) : Mass := ML347.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 2) i k = pk1_18_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 2) pk1_18_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_pointLimit_eq : pk1_18_18_2_0.pointLimit = 519663806096 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 2) (fun _ => pk1_18_18_2_0.initialMass) pk1_18_18_2_0_pointTab pk1_18_18_2_0_pointRun]; decide +kernel
theorem pk1_18_18_2_0_valid : pk1_18_18_2_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_2_0 W120 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_2_0

end
end Koala6978.Band78A1.WideProfiles
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace p_31_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307133295920,11888878727,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722160811492,13613447467,9982516593,619415076],
![0,61740009236,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,249349589844,67869671208,419035290],
![4092688924308,151187004224,0,1431005935],
![42869872125291,0,0,0],
![0,697912751852,34365845408,0],
![16790647291951,203796659987,23242526214,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406219038448,100596485389,17549187517,500778815]
  | some i => match i.val with
    | 1 => ![440467756696,128760082678,17320482739,406356315]
    | 3 => ![440467756696,128760082678,17320482739,406356315]
    | 4 => ![440467756696,128760082678,17320482739,406356315]
    | 5 => ![1397627369328,100512438671,17290475777,503566011]
    | 7 => ![1427736945268,101002047619,17691717377,494752551]
    | 9 => ![1371752050788,100512438671,17290475777,512093680]
    | 10 => ![1529516376368,101633374924,18399103425,466439263]
    | 12 => ![1403217085197,100780773255,18912005307,501619603]
    | 13 => ![1821676164248,100512438671,17290475777,503566011]
    | 15 => ![1461173343148,100512438671,17290475777,503566011]
    | 16 => ![1614171885197,102604223608,19004397377,448744679]
    | 17 => ![1577562120988,100512438671,17290475777,503566011]
    | 18 => ![1728555485197,104081693143,22718469547,418104387]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941952, 4941952, 4436383, 4941952, 4941952, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 118397947, 98102844, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 3312195, 4039485, 2335333, 2335333, 2335333, 2335333, 4039485, 4039485, 4039485, 4039485, 5545427, 3394310, 3505918, 2471878, 2241602]⟩,
⟨49888,101001267616,12815727953,0,0,0,0,[114218916, 114218916, 114218916, 114218916, 114218916, 117300186, 117300186, 129133696, 117300186, 117300186, 119866844, 99546162, 166127827, 166127827, 166127827, 166127827, 99546162, 99546162, 99546162, 99546162, 72824566, 115950855, 112669227, 155980101, 170168751],[3435613, 3435613, 3435613, 3435613, 3435613, 3342918, 3342918, 3011732, 3342918, 3342918, 3271085, 3978497, 2301445, 2301445, 2301445, 2301445, 3978497, 3978497, 3978497, 3978497, 5508115, 3380682, 3489473, 2470364, 2234181]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102845, 98102844, 98102844, 98102844, 71952690, 115463910, 112196064, 155810993, 169722927],[3591275, 3591275, 3591275, 3591275, 3591275, 3460083, 3460083, 3098249, 3460083, 3460083, 3347524, 4039485, 2364456, 2364456, 2364456, 2364456, 4039485, 4039485, 4039485, 4039485, 5577492, 3394310, 3505918, 2473179, 2241602]⟩,
⟨58946,101632594921,18398057069,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 124135705, 124135705, 134102805, 124135705, 124135705, 124832175, 101994967, 173009460, 173009460, 173009460, 173009460, 101994967, 101994967, 101994967, 101994967, 74409618, 116578746, 113472019, 156287536, 170925160],[3201273, 3201273, 3201273, 3201273, 3201273, 3151612, 3151612, 2902657, 3151612, 3151612, 3132119, 3875023, 2198569, 2198569, 2198569, 2198569, 3875023, 3875023, 3875023, 3875023, 5381991, 3363109, 3461572, 2465246, 2223733]⟩,
⟨51784,100779993252,13399252351,0,0,0,0,[112257331, 112257331, 112257331, 112257331, 112257331, 115642322, 115642322, 128404650, 115642322, 115642322, 118670639, 103936882, 164469963, 164469963, 164469963, 164469963, 103936882, 103936882, 103936882, 103936882, 72442709, 115730785, 114108637, 155906036, 171012249],[3503788, 3503788, 3503788, 3503788, 3503788, 3389317, 3389317, 3032136, 3389317, 3389317, 3304563, 3792967, 2329042, 2329042, 2329042, 2329042, 3792967, 3792967, 3792967, 3792967, 5538500, 3386841, 3439446, 2471597, 2222681]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 139085259, 98102845, 184274262, 184274262, 184274262, 184274262, 98102845, 98102844, 98102845, 98102845, 78959542, 115463910, 112196064, 157170034, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2793289, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 5063718, 3394310, 3505918, 2450556, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 115463910, 112196064, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 3225432, 4039485, 2263813, 2263813, 2263813, 2263813, 4039485, 4039485, 4039485, 4039485, 5466681, 3394310, 3505918, 2468682, 2241602]⟩,
⟨48940,102603443605,12860330290,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 138717698, 128407599, 128407599, 128962109, 104269213, 178733286, 178733286, 178733286, 178733286, 104269213, 104269213, 104269213, 104269213, 75727992, 117544312, 114217586, 156543246, 171539636],[3011732, 3011732, 3011732, 3011732, 3011732, 3032054, 3032054, 2801357, 3032054, 3032054, 3016535, 3781417, 2129466, 2129466, 2129466, 2129466, 3781417, 3781417, 3781417, 3781417, 5287162, 3336086, 3435659, 2460990, 2216314]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3066520, 4039485, 2159350, 2159350, 2159350, 2159350, 4039485, 4039485, 4039485, 4039485, 5326584, 3394310, 3505918, 2462830, 2241602]⟩,
⟨50132,104080913140,12137695271,0,0,0,0,[138284383, 138284383, 138284383, 138284383, 138284383, 137639492, 137639492, 152829435, 137639492, 137639492, 134542340, 117629196, 186467133, 186467133, 186467133, 186467133, 117629196, 117629196, 117629196, 117629196, 77509334, 119013741, 118597392, 156888753, 171825595],[2810869, 2810869, 2810869, 2810869, 2810869, 2825025, 2825025, 2522809, 2825025, 2825025, 2893009, 3333710, 2036097, 2036097, 2036097, 2036097, 3333710, 3333710, 3333710, 3333710, 5163992, 3294961, 3306613, 2455238, 2212862]⟩,
⟨51867,100595705386,17548133952,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 127918780, 115845291, 115845291, 118817088, 98947444, 164672933, 164672933, 164672933, 164672933, 98947444, 98947444, 98947444, 98947444, 72489459, 115547500, 112472949, 155915104, 169983814],[3495442, 3495442, 3495442, 3495442, 3495442, 3383636, 3383636, 3045734, 3383636, 3383636, 3300464, 4003796, 2325664, 2325664, 2325664, 2325664, 4003796, 4003796, 4003796, 4003796, 5534780, 3391971, 3496295, 2471446, 2237259]⟩]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 107779904177269123 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 ![5000000000000,1490000000000,0,0] 107779904177269123 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 107779904177269123 ≤ 110154747447880535 := by decide +kernel
end p_31_25_0_0_0_v

namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489388640241,0,0,331207885],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264765184181,11844664163,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148113896892,26043877134,8234796757,690752019],
![0,25951542284,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417775044805,59642290948,448121040],
![3490506966797,0,0,1690446269],
![41645122547958,0,0,0],
![0,907873212948,39039820454,0],
![16133335159506,0,22367880940,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312513229664,100512438671,17290475801,547431175]
  | some i => match i.val with
    | 1 => ![440467767737,127883484004,17320482739,406356217]
    | 3 => ![440467767737,127883484004,17320482739,406356217]
    | 4 => ![440467767737,127883484004,17320482739,406356217]
    | 5 => ![1397627431424,100512438671,17290475801,517828859]
    | 7 => ![1458312384724,100726184451,17722739501,498055171]
    | 9 => ![1414120178504,100515241352,17290475801,512673720]
    | 10 => ![1529516438464,101325073185,18467333265,478113799]
    | 12 => ![1394478407978,100908609026,18401331553,518924059]
    | 13 => ![1821675895284,100512438671,17290475801,512673720]
    | 15 => ![1461173405244,100512438671,17290475801,512673720]
    | 16 => ![1628534407978,102091688732,18862501301,452725139]
    | 17 => ![1577561852024,100512438671,17290475801,512673720]
    | 18 => ![1739187330384,103665960207,23086871877,425075335]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5383675, 5383675, 5383675, 5383675, 5383675, 4941952, 4941952, 4436383, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 103358207, 100432974, 148042798, 162860960],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941952, 4436383, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 88325987, 91816082, 122414205, 122414205, 122414205, 122414205, 91816082, 91816082, 91816082, 91816082, 67638297, 103358207, 100432974, 149455748, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3498839, 3498839, 3132902, 3498839, 3498839, 4505058, 4328855, 3199791, 3199791, 3199791, 3199791, 4328855, 4328855, 4328855, 4328855, 5945574, 3817419, 3941025, 2578968, 2355825]⟩,
⟨49888,100725404448,12875493195,0,0,0,0,[116664944, 116664944, 116664944, 116664944, 116664944, 116502839, 116502839, 129360134, 116502839, 116502839, 91286510, 93370990, 126517301, 126517301, 126517301, 126517301, 93370990, 93370990, 93370990, 93370990, 68583367, 103882799, 100942720, 149639053, 163341253],[3360697, 3360697, 3360697, 3360697, 3360697, 3365233, 3365233, 3006762, 3365233, 3365233, 4355591, 4250353, 3084958, 3084958, 3084958, 3084958, 4250353, 4250353, 4250353, 4250353, 5859829, 3795253, 3919486, 2575916, 2347831]⟩,
⟨53272,100514461349,15982548374,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 103358207, 100432974, 149505566, 162860960],[3473474, 3473474, 3473474, 3473474, 3473474, 3460083, 3460083, 3098249, 3460083, 3460083, 4464436, 4328855, 3168582, 3168582, 3168582, 3168582, 4328855, 4328855, 4328855, 4328855, 5922271, 3817419, 3941025, 2578138, 2355825]⟩,
⟨58946,101324293182,18466286909,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134600833, 121317173, 121317173, 94760215, 95953637, 131331635, 131331635, 131331635, 131331635, 95953637, 95953637, 95953637, 95953637, 69692256, 104754129, 101789389, 149854132, 164139004],[3201273, 3201273, 3201273, 3201273, 3201273, 3230494, 3230494, 2891725, 3230494, 3230494, 4180728, 4130300, 2963486, 2963486, 2963486, 2963486, 4130300, 4130300, 4130300, 4130300, 5759220, 3764564, 3883710, 2572336, 2334551]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111558220, 111558220, 111558220, 111558220, 111558220, 112186811, 112186811, 124567788, 112186811, 112186811, 88172350, 94698049, 122201273, 122201273, 122201273, 122201273, 94698049, 94698049, 94698049, 94698049, 67589253, 104706732, 101743334, 149446236, 164022515],[3528086, 3528086, 3528086, 3528086, 3528086, 3506239, 3506239, 3139519, 3506239, 3506239, 4512814, 4183354, 3205751, 3205751, 3205751, 3205751, 4183354, 4183354, 4183354, 4183354, 5950024, 3766211, 3885656, 2579126, 2336490]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 113402623, 113402623, 126204921, 113402623, 113402623, 109013300, 91816083, 151085505, 151085505, 151085505, 151085505, 91816083, 91816083, 91816083, 91816083, 74242180, 103358207, 100432974, 150736629, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3463984, 3463984, 3093700, 3463984, 3463984, 3616535, 4328855, 2551839, 2551839, 2551839, 2551839, 4328855, 4328855, 4328855, 4328855, 5395314, 3817419, 3941025, 2557646, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402622, 126204921, 113402622, 113402622, 91426090, 91816083, 126710750, 126710750, 126710750, 126710750, 91816083, 91816083, 91816083, 91816083, 68627924, 103358207, 100432974, 149647695, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3463984, 3463984, 3093700, 3463984, 3463984, 4348544, 4328855, 3079544, 3079544, 3079544, 3079544, 4328855, 4328855, 4328855, 4328855, 5855786, 3817419, 3941025, 2575772, 2355825]⟩,
⟨48940,102090908729,12966943191,0,0,0,0,[130282698, 130282698, 130282698, 130282698, 130282698, 127446620, 127446620, 137679561, 127446620, 127446620, 99590829, 97470851, 138026559, 138026559, 138026559, 138026559, 97470851, 97470851, 97470851, 97470851, 71234303, 105266005, 102286778, 150153225, 164607655],[2986511, 2986511, 2986511, 2986511, 2986511, 3058949, 3058949, 2824145, 3058949, 3058949, 3976610, 4066190, 2816528, 2816528, 2816528, 2816528, 4066190, 4066190, 4066190, 4066190, 5634654, 3746773, 3862693, 2567357, 2326750]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 126204920, 113402622, 113402622, 97104137, 91816082, 134580161, 134580161, 134580161, 134580161, 91816082, 91816082, 91816082, 91816082, 70440492, 103358206, 100432974, 149999258, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3463984, 3463984, 3093700, 3463984, 3463984, 4081685, 4328855, 2892179, 2892179, 2892179, 2892179, 4328855, 4328855, 4328855, 4328855, 5697819, 3817419, 3941025, 2569920, 2355825]⟩,
⟨50132,103665180204,12228370120,0,0,0,0,[139134944, 139134944, 139134944, 139134944, 139134944, 135493711, 135493711, 150446845, 135493711, 135493711, 104989066, 104432556, 145508173, 145508173, 145508173, 145508173, 104432556, 104432556, 104432556, 104432556, 72957549, 109977552, 107268758, 150487464, 164884287],[2792198, 2792198, 2792198, 2792198, 2792198, 2872126, 2872126, 2562470, 2872126, 2872126, 3756398, 3775740, 2652302, 2652302, 2652302, 2652302, 3775740, 3775740, 3775740, 3775740, 5497534, 3583023, 3677167, 2561794, 2322145]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 84173668, 91816082, 116659354, 116659354, 116659354, 116659354, 91816082, 91816082, 91816082, 91816082, 66312778, 103358206, 100432974, 149198652, 162860960],[3755983, 3755983, 3755983, 3755983, 3755983, 3698850, 3698850, 3311738, 3698850, 3698850, 4739736, 4328855, 3360853, 3360853, 3360853, 3360853, 4328855, 4328855, 4328855, 4328855, 6065838, 3817419, 3941025, 2583247, 2355825]⟩]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 102916116241021856 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 ![5000000000000,1490000000000,0,0] 102916116241021856 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 102916116241021856 ≤ 105262358502616798 := by decide +kernel
end p_31_25_25_0_0_v

namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528500,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307133295921,11888878727,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148113896892,22785453726,8234796757,699859973],
![0,29165751129,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417768479109,62613604354,1921983203],
![3490506966796,0,0,0],
![43732597226555,0,0,91031206],
![0,907879778645,41369632099,0],
![16790647291951,0,23242526214,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406219038448,100596485389,17549187517,500778815]
  | some i => match i.val with
    | 1 => ![440467756697,127883484004,17320482739,406356315]
    | 3 => ![440467756697,127883484004,17320482739,406356315]
    | 4 => ![440467756697,127883484004,17320482739,406356315]
    | 5 => ![1397627369328,100512438671,17290475776,503565482]
    | 7 => ![1432096343348,102279349801,17579085076,493535338]
    | 9 => ![1371752050788,100512438671,17290475776,512092971]
    | 10 => ![1529516376368,101633374924,18399103425,466439263]
    | 12 => ![1400156285197,100908609026,18443978776,502476819]
    | 13 => ![1821676164248,100512438671,17290475776,503565482]
    | 15 => ![1461173343148,100512438671,17290475776,503565482]
    | 16 => ![1620689969308,103143471657,18940179376,450551167]
    | 17 => ![1577562120988,100512438671,17290475776,503565482]
    | 18 => ![1728555485197,104081693143,21083785389,418104387]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941952, 4941952, 4436383, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941952, 4941952, 4436383, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103936882, 103936882, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3792967, 3792967, 2471878, 2241602]⟩,
⟨49888,102278569798,12539002814,0,0,0,0,[114567680, 114567680, 114567680, 114567680, 114567680, 117594949, 117594949, 128311560, 117594949, 117594949, 92074504, 92854247, 127609411, 127609411, 127609411, 127609411, 92854247, 92854247, 92854247, 92854247, 68834913, 107314424, 104277223, 155993269, 170043604],[3423492, 3423492, 3423492, 3423492, 3423492, 3334668, 3334668, 3034742, 3334668, 3334668, 4315808, 4276442, 3054393, 3054393, 3054393, 3054393, 4276442, 4276442, 4276442, 4276442, 5837006, 3675580, 3781139, 2470145, 2236264]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 103936882, 103936882, 155810993, 169722927],[3591275, 3591275, 3591275, 3591275, 3591275, 3460083, 3460083, 3098249, 3460083, 3460083, 4464436, 4328855, 3168582, 3168582, 3168582, 3168582, 4328855, 4328855, 4328855, 4328855, 5922271, 3792967, 3792967, 2473179, 2241602]⟩,
⟨58946,101632594921,18398057069,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 124135705, 124135705, 134102805, 124135705, 124135705, 96827154, 95708205, 134196281, 134196281, 134196281, 134196281, 95708205, 95708205, 95708205, 95708205, 70352072, 106079609, 105212837, 156287536, 170925160],[3201273, 3201273, 3201273, 3201273, 3201273, 3151612, 3151612, 2902657, 3151612, 3151612, 4093389, 4140670, 2900605, 2900605, 2900605, 2900605, 4140670, 4140670, 4140670, 4140670, 5704855, 3718496, 3748621, 2465246, 2223733]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[112012442, 112012442, 112012442, 112012442, 112012442, 115435350, 115435350, 128174837, 115435350, 115435350, 90516281, 94698049, 125449812, 125449812, 125449812, 125449812, 94698049, 94698049, 94698049, 94698049, 68337491, 104694182, 105297145, 155896790, 171004597],[3512300, 3512300, 3512300, 3512300, 3512300, 3395109, 3395109, 3038568, 3395109, 3395109, 4394477, 4183354, 3114834, 3114834, 3114834, 3114834, 4183354, 4183354, 4183354, 4183354, 5882137, 3766647, 3745691, 2471750, 2222774]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 103936882, 103936882, 157170034, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3544699, 4328855, 2504154, 2504154, 2504154, 2504154, 4328855, 4328855, 4328855, 4328855, 5344276, 3792967, 3792967, 2450556, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 103936882, 103936882, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3792967, 3792967, 2468682, 2241602]⟩,
⟨48940,103142691654,12748160755,0,0,0,0,[129655151, 129655151, 129655151, 129655151, 129655151, 127971475, 127971475, 138246557, 127971475, 127971475, 101275080, 97750270, 140360824, 140360824, 140360824, 140360824, 97750270, 97750270, 97750270, 97750270, 71771956, 108966238, 105882287, 156562935, 171555931],[3000286, 3000286, 3000286, 3000286, 3000286, 3044260, 3044260, 2811699, 3044260, 3044260, 3905442, 4054383, 2765290, 2765290, 2765290, 2765290, 4054383, 4054383, 4054383, 4054383, 5591873, 3618171, 3725354, 2460662, 2216118]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3792967, 3792967, 2462830, 2241602]⟩,
⟨50132,104080913140,12137695271,0,0,0,0,[138284383, 138284383, 138284383, 138284383, 138284383, 137639492, 137639492, 152829435, 137639492, 137639492, 106537320, 105462278, 147653954, 147653954, 147653954, 147653954, 105462278, 105462278, 105462278, 105462278, 73451788, 110759697, 108410516, 156888753, 171825595],[2810869, 2810869, 2810869, 2810869, 2810869, 2825025, 2825025, 2522809, 2825025, 2825025, 3702589, 3739952, 2608960, 2608960, 2608960, 2608960, 3739952, 3739952, 3739952, 3739952, 5458207, 3555839, 3637485, 2455238, 2212862]⟩,
⟨51867,100595705386,17548133952,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 127918780, 115845291, 115845291, 90812068, 92427486, 125859754, 125859754, 125859754, 125859754, 92427486, 92427486, 92427486, 92427486, 68431913, 104097541, 104213767, 155915104, 169983814],[3495442, 3495442, 3495442, 3495442, 3495442, 3383636, 3383636, 3045734, 3383636, 3383636, 4379544, 4297987, 3103361, 3103361, 3103361, 3103361, 4297987, 4297987, 4297987, 4297987, 5873570, 3787384, 3783344, 2471446, 2237259]⟩]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 105369770054528238 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 ![5000000000000,1490000000000,0,0] 105369770054528238 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 105369770054528238 ≤ 107744613325139650 := by decide +kernel
end p_31_25_8_0_0_v

namespace p_31_27_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663618629091,15835228538,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![4761345822,52003077626,0,129850502],
![0,0,8786673009,559323969],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417775044805,0,2138567308],
![3490506966796,0,59642290948,0],
![0,0,0,0],
![41645122547958,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733650665,101858777836,17309857633,537009665]
  | some i => match i.val with
    | 1 => ![440467767738,130328854160,16768606487,407526438]
    | 3 => ![440467767738,130328854160,16768606487,407526438]
    | 4 => ![440467767738,130328854160,16768606487,407526438]
    | 5 => ![1071753444445,96514216087,16738599550,524752960]
    | 7 => ![1122591914139,97266254981,17874246989,500569583]
    | 9 => ![1015266663005,96524676977,16824843553,556195008]
    | 10 => ![1172989114139,97353164958,19346350889,477495906]
    | 12 => ![963748761105,96910386443,21156868425,587160570]
    | 13 => ![1377888268105,96514216087,16738599550,514251269]
    | 15 => ![1108680207905,96514216087,16738599550,514251269]
    | 16 => ![1184404554885,96514216087,16738599550,514251269]
    | 17 => ![1197915444545,96514216087,16738599550,514251269]
    | 18 => ![1177697114139,97732250002,21503254377,475340501]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095932, 113095932, 84892811, 91816082, 117656041, 117656041, 117656041, 117656041, 91816082, 91816083, 91816083, 91816083, 66542346, 103358206, 100432974, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3474643, 3474643, 3206441, 3474643, 3474643, 4696983, 4328855, 3332959, 3332959, 3332959, 3332959, 4328855, 4328855, 4328855, 4328855, 6045009, 3817419, 3941025, 2582506, 2355825]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 104736819, 101772570, 149396741, 163981551],[3653788, 3653788, 3653788, 3653788, 3653788, 3245767, 3245767, 2982434, 3245767, 3245767, 4553172, 4132467, 3236757, 3236757, 3236757, 3236757, 4132467, 4132467, 4132467, 4132467, 5973176, 3765165, 3884420, 2579950, 2337172]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 103433451, 100506090, 149072555, 162929850],[4059813, 4059813, 4059813, 4059813, 4059813, 3460083, 3460083, 3193775, 3460083, 3460083, 4860810, 4325013, 3448894, 3448894, 3448894, 3448894, 4325013, 4325013, 4325013, 4325013, 6124823, 3814240, 3937936, 2585346, 2354679]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 89831621, 96297731, 124500917, 124500917, 124500917, 124500917, 96297731, 96297731, 96297731, 96297731, 68118931, 105553127, 103476764, 149548971, 164107544],[3485367, 3485367, 3485367, 3485367, 3485367, 3226319, 3226319, 2819670, 3226319, 3226319, 4429043, 4115760, 3141390, 3141390, 3141390, 3141390, 4115760, 4115760, 4115760, 4115760, 5901967, 3736794, 3812410, 2577416, 2335075]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[92668101, 92668101, 92668101, 92668101, 92668101, 110031567, 110031567, 122174691, 110031567, 110031567, 79623779, 94698049, 110353497, 110353497, 110353497, 110353497, 94698049, 94698049, 94698049, 94698049, 64860345, 104706732, 105643608, 148916940, 163584443],[4285839, 4285839, 4285839, 4285839, 4285839, 3581145, 3581145, 3206495, 3581145, 3581145, 5017790, 4183354, 3569957, 3569957, 3569957, 3569957, 4183354, 4183354, 4183354, 4183354, 6205937, 3766211, 3733650, 2587937, 2343782]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095932, 113095931, 99827671, 91816082, 138354808, 138354808, 138354808, 138354808, 91816082, 91816082, 91816082, 91816082, 71309909, 103358206, 100432974, 150167890, 162860960],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 3966602, 4328855, 2809323, 2809323, 2809323, 2809323, 4328855, 4328855, 4328855, 4328855, 5628638, 3817419, 3941025, 2567113, 2355825]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816082, 91816082, 91816082, 67117425, 103358206, 100432974, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3474643, 3474643, 3206441, 3474643, 3474643, 4589885, 4328855, 3263082, 3263082, 3263082, 3263082, 4328855, 4328855, 4328855, 4328855, 5992833, 3817419, 3941025, 2580649, 2355825]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 103358206, 100432974, 149583453, 162860960],[3447218, 3447218, 3447218, 3447218, 3447218, 3474643, 3474643, 3206441, 3474643, 3474643, 4400927, 4328855, 3119789, 3119789, 3119789, 3119789, 4328855, 4328855, 4328855, 4328855, 5885837, 3817419, 3941025, 2576842, 2355825]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103358206, 100432974, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 4367650, 4328855, 3094222, 3094222, 3094222, 3094222, 4328855, 4328855, 4328855, 4328855, 5866747, 3817419, 3941025, 2576162, 2355825]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 106277767, 106052082, 149563192, 164119314],[3469634, 3469634, 3469634, 3469634, 3469634, 3141492, 3141492, 2811912, 3141492, 3141492, 4417448, 4057889, 3132482, 3132482, 3132482, 3132482, 4057889, 4057889, 4057889, 4057889, 5895315, 3711609, 3719453, 2577179, 2334879]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 104022460, 101078428, 149176666, 163469121],[3919774, 3919774, 3919774, 3919774, 3919774, 3383636, 3383636, 3094626, 3383636, 3383636, 4760846, 4229454, 3374626, 3374626, 3374626, 3374626, 4229454, 4229454, 4229454, 4229454, 6076122, 3789993, 3913751, 2583613, 2345702]⟩]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 100834912753214121 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 ![5000000000000,1490000000000,0,0] 100834912753214121 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 100834912753214121 ≤ 103209756023825533 := by decide +kernel
end p_31_27_24_0_0_v

namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![848948132430,20197791727,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![660070107162,75628397195,59352034,0],
![0,0,10283726199,598574924],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2156348418061,260406375526,0,468780816],
![4092688924308,140130218542,67869671208,1212424580],
![0,0,0,168835830],
![42869872125291,901709411838,57608371622,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![781655333468,91990567616,16929914137,562685383]
  | some i => match i.val with
    | 1 => ![440467756696,129481136869,16959921098,406863627]
    | 3 => ![440467756696,129481136869,16959921098,406863627]
    | 4 => ![440467756696,129481136869,16959921098,406863627]
    | 5 => ![757044002008,92039045870,16954272495,581668377]
    | 7 => ![948064200797,93239485462,18004217137,487068722]
    | 9 => ![778447362068,95911276094,16954156376,564978078]
    | 10 => ![828644200797,100363959084,18680036123,529103395]
    | 12 => ![700305400797,91943252335,17446759837,630744380]
    | 13 => ![1032863661468,92102357156,16929914137,524406162]
    | 15 => ![835221503588,92102357156,16929914137,524406162]
    | 16 => ![687308861488,91928585178,16929914137,643812673]
    | 17 => ![835221503588,94544998931,16954685821,524406162]
    | 18 => ![687309000797,91928585178,17417517937,643812673]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 4104004, 4500161, 2908248, 2908248, 2908248, 2908248, 4500161, 4500161, 4500161, 4500161, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 4104004, 4500161, 2908248, 2908248, 2908248, 2908248, 4500161, 4500161, 4500161, 4500161, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 4104004, 4500161, 2908248, 2908248, 2908248, 2908248, 4500161, 4500161, 4500161, 4500161, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120569943, 108586317, 108586317, 110550383, 98102844, 153215804, 153215804, 153215804, 153215804, 98102844, 98102844, 98102844, 98102844, 68872021, 115463910, 112196064, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3251407, 3631375, 3631375, 3563114, 4039485, 2516378, 2516378, 2516378, 2516378, 4039485, 4039485, 4039485, 4039485, 5833639, 3394310, 3505918, 2483125, 2241602]⟩,
⟨49888,93238705459,14497472589,0,0,0,0,[117044887, 117044887, 117044887, 117044887, 117044887, 121501807, 121501807, 131414714, 121501807, 121501807, 119869345, 101967245, 166131293, 166131293, 166131293, 166131293, 101967245, 101967245, 101967245, 101967245, 71846855, 116767677, 113462931, 155790465, 170916597],[3350063, 3350063, 3350063, 3350063, 3350063, 3225327, 3225327, 2961663, 3225327, 3225327, 3271015, 3876194, 2301388, 2301388, 2301388, 2301388, 3876194, 3876194, 3876194, 3876194, 5585913, 3357821, 3461888, 2473520, 2223836]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 111594546, 98102844, 154662948, 154662948, 154662948, 154662948, 98102844, 98102844, 98102844, 98102844, 69205342, 115463910, 112196064, 155278121, 169722927],[4123923, 4123923, 4123923, 4123923, 4123923, 3581079, 3581079, 3206436, 3581079, 3581079, 3526824, 4039485, 2492289, 2492289, 2492289, 2492289, 4039485, 4039485, 4039485, 4039485, 5803397, 3394310, 3505918, 2482049, 2241602]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 114043406, 104302501, 158056912, 158056912, 158056912, 158056912, 104302501, 104302501, 104302501, 104302501, 69987077, 117555542, 114228499, 155429745, 170618047],[3862064, 3862064, 3862064, 3862064, 3862064, 3463122, 3463122, 3100966, 3463122, 3463122, 3441713, 3780260, 2435793, 2435793, 2435793, 2435793, 3780260, 3780260, 3780260, 3780260, 5733898, 3335771, 3435280, 2479525, 2227441]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 107782378, 98421733, 149379526, 149379526, 149379526, 149379526, 98421733, 98421733, 98421733, 98421733, 67988408, 115478498, 112805553, 155042085, 170297200],[4603969, 4603969, 4603969, 4603969, 4603969, 3764706, 3764706, 3370622, 3764706, 3764706, 3659316, 4026010, 2580236, 2580236, 2580236, 2580236, 4026010, 4026010, 4026010, 4026010, 5913809, 3393902, 3484735, 2485978, 2232042]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 124006310, 98102845, 171864864, 171864864, 171864864, 171864864, 98102844, 98102844, 98102844, 98102844, 73167473, 115463910, 112196064, 156046611, 169722927],[3167358, 3167358, 3167358, 3167358, 3167358, 3543255, 3543255, 3167358, 3543255, 3543255, 3155233, 4039485, 2212388, 2212388, 2212388, 2212388, 4039485, 4039485, 4039485, 4039485, 5480830, 3394310, 3505918, 2469257, 2241602]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113721, 103113721, 103113721, 103113721, 103113721, 111121767, 111121767, 123573084, 111121767, 111121767, 114364298, 98102844, 158501648, 158501648, 158501648, 158501648, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3543255, 3543255, 3167358, 3543255, 3543255, 3430560, 4039485, 2428390, 2428390, 2428390, 2428390, 4039485, 4039485, 4039485, 4039485, 5725747, 3394310, 3505918, 2479194, 2241602]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67786005, 115463910, 112196064, 155002828, 169722927],[4699358, 4699358, 4699358, 4699358, 4699358, 3795739, 3795739, 3397930, 3795739, 3795739, 3681353, 4039485, 2594864, 2594864, 2594864, 2594864, 4039485, 4039485, 4039485, 4039485, 5932173, 3394310, 3505918, 2486631, 2241602]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 114364298, 98102844, 158501648, 158501648, 158501648, 158501648, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3447665, 3447665, 3167358, 3447665, 3447665, 3430560, 4039485, 2428390, 2428390, 2428390, 2428390, 4039485, 4039485, 4039485, 4039485, 5725747, 3394310, 3505918, 2479194, 2241602]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871290, 103871289, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67786005, 115463910, 112771068, 155002828, 170264709],[4699358, 4699358, 4699358, 4699358, 4699358, 3795739, 3795739, 3397930, 3795739, 3795739, 3681353, 4039485, 2594864, 2594864, 2594864, 2594864, 4039485, 4039485, 4039485, 4039485, 5932173, 3394310, 3485933, 2486631, 2232583]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 111751047, 98102844, 154879848, 154879848, 154879848, 154879848, 98102844, 98102844, 98102844, 98102844, 69255301, 115463910, 112196064, 155287811, 169722927],[4107188, 4107188, 4107188, 4107188, 4107188, 3698850, 3698850, 3199696, 3698850, 3698850, 3521384, 4039485, 2488678, 2488678, 2488678, 2488678, 4039485, 4039485, 4039485, 4039485, 5798864, 3394310, 3505918, 2481887, 2241602]⟩]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 101988468847102145 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 ![5000000000000,1490000000000,0,0] 101988468847102145 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 101988468847102145 ≤ 104334711108697087 := by decide +kernel
end p_31_27_3_0_0_v

namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,16945678605,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124568625182,52003077626,0,689174470],
![0,0,8786673009,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,417768479109,0,2013014408],
![3490506966796,0,62613604354,0],
![43732597226555,0,0,0],
![0,705032287282,40795537313,0],
![16790647291951,202847491364,23816621000,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033467001588,95403766021,16738599524,547430487]
  | some i => match i.val with
    | 1 => ![440467756696,130328854160,16768606487,407526438]
    | 3 => ![440467756696,130328854160,16768606487,407526438]
    | 4 => ![440467756696,130328854160,16768606487,407526438]
    | 5 => ![1118581203348,95403766021,16738599524,517828859]
    | 7 => ![1220809220748,97571487892,17658533624,486420595]
    | 9 => ![1135073950428,96524676977,16824843553,512096218]
    | 10 => ![1172989103097,99809917560,18802650302,499813115]
    | 12 => ![1045070303097,95403766021,17572707824,543395119]
    | 13 => ![1377888252128,95403766021,16738599524,514250986]
    | 15 => ![1108680191928,95403766021,16738599524,521272227]
    | 16 => ![1184404538908,96987446725,16738599524,514250986]
    | 17 => ![1197915428568,95403766021,16763371210,514250986]
    | 18 => ![1198529103097,96179357189,17920531297,492660423]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 103936882, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816083, 91816083, 91816083, 91816083, 67271617, 103936882, 103936882, 155690054, 169722927],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 4563049, 4328855, 3244346, 3244346, 3244346, 3244346, 4328855, 4328855, 4328855, 4328855, 5978843, 3792967, 3792967, 2475192, 2241602]⟩,
⟨49888,97570707889,13558952330,0,0,0,0,[117385455, 117385455, 117385455, 117385455, 117385455, 119311703, 119311703, 128891475, 119311703, 119311703, 92164539, 95125198, 127734193, 127734193, 127734193, 127734193, 95125198, 95125198, 95125198, 95125198, 68863654, 108080594, 105021710, 155998844, 170745076],[3340532, 3340532, 3340532, 3340532, 3340532, 3286621, 3286621, 3018511, 3286621, 3286621, 4311262, 4165305, 3050900, 3050900, 3050900, 3050900, 4165305, 4165305, 4165305, 4165305, 5834398, 3648952, 3755264, 2470052, 2225907]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 87981922, 92039111, 121937352, 121937352, 121937352, 121937352, 92039111, 92039111, 92039111, 92039111, 67528464, 106079561, 104009997, 155739872, 169791817],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 4522428, 4317595, 3213137, 3213137, 3213137, 3213137, 4317595, 4317595, 4317595, 4317595, 5955539, 3718498, 3790426, 2474363, 2240455]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 89831621, 99144979, 124500917, 124500917, 124500917, 124500917, 99144979, 99144979, 99144979, 99144979, 68118931, 109436783, 106339515, 155854398, 170969511],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 4429043, 3995449, 3141390, 3141390, 3141390, 3141390, 3995449, 3995449, 3995449, 3995449, 5901967, 3601817, 3709463, 2472456, 2223197]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103936882, 104920500, 155468006, 170649714],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 4774372, 4328855, 3383451, 3383451, 3383451, 3383451, 4328855, 4328855, 4328855, 4328855, 6082712, 3792967, 3758782, 2478888, 2227058]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 99827671, 91816082, 138354808, 138354808, 138354808, 138354808, 91816082, 91816082, 91816082, 91816082, 71309909, 103936882, 103936882, 156473317, 169722927],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 3966602, 4328855, 2809323, 2809323, 2809323, 2809323, 4328855, 4328855, 4328855, 4328855, 5628638, 3792967, 3792967, 2462154, 2241602]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816083, 91816083, 91816083, 67117425, 103936882, 103936882, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 4589885, 4328855, 3263082, 3263082, 3263082, 3263082, 4328855, 4328855, 4328855, 4328855, 5992833, 3792967, 3792967, 2475690, 2241602]⟩,
⟨48940,96986666722,14028681761,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 106964169, 103936882, 155888880, 169722927],[3447218, 3447218, 3447218, 3447218, 3447218, 3474643, 3474643, 3206441, 3474643, 3474643, 4400927, 4328855, 3119789, 3119789, 3119789, 3119789, 4328855, 4328855, 4328855, 4328855, 5885837, 3687753, 3792967, 2471882, 2241602]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103936882, 103936882, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 4367650, 4328855, 3094222, 3094222, 3094222, 3094222, 4328855, 4328855, 4328855, 4328855, 5866747, 3792967, 3792967, 2471203, 2241602]⟩,
⟨50132,96178577186,13861261203,0,0,0,0,[115243120, 115243120, 115243120, 115243120, 115243120, 117805260, 117805260, 130806291, 117805260, 117805260, 91077589, 96068831, 126227750, 126227750, 126227750, 126227750, 96068831, 96068831, 96068831, 96068831, 68516674, 105419464, 105331061, 155931544, 171033361],[3400489, 3400489, 3400489, 3400489, 3400489, 3328782, 3328782, 2975018, 3328782, 3328782, 4366139, 4125432, 3093061, 3093061, 3093061, 3093061, 4125432, 4125432, 4125432, 4125432, 5865880, 3741440, 3744512, 2471172, 2222427]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 83025006, 91816083, 115067381, 115067381, 115067381, 115067381, 91816083, 91816083, 91816083, 91816083, 65946098, 103936882, 103936882, 155432958, 169722927],[3985865, 3985865, 3985865, 3985865, 3985865, 3698850, 3698850, 3311738, 3698850, 3698850, 4808024, 4328855, 3406125, 3406125, 3406125, 3406125, 4328855, 4328855, 4328855, 4328855, 6099106, 3792967, 3792967, 2479471, 2241602]⟩]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 102135624086877141 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 ![5000000000000,1490000000000,0,0] 102135624086877141 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 102135624086877141 ≤ 104481866348472083 := by decide +kernel
end p_31_27_9_0_0_v

namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![276120716835,1466848245,0,0],
![0,0,0,0],
![0,0,0,3844442],
![0,0,0,0],
![0,0,0,0],
![913182493446,25672938519,10427664557,609698298],
![0,59200998535,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145072,400634413147,0,1804079534],
![4092688924308,0,68934372844,0],
![0,0,0,0],
![42869872125291,699405283166,33794601502,0],
![16790647291951,202304128673,23813770121,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733903097,104938836246,16725880423,541254299]
  | some i => match i.val with
    | 1 => ![440467756696,134573645319,15810633139,407526438]
    | 3 => ![440467756696,134573645319,15810633139,407526438]
    | 4 => ![440467756696,134573645319,15810633139,407526438]
    | 5 => ![1071753428468,101316169722,15780626176,555400038]
    | 7 => ![1106444303097,102502480107,16752825976,521610630]
    | 9 => ![1021083371228,101362972459,15804868417,555400038]
    | 10 => ![1172989103097,102954311208,18106768807,492675371]
    | 12 => ![961308303097,101320069066,16426269976,588783746]
    | 13 => ![1379033388668,101316169722,15780626176,555400038]
    | 15 => ![1108680191928,101316169722,15780626176,555400038]
    | 16 => ![1197802868168,101726355657,16098039076,544368406]
    | 17 => ![1197915428568,101316169722,15780626176,555400038]
    | 18 => ![1139074703097,102435195137,18484719291,504798551]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243611, 151590853, 151590853, 151590853, 151590853, 83243611, 83243611, 83243611, 83243611, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5177627, 5177627, 5624890, 5177627, 5177627, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,134572865316,15809557427,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5177627, 5177627, 5624890, 5177627, 5177627, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,134572865316,15809557427,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 5177627, 5177627, 5624890, 5177627, 5177627, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,101315389719,14895264843,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 105096252, 105096252, 101191711, 105096252, 105096252, 110306180, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 70599892, 115463910, 112196064, 155548606, 169722927],[3830309, 3830309, 3830309, 3830309, 3830309, 3752673, 3752673, 3908965, 3752673, 3752673, 3571601, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5685135, 3394310, 3505918, 2477546, 2241602]⟩,
⟨49888,102501700104,12490662049,0,0,0,0,[106388808, 106388808, 106388808, 106388808, 106388808, 112458462, 112458462, 103796121, 112458462, 112458462, 111998577, 97770105, 183649250, 183649250, 183649250, 183649250, 97770105, 97770105, 97770105, 97770105, 71140145, 116643765, 113342526, 155653393, 170803149],[3707750, 3707750, 3707750, 3707750, 3707750, 3496798, 3496798, 3798915, 3496798, 3496798, 3512781, 4053545, 2070117, 2070117, 2070117, 2070117, 4053545, 4053545, 4053545, 4053545, 5642147, 3361289, 3466072, 2475802, 2225206]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[98181052, 98181052, 98181052, 98181052, 98181052, 105515182, 105515183, 97387662, 105515183, 105515183, 107834235, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 69810788, 115463910, 112196064, 155395552, 169722927],[4036180, 4036180, 4036180, 4036180, 4036180, 3738113, 3738113, 4069705, 3738113, 3738113, 3657514, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5748465, 3394310, 3505918, 2480094, 2241602]⟩,
⟨58946,102953531205,18105722451,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 117801668, 117801668, 108791990, 117801668, 117801668, 115244990, 102544656, 192149976, 192149976, 192149976, 192149976, 102544656, 102544656, 102544656, 102544656, 72176477, 117093137, 114907768, 155854398, 170969511],[3485367, 3485367, 3485367, 3485367, 3485367, 3328883, 3328883, 3624227, 3328883, 3328883, 3400437, 3851796, 1967488, 1967488, 1967488, 1967488, 3851796, 3851796, 3851796, 3851796, 5559685, 3348713, 3411672, 2472456, 2223197]⟩,
⟨51784,101319289063,13278923968,0,0,0,0,[92433427, 92433427, 92433427, 92433427, 92433427, 100653030, 100653030, 92900027, 100653030, 100653030, 104918082, 96060874, 174931743, 174931743, 174931743, 174931743, 96060874, 96060874, 96060874, 96060874, 68879883, 115467789, 112957437, 155214995, 170440309],[4297687, 4297687, 4297687, 4297687, 4297687, 3931727, 3931727, 4274130, 3931727, 3931727, 3758866, 4125768, 2175362, 2175362, 2175362, 2175362, 4125768, 4125768, 4125768, 4125768, 5832926, 3394201, 3479456, 2483100, 2229660]⟩,
⟨46746,101315389719,10688858393,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096252, 105096252, 115184120, 105096252, 105096252, 125296919, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75385293, 115463910, 112196064, 156476776, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3402140, 3752673, 3752673, 3119113, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5310858, 3394310, 3505918, 2462096, 2241602]⟩,
⟨49416,101315389719,12570013049,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 105096252, 105096252, 103964007, 105096252, 105096252, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3752673, 3752673, 3792025, 3752673, 3752673, 3508990, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5639376, 3394310, 3505918, 2475690, 2241602]⟩,
⟨48940,101725575654,13042936495,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 108767823, 108767823, 110654882, 108767823, 108767823, 116455533, 95414757, 179225016, 179225016, 179225016, 179225016, 95414757, 95414757, 95414757, 95414757, 72562912, 115849121, 112570372, 155929351, 170075608],[3402443, 3402443, 3402443, 3402443, 3402443, 3625067, 3625067, 3559482, 3625067, 3625067, 3366557, 4153070, 2123530, 2123530, 2123530, 2123530, 4153070, 4153070, 4153070, 4153070, 5528935, 3383529, 3492909, 2471208, 2235731]⟩,
⟨54848,101315389719,15445190180,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 110663331, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3559188, 3752673, 3752673, 3366404, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5528796, 3394310, 3505918, 2471203, 2241602]⟩,
⟨50132,102434415134,12496810333,0,0,0,0,[109526355, 109526355, 109526355, 109526355, 109526355, 115112641, 115112641, 106245856, 115112641, 115112641, 113590463, 104001130, 189391353, 189391353, 189391353, 189391353, 104001130, 104001130, 104001130, 104001130, 71648313, 116576846, 115385245, 155751956, 170884725],[3598704, 3598704, 3598704, 3598704, 3598704, 3404551, 3404551, 3712718, 3404551, 3404551, 3457455, 3790734, 2000793, 2000793, 2000793, 2000793, 3790734, 3790734, 3790734, 3790734, 5601711, 3363162, 3396512, 2474161, 2224221]⟩,
⟨51867,104938056243,16724826858,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 107845611, 107845611, 99538585, 107845611, 107845611, 109231947, 97587160, 182124324, 182124324, 182124324, 182124324, 97587160, 97587160, 97587160, 97587160, 70256971, 116582043, 113282551, 155482093, 170661373],[3919774, 3919774, 3919774, 3919774, 3919774, 3657119, 3657119, 3978817, 3657119, 3657119, 3608936, 4061275, 2088527, 2088527, 2088527, 2088527, 4061275, 4061275, 4061275, 4061275, 5712422, 3363017, 3468157, 2478653, 2226917]⟩]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 103579209074006929 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 ![5000000000000,1490000000000,0,0] 103579209074006929 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 103579209074006929 ≤ 105954052344618341 := by decide +kernel
end p_31_31_0_0_0_v

namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![526251918770,3576047932,0,0],
![0,0,0,0],
![0,674233397,0,3373737],
![0,0,0,0],
![0,0,0,0],
![305724262379,45556480064,9077510762,692441750],
![0,15090092119,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,418294952161,0,471928960],
![3490506966796,0,63678305990,1388185424],
![43732597226555,0,0,99146952],
![0,907879778645,40266666103,0],
![16790647291951,0,24345492210,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780316195768,99070322300,15383060135,563642407]
  | some i => match i.val with
    | 1 => ![440467756696,136335265118,15413067098,406863627]
    | 3 => ![440467756696,136335265118,15413067098,406863627]
    | 4 => ![440467756696,136335265118,15413067098,406863627]
    | 5 => ![757044002008,99012059785,15407418494,582311423]
    | 7 => ![862941400797,101364233565,16723719730,514756961]
    | 9 => ![728151733688,103248843902,15407302376,606339611]
    | 10 => ![828644200797,107704006632,17055620152,529103395]
    | 12 => ![667831000797,98944543672,15826838435,663397645]
    | 13 => ![961643385788,99077445873,15383060135,561363185]
    | 15 => ![777269781648,99063527334,15383060135,565819783]
    | 16 => ![657279071008,99996836654,15383060135,674007747]
    | 17 => ![835221503588,101488469157,15407831821,561363041]
    | 18 => ![658163001208,98929195688,15805085435,673118891]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,136334485115,15411991386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4923413, 4923413, 5348674, 4923413, 4923413, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,136334485115,15411991386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4923413, 4923413, 5348674, 4923413, 4923413, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,136334485115,15411991386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4923413, 4923413, 5348674, 4923413, 4923413, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,99011279782,15406395570,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586637, 96343500, 103936882, 103936882, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 104095281, 103936882, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3934532, 3934532, 4113826, 3792967, 3792967, 5163205, 4522211, 3009143, 3009143, 3009143, 3009143, 4522211, 4522211, 4522211, 4522211, 6210644, 3787462, 3792967, 2483125, 2241602]⟩,
⟨49888,101363453562,12737261042,0,0,0,0,[106535897, 106535897, 106535897, 106535897, 106535897, 112997616, 112997616, 104293745, 112997616, 112997616, 82686943, 92809921, 137865377, 137865377, 137865377, 137865377, 92809921, 92809921, 92809921, 92809921, 66463656, 108591583, 105518236, 155533343, 170703790],[3702638, 3702638, 3702638, 3702638, 3702638, 3478060, 3478060, 3780565, 3478060, 3478060, 4828122, 4278679, 2820066, 2820066, 2820066, 2820066, 4278679, 4278679, 4278679, 4278679, 6052149, 3631192, 3738007, 2477800, 2226405]⟩,
⟨53272,103248063899,15406269674,0,0,0,0,[89895233, 89895233, 89895233, 89895233, 89895233, 102033781, 102033781, 94174423, 102033781, 102033781, 76111210, 87986220, 126901543, 126901543, 126901543, 126901543, 87986220, 87986220, 87986220, 87986220, 64364526, 106964169, 103936882, 155126198, 169722927],[4425832, 4425832, 4425832, 4425832, 4425832, 3873383, 3873383, 4209790, 3873383, 3873383, 5260665, 4522211, 3074204, 3074204, 3074204, 3074204, 4522211, 4522211, 4522211, 4522211, 6256818, 3687753, 3792967, 2484578, 2241602]⟩,
⟨58946,107703226629,17054573796,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 110207858, 110207858, 101718874, 110207858, 110207858, 81013741, 93906877, 135075619, 135075619, 135075619, 135075619, 93906877, 93906877, 93906877, 93906877, 65929531, 108382314, 105877852, 155429745, 170618047],[3862064, 3862064, 3862064, 3862064, 3862064, 3575018, 3575018, 3886689, 3575018, 3575018, 4927593, 4223298, 2881303, 2881303, 2881303, 2881303, 4223298, 4223298, 4223298, 4223298, 6100610, 3638465, 3725509, 2479525, 2227441]⟩,
⟨51784,98943763669,13808954288,0,0,0,0,[82448217, 82448217, 82448217, 82448217, 82448217, 97127255, 97127256, 89645832, 97127255, 97127255, 73168443, 88097870, 121995017, 121995017, 121995017, 121995017, 88097870, 88097870, 88097870, 88097870, 63425125, 103966220, 104460206, 154943993, 170216014],[4842314, 4842314, 4842314, 4842314, 4842314, 4080708, 4080708, 4438423, 4080708, 4080708, 5480753, 4516574, 3211523, 3211523, 3211523, 3211523, 4516574, 4516574, 4516574, 4516574, 6353219, 3791948, 3774779, 2487611, 2233394]⟩,
⟨46746,99076665870,11171505399,0,0,0,0,[112282179, 112282179, 112282179, 112282179, 112282179, 103936882, 103936882, 111703805, 103936882, 103936882, 87502144, 87986220, 145893846, 145893846, 145893846, 145893846, 87986220, 87986220, 87986220, 87986220, 68000783, 104220269, 103936882, 155831483, 169722927],[3502925, 3502925, 3502925, 3502925, 3502925, 3792967, 3792967, 3523026, 3792967, 3792967, 4546651, 4522211, 2643836, 2643836, 2643836, 2643836, 4522211, 4522211, 4522211, 4522211, 5912686, 3783118, 3792967, 2472838, 2241602]⟩,
⟨49416,99062747331,13055230193,0,0,0,0,[95959160, 95959160, 95959160, 95959160, 95959160, 103223725, 103223725, 97861946, 103936882, 103936882, 78507434, 87986220, 130896810, 130896810, 130896810, 130896810, 87986220, 87986220, 87986220, 87986220, 65129458, 104087054, 103936882, 155274564, 169722927],[4130066, 4130066, 4130066, 4130066, 4130066, 3823102, 3823102, 4049664, 3792967, 3792967, 5094979, 4522211, 2973031, 2973031, 2973031, 2973031, 4522211, 4522211, 4522211, 4522211, 6178321, 3787748, 3792967, 2482108, 2241602]⟩,
⟨48940,99996056651,13402695502,0,0,0,0,[81145504, 81145504, 81145504, 81145504, 81145504, 96268953, 96268953, 88853641, 96268953, 96268953, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 105977733, 103936882, 154912120, 169722927],[4919760, 4919760, 4919760, 4919760, 4919760, 4116976, 4116976, 4478418, 4116976, 4116976, 5521714, 4522211, 3235545, 3235545, 3235545, 3235545, 4522211, 4522211, 4522211, 4522211, 6370082, 3722037, 3792967, 2488141, 2241602]⟩,
⟨54848,101487689154,15406805617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 102212692, 103936882, 103936882, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 106964169, 103936882, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3792967, 3792967, 3865823, 3792967, 3792967, 4908516, 4522211, 2869559, 2869559, 2869559, 2869559, 4522211, 4522211, 4522211, 4522211, 6091316, 3687753, 3792967, 2479194, 2241602]⟩,
⟨50132,98928415685,13261498300,0,0,0,0,[81254640, 81254640, 81254640, 81254640, 81254640, 96340857, 96340858, 88920008, 96340857, 96340857, 72696788, 87986220, 121208619, 121208619, 121208619, 121208619, 87986220, 87986220, 87986220, 87986220, 63274561, 103936882, 104434554, 154914790, 170191844],[4913272, 4913272, 4913272, 4913272, 4913272, 4113938, 4113937, 4475068, 4113938, 4113938, 5518283, 4522211, 3233532, 3233532, 3233532, 3233532, 4522211, 4522211, 4522211, 4522211, 6368669, 3792967, 3775671, 2488097, 2233796]⟩,
⟨45067,99069542297,12892570579,0,0,0,0,[96335274, 96335274, 96335274, 96335274, 96335274, 103571885, 103571885, 98090664, 103936882, 103936882, 78656059, 87986220, 131144615, 131144615, 131144615, 131144615, 87986220, 87986220, 87986220, 87986220, 65176902, 104206652, 103936882, 155283766, 169722927],[4114173, 4114173, 4114173, 4114173, 4114173, 3808390, 3808390, 4039999, 3792967, 3792967, 5084702, 4522211, 2967591, 2967591, 2967591, 2967591, 4522211, 4522211, 4522211, 4522211, 6173452, 3783591, 3792967, 2481955, 2241602]⟩]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 98263253571597525 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 ![5000000000000,1490000000000,0,0] 98263253571597525 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 98263253571597525 ≤ 100609495833192467 := by decide +kernel
end p_31_31_11_0_0_v

namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136637451661,0,0,0],
![0,0,0,146685459],
![77660354760,22920858880,0,0],
![0,0,0,720074792],
![0,0,0,0],
![570362486472,51078323387,0,0],
![0,0,4043441536,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,418430105975,0,1788071206],
![3490506966796,0,66486388994,0],
![43732597226555,0,0,0],
![0,706155814864,40458296450,0],
![16790647291951,201723963781,24153861863,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761162388408,90358433672,17609046357,611118587]
  | some i => match i.val with
    | 1 => ![440467756696,126471894021,17639053319,406863627]
    | 3 => ![440467756696,126471894021,17639053319,406863627]
    | 4 => ![440467756696,126471894021,17639053319,406863627]
    | 5 => ![757044002008,90229549585,17609046357,616725715]
    | 7 => ![894585000797,92851247179,19539696544,528917907]
    | 9 => ![729647131708,92689783491,17633288597,634730951]
    | 10 => ![828644200797,96821824019,19463941232,566002859]
    | 12 => ![687904200797,89736943548,19312723698,668075499]
    | 13 => ![1038635030448,91496531297,17609046357,561608407]
    | 15 => ![840442981908,91496531297,17609046357,561608407]
    | 16 => ![664404475388,90811658832,17609046357,688613073]
    | 17 => ![835221503588,91496531297,17633818042,561608407]
    | 18 => ![681565800797,89691713118,20038553186,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 104964984, 103936882, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 4167061, 4167061, 5500241, 3796962, 3796962, 5322813, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6210644, 3757235, 3792967, 2483125, 2241602]⟩,
⟨49888,92850467176,14581583690,0,0,0,0,[110442502, 110442502, 110442502, 110442502, 110442502, 110243929, 110243929, 83249405, 118546298, 118546298, 81922361, 84831171, 159345038, 159345038, 159345038, 159345038, 84831171, 84831171, 84831171, 84831171, 66956454, 109307591, 106213980, 155628926, 170782899],[3566863, 3566863, 3566863, 3566863, 3566863, 3573765, 3573765, 4794683, 3308043, 3308043, 4873576, 4700648, 2414351, 2414351, 2414351, 2414351, 4700648, 4700648, 4700648, 4700648, 6007437, 3606307, 3713826, 2476209, 2225450]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 106964169, 103936882, 155130715, 169722927],[4416512, 4416512, 4416512, 4416512, 4416512, 4288718, 4288718, 5663905, 3920723, 3920723, 5424465, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6254428, 3687753, 3792967, 2484503, 2241602]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 108382314, 106092869, 155429745, 170618047],[3862064, 3862064, 3862064, 3862064, 3862064, 3824339, 3824339, 5109398, 3530220, 3530220, 5081289, 4722610, 2425902, 2425902, 2425902, 2425902, 4722610, 4722610, 4722610, 4722610, 6100610, 3638465, 3718036, 2479525, 2227441]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 104023342, 105946327, 155004626, 170266197],[4694988, 4694988, 4694988, 4694988, 4694988, 4514019, 4514018, 5936997, 4109289, 4109289, 5586507, 4749185, 2446293, 2446293, 2446293, 2446293, 4749185, 4749185, 4749185, 4749185, 6321139, 3789962, 3723129, 2486601, 2232558]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 106964169, 103936882, 156064044, 169722927],[3037123, 3037123, 3037123, 3037123, 3037123, 3794625, 3794625, 4215366, 3295980, 3295980, 4473559, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5803899, 3687753, 3792967, 2468966, 2241602]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 106964169, 103936882, 155465385, 169722927],[3800512, 3800512, 3800512, 3800512, 3800512, 3794625, 3794625, 5048150, 3486381, 3486381, 5041489, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6083938, 3687753, 3792967, 2478932, 2241602]⟩,
⟨48940,90810878829,15313313680,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 106077716, 103936882, 154933643, 169722927],[4867463, 4867463, 4867463, 4867463, 4867463, 4652786, 4652786, 6097065, 4221696, 4221696, 5677730, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6358695, 3718562, 3792967, 2487783, 2241602]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 106964169, 103936882, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3794625, 3794625, 5075254, 3505780, 3505780, 5059101, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6091316, 3687753, 3792967, 2479194, 2241602]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 103936882, 106802258, 154985480, 170250351],[4741509, 4741509, 4741509, 4741509, 4741509, 4548229, 4548229, 5980171, 4137922, 4137922, 5611112, 4593968, 2457573, 2457573, 2457573, 2457573, 4593968, 4593968, 4593968, 4593968, 6331269, 3792967, 3693381, 2486920, 2232822]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 105211352, 103936882, 155225910, 169722927],[4220081, 4220081, 4220081, 4220081, 4220081, 4129175, 4129175, 5475639, 3780951, 3780951, 5308920, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6204063, 3748673, 3792967, 2482918, 2241602]⟩]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 96675667447246066 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 ![5000000000000,1490000000000,0,0] 96675667447246066 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 96675667447246066 ≤ 99021909708841008 := by decide +kernel
end p_31_31_15_0_0_v

namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746400,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![276120716835,1466848245,0,0],
![0,0,0,0],
![0,0,0,3844442],
![0,0,0,0],
![0,0,0,0],
![913182493446,25672938519,10427664556,609698298],
![0,59200998535,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145072,400634413147,0,1653441853],
![4092688924308,0,68934372844,0],
![0,0,0,150637682],
![40782397446694,715236937523,51432601297,0],
![16133335159506,186472474316,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733914139,104938836246,16725880423,541254299]
  | some i => match i.val with
    | 1 => ![440467767739,134573645319,15810633139,407526438]
    | 3 => ![440467767739,134573645319,15810633139,407526438]
    | 4 => ![440467767739,134573645319,15810633139,407526438]
    | 5 => ![1071753444445,101316169722,15780626203,555400037]
    | 7 => ![1106444314139,102502480107,16752826003,521610629]
    | 9 => ![1021083387205,101362972459,15804868417,555400037]
    | 10 => ![1172989114139,102954311208,18106768807,492675371]
    | 12 => ![961308314139,101320069066,20233040022,588783746]
    | 13 => ![1379033404645,101316169722,15780626203,555400037]
    | 15 => ![1108680207905,101316169722,15780626203,555400037]
    | 16 => ![1211622321725,101623053790,15961190503,549123989]
    | 17 => ![1197915444545,101316169722,15780626203,555400037]
    | 18 => ![1139503114139,102418444372,21286527382,504648703]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2862185,100334165,3945200,[64841801, 64841801, 64841801, 64841801, 64841801, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5177627, 5177627, 5624890, 5177627, 5177627, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,134572865316,15809557427,135946601,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5177627, 5177627, 5624890, 5177627, 5177627, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,134572865316,15809557427,135946601,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 5177627, 5177627, 5624890, 5177627, 5177627, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,101315389719,14895264843,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 105096251, 105096251, 101191711, 105096251, 105096251, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463910, 112196064, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3752673, 3752673, 3908965, 3752673, 3752673, 3571601, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5685135, 3394310, 3505918, 2582506, 2355825]⟩,
⟨49888,102501700104,12490662049,0,0,0,0,[106388808, 106388808, 106388808, 106388808, 106388808, 112458462, 112458462, 103796121, 112458462, 112458462, 111998577, 97770105, 183649250, 183649250, 183649250, 183649250, 97770105, 97770105, 97770105, 97770105, 71140145, 116643765, 113342526, 149347966, 163941182],[3707750, 3707750, 3707750, 3707750, 3707750, 3496798, 3496798, 3798915, 3496798, 3496798, 3512781, 4053545, 2070117, 2070117, 2070117, 2070117, 4053545, 4053545, 4053545, 4053545, 5642147, 3361289, 3466072, 2580762, 2337844]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[98181052, 98181052, 98181052, 98181052, 98181052, 105515182, 105515183, 97387662, 105515183, 105515183, 107834235, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69810788, 115463910, 112196064, 149090125, 162860960],[4036180, 4036180, 4036180, 4036180, 4036180, 3738113, 3738113, 4069705, 3738113, 3738113, 3657514, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5748465, 3394310, 3505918, 2585054, 2355825]⟩,
⟨58946,102953531205,18105722451,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 117801668, 117801668, 108791990, 117801668, 117801668, 115244990, 102544656, 192149976, 192149976, 192149976, 192149976, 102544656, 102544656, 102544656, 102544656, 72176477, 117093137, 114907768, 149548971, 164107544],[3485367, 3485367, 3485367, 3485367, 3485367, 3328883, 3328883, 3624227, 3328883, 3328883, 3400437, 3851796, 1967488, 1967488, 1967488, 1967488, 3851796, 3851796, 3851796, 3851796, 5559685, 3348713, 3411672, 2577416, 2335075]⟩,
⟨51784,101319289063,13278923968,0,0,0,0,[92433427, 92433427, 92433427, 92433427, 92433427, 100653030, 100653030, 92900027, 100653030, 100653030, 104918082, 96060874, 174931743, 174931743, 174931743, 174931743, 96060874, 96060874, 96060874, 96060874, 68879883, 115467789, 117446963, 148909568, 163578342],[4297687, 4297687, 4297687, 4297687, 4297687, 3931727, 3931727, 4274130, 3931727, 3931727, 3758866, 4125768, 2175362, 2175362, 2175362, 2175362, 4125768, 4125768, 4125768, 4125768, 5832926, 3394201, 3338810, 2588059, 2343884]⟩,
⟨46746,101315389719,10688858393,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096251, 115184120, 105096251, 105096251, 125296919, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75385293, 115463910, 112196064, 150171349, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3402140, 3752673, 3752673, 3119113, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5310858, 3394310, 3505918, 2567056, 2355825]⟩,
⟨49416,101315389719,12570013049,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 105096252, 105096252, 103964007, 105096252, 105096252, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3752673, 3752673, 3792025, 3752673, 3752673, 3508990, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5639376, 3394310, 3505918, 2580649, 2355825]⟩,
⟨48940,101622273787,13064424421,0,0,0,0,[116502109, 116502109, 116502109, 116502109, 116502109, 107843169, 107843169, 111692392, 107843169, 107843169, 117129727, 94922495, 178300362, 178300362, 178300362, 178300362, 94922495, 94922495, 94922495, 94922495, 72778131, 115683042, 112408994, 149665667, 163061587],[3365254, 3365254, 3365254, 3365254, 3365254, 3657204, 3657204, 3523423, 3657204, 3657204, 3347689, 4173870, 2134693, 2134693, 2134693, 2134693, 4173870, 4173870, 4173870, 4173870, 5511810, 3388177, 3498517, 2575473, 2352486]⟩,
⟨54848,101315389719,15445190180,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 110663331, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3559188, 3752673, 3752673, 3366404, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5528796, 3394310, 3505918, 2576162, 2355825]⟩,
⟨50132,102417664369,12500463816,0,0,0,0,[109567546, 109567546, 109567546, 109567546, 109567546, 114962705, 114962705, 106278017, 114962705, 114962705, 113611362, 104020265, 189426199, 189426199, 189426199, 189426199, 104020265, 104020265, 104020265, 104020265, 71654984, 116560186, 118689283, 149447823, 164023829],[3597272, 3597272, 3597272, 3597272, 3597272, 3409763, 3409763, 3711601, 3409763, 3409763, 3456729, 3790069, 2000372, 2000372, 2000372, 2000372, 3790069, 3790069, 3790069, 3790069, 5601180, 3363628, 3304041, 2579099, 2336468]⟩,
⟨51867,104938056243,16724826858,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 107845611, 107845611, 99538585, 107845611, 107845611, 109231947, 97587160, 182124324, 182124324, 182124324, 182124324, 97587160, 97587160, 97587160, 97587160, 70256971, 116582043, 113282551, 149176666, 163799406],[3919774, 3919774, 3919774, 3919774, 3919774, 3657119, 3657119, 3978817, 3657119, 3657119, 3608936, 4061275, 2088527, 2088527, 2088527, 2088527, 4061275, 4061275, 4061275, 4061275, 5712422, 3363017, 3468157, 2583613, 2340204]⟩]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 101536326589023830 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 ![5000000000000,1490000000000,0,0] 101536326589023830 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 101536326589023830 ≤ 103911169859635242 := by decide +kernel
end p_31_31_16_0_0_v

namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![250834084016,0,0,422694259],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![211741498229,3079130915,0,0],
![0,0,0,0],
![0,0,0,2912609],
![0,0,0,0],
![0,0,0,0],
![960615374436,25275076835,10427664557,610630131],
![0,59598860219,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,400634413147,0,1645154307],
![4092688924308,0,68934372844,0],
![0,0,0,158925228],
![40782397446694,714960018463,51432601297,0],
![16133335159506,186749393375,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049637019480,99703887051,15780626202,570207516]
  | some i => match i.val with
    | 1 => ![440467767738,134573645319,15810633139,406356251]
    | 3 => ![440467767738,134573645319,15810633139,406356251]
    | 4 => ![440467767738,134573645319,15810633139,406356251]
    | 5 => ![1071753482780,99703887051,15780626202,560595733]
    | 7 => ![1152218251754,100969344132,16817688102,525625387]
    | 9 => ![1085462677380,101362972459,15804868417,555400037]
    | 10 => ![1172989051754,103783625524,17923234380,516620651]
    | 12 => ![1015281851754,99703887051,19439145813,588047245]
    | 13 => ![1379033442980,99703887051,15780626202,555400037]
    | 15 => ![1108680246240,99703887051,15780626202,555400037]
    | 16 => ![1211622360060,100010771119,15961190502,549123989]
    | 17 => ![1197915482880,99703887051,15805397862,555400037]
    | 18 => ![1162493851754,100447486689,18565076597,521163065]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2862185,100334165,3945200,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6051459, 6051459, 6051459, 6051459, 6051459, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,134572865316,15809557427,135946600,2862185,100334165,3945200,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6051459, 6051459, 6051459, 6051459, 6051459, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,134572865316,15809557427,135946600,2862185,100334165,3945200,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6051459, 6051459, 6051459, 6051459, 6051459, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,99703107048,15252924519,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 96358436, 104400062, 104400062, 109479449, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70335979, 115463910, 112196064, 149191991, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4113195, 3776869, 3776869, 3600334, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5706135, 3394310, 3505918, 2583358, 2355825]⟩,
⟨49888,100968564129,12822813103,0,0,0,0,[110790143, 110790143, 110790143, 110790143, 110790143, 110945094, 110945094, 102399323, 110945094, 110945094, 113404935, 98003421, 184087507, 184087507, 184087507, 184087507, 98003421, 98003421, 98003421, 98003421, 71589088, 116722481, 113419014, 149435042, 164013251],[3554781, 3554781, 3554781, 3554781, 3554781, 3549395, 3549395, 3857937, 3549395, 3549395, 3463903, 4043686, 2064826, 2064826, 2064826, 2064826, 4043686, 4043686, 4043686, 4043686, 5606424, 3359086, 3463414, 2579312, 2336645]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[104371361, 104371361, 104371361, 104371361, 104371361, 105515182, 105515182, 97387662, 105515182, 105515182, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463910, 112196064, 149233401, 162860960],[3777867, 3777867, 3777867, 3777867, 3777867, 3738113, 3738113, 4069705, 3738113, 3738113, 3577090, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5689147, 3394310, 3505918, 2582669, 2355825]⟩,
⟨58946,103782845521,17922188024,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 112634626, 112634626, 103958716, 112634626, 112634626, 114418259, 101884460, 190771552, 190771552, 190771552, 190771552, 101884460, 101884460, 101884460, 101884460, 71912565, 118031860, 114691336, 149497783, 164065178],[3485367, 3485367, 3485367, 3485367, 3485367, 3490675, 3490675, 3792209, 3490675, 3490675, 3428685, 3879692, 1984130, 1984130, 1984130, 1984130, 3879692, 3879692, 3879692, 3879692, 5580684, 3322441, 3419194, 2578268, 2335780]⟩,
⟨51784,99703107048,13639528604,0,0,0,0,[97623187, 97623187, 97623187, 97623187, 97623187, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463911, 116510767, 149021412, 163670910],[4059753, 4059753, 4059753, 4059753, 4059753, 3967491, 3967491, 4313571, 3967491, 3967491, 3696084, 4129351, 2139001, 2139001, 2139001, 2139001, 4129351, 4129351, 4129351, 4129351, 5780608, 3394310, 3365011, 2586197, 2342343]⟩,
⟨46746,99703107048,11036450797,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 105096251, 105096251, 115184121, 105096251, 105096251, 124470188, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 75121380, 115463911, 112196064, 150120161, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3402140, 3752673, 3752673, 3142250, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5329106, 3394310, 3505918, 2567908, 2355825]⟩,
⟨49416,99703107048,12917297286,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 105096251, 105096251, 99130733, 105096251, 105096251, 111280941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70911059, 115463910, 112196064, 149303532, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3752673, 3752673, 3996051, 3752673, 3752673, 3537723, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5660375, 3394310, 3505918, 2581501, 2355825]⟩,
⟨48940,100009991116,13399796979,0,0,0,0,[116502109, 116502109, 116502109, 116502109, 116502109, 107843169, 107843169, 106859117, 107843169, 107843169, 116302996, 94922495, 178300362, 178300362, 178300362, 178300362, 94922495, 94922495, 94922495, 94922495, 72514218, 115683042, 112408994, 149614479, 163061587],[3365254, 3365254, 3365254, 3365254, 3365254, 3657204, 3657204, 3691404, 3657204, 3657204, 3370826, 4173870, 2134693, 2134693, 2134693, 2134693, 4173870, 4173870, 4173870, 4173870, 5532810, 3388177, 3498517, 2576325, 2352486]⟩,
⟨54848,99703107048,15804371658,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 105830057, 105096252, 105096252, 115634293, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72300752, 115463910, 112196064, 149573076, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3727170, 3752673, 3752673, 3389541, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5549796, 3394310, 3505918, 2577015, 2355825]⟩,
⟨50132,100446706686,12930346263,0,0,0,0,[111778182, 111778182, 111778182, 111778182, 111778182, 111752207, 111752207, 103170765, 111752207, 111752207, 113906233, 104290244, 189917844, 189917844, 189917844, 189917844, 104290244, 104290244, 104290244, 104290244, 71749114, 116203463, 115480025, 149466081, 164038940],[3520441, 3520441, 3520441, 3520441, 3520441, 3521344, 3521344, 3825340, 3521344, 3521344, 3446480, 3780686, 1994437, 1994437, 1994437, 1994437, 3780686, 3780686, 3780686, 3780686, 5593690, 3373612, 3393859, 2578796, 2336217]⟩,
⟨45067,99703107048,12771666354,0,0,0,0,[100926588, 100926588, 100926588, 100926588, 100926588, 102601107, 102601107, 94698049, 102601107, 102601107, 108400497, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69991552, 115463910, 112196064, 149125186, 162860960],[3920167, 3920167, 3920167, 3920167, 3920167, 3849411, 3849411, 4183354, 3849411, 3849411, 3637833, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5733541, 3394310, 3505918, 2584470, 2355825]⟩]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 100797434057701659 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 ![5000000000000,1490000000000,0,0] 100797434057701659 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 100797434057701659 ≤ 103143676319296601 := by decide +kernel
end p_31_31_17_0_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace p_31_31_23_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136637451661,0,0,0],
![0,0,0,0],
![77660354760,22920858880,0,146685459],
![0,0,0,0],
![0,0,0,609384763],
![1116180037232,75653074038,5791161372,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,260327847338,0,277524498],
![4092688924308,139697874793,71742455848,1377818657],
![40782397446694,0,0,0],
![0,901709411838,28258837872,0],
![16133335159506,0,23173763426,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750447978545,91040906009,17609046382,618281639]
  | some i => match i.val with
    | 1 => ![440467767738,126471894021,17639053319,406863627]
    | 3 => ![440467767738,126471894021,17639053319,406863627]
    | 4 => ![440467767738,126471894021,17639053319,406863627]
    | 5 => ![757044017985,91040906009,17609046382,613871979]
    | 7 => ![929371011839,93646713274,18641289682,525732599]
    | 9 => ![729647147685,92689783491,17633288597,634730951]
    | 10 => ![828644211839,96821824019,19463941232,566002859]
    | 12 => ![687904211839,89736943548,19312707210,668075499]
    | 13 => ![1038635046425,91496531297,17609046382,561608935]
    | 15 => ![840442997885,91496531297,17609046382,561608935]
    | 16 => ![664404491365,91040906009,17609046382,688613073]
    | 17 => ![835221519565,91496531297,17633818042,561608935]
    | 18 => ![681565811839,89691713118,20476415066,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411047, 115463910, 112196064, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 115463910, 112196064, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68872021, 115463910, 112196064, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 4147779, 4147779, 5500241, 3796962, 3796962, 3881561, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5833639, 3394310, 3505918, 2588085, 2355825]⟩,
⟨49888,93645933271,14409247442,0,0,0,0,[114737112, 114737112, 114737112, 114737112, 114737112, 113962803, 113962803, 85860992, 122265171, 122265171, 110247266, 87885073, 165081420, 165081420, 165081420, 165081420, 87885073, 87885073, 87885073, 87885073, 71555742, 116716634, 113413333, 149428574, 164007897],[3417603, 3417603, 3417603, 3417603, 3417603, 3444514, 3444514, 4639425, 3203962, 3203962, 3573649, 4527318, 2318864, 2318864, 2318864, 2318864, 4527318, 4527318, 4527318, 4527318, 5609077, 3359250, 3463611, 2579420, 2336734]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68445357, 115463910, 112196064, 148825288, 162860960],[4416512, 4416512, 4416512, 4416512, 4416512, 4288718, 4288718, 5663905, 3920723, 3920723, 3938037, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5872350, 3394310, 3505918, 2589462, 2355825]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 117682694, 114352051, 149124318, 163756080],[3862064, 3862064, 3862064, 3862064, 3862064, 3824339, 3824339, 5109398, 3530220, 3530220, 3744436, 4382753, 2229348, 2229348, 2229348, 2229348, 4382753, 4382753, 4382753, 4382753, 5733898, 3332213, 3430986, 2584485, 2340925]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 115508895, 114205509, 148699199, 163404230],[4694988, 4694988, 4694988, 4694988, 4694988, 4514019, 4514018, 5936997, 4109289, 4109289, 4024087, 4412737, 2243309, 2243309, 2243309, 2243309, 4412737, 4412737, 4412737, 4412737, 5931332, 3393051, 3436079, 2591561, 2346782]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 115463910, 112196064, 149758617, 162860960],[3037123, 3037123, 3037123, 3037123, 3037123, 3794625, 3794625, 4215366, 3295980, 3295980, 3391124, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5473678, 3394310, 3505918, 2573926, 2355825]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70170826, 115463910, 112196064, 149159958, 162860960],[3800512, 3800512, 3800512, 3800512, 3800512, 3794625, 3794625, 5048150, 3486381, 3486381, 3724430, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5719276, 3394310, 3505918, 2583891, 2355825]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 115463910, 112196064, 148628216, 162860960],[4867463, 4867463, 4867463, 4867463, 4867463, 4652786, 4652786, 6097065, 4221696, 4221696, 4072530, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5964536, 3394310, 3505918, 2592743, 2355825]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70089513, 115463910, 112196064, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3794625, 3794625, 5075254, 3505780, 3505780, 3733283, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5725747, 3394310, 3505918, 2584154, 2355825]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 115463910, 115577806, 148680053, 163388384],[4741509, 4741509, 4741509, 4741509, 4741509, 4548229, 4548229, 5980171, 4137922, 4137922, 4037153, 4427030, 2144558, 2144558, 2144558, 2144558, 4427030, 4427030, 4427030, 4427030, 5940288, 3394310, 3391122, 2591880, 2347046]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68769300, 115463910, 112196064, 148888119, 162860960],[4286862, 4286862, 4286862, 4286862, 4286862, 4177574, 4177574, 5539644, 3826758, 3826758, 3895158, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5842959, 3394310, 3505918, 2588416, 2355825]⟩]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 96775371818822219 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 ![5000000000000,1490000000000,0,0] 96775371818822219 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 96775371818822219 ≤ 99121614080417161 := by decide +kernel
end p_31_31_23_0_0_v

namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3576047932,0,0],
![526251918770,0,0,0],
![0,0,0,0],
![0,674233397,0,3373737],
![0,0,0,0],
![0,0,0,0],
![305724262379,60646572182,9077510762,143326096],
![0,0,0,549115654],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,306736349557,0,471928960],
![3490506966797,111558602605,60706992584,1612885276],
![0,0,0,0],
![41645122547958,722164956958,38042307621,0],
![16133335159506,185714821688,23365393773,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780316211744,99070322300,15383060160,563642407]
  | some i => match i.val with
    | 1 => ![440467767737,136335265118,15413067098,406863627]
    | 3 => ![440467767737,136335265118,15413067098,406863627]
    | 4 => ![440467767737,136335265118,15413067098,406863627]
    | 5 => ![757044017984,99012059785,15407418494,582311423]
    | 7 => ![862941411838,100089706016,16723719624,514754245]
    | 9 => ![728151749664,103248843902,15407302376,606339611]
    | 10 => ![828644211838,107704006632,17055620152,529103395]
    | 12 => ![667831011838,99237420352,15883734024,663397645]
    | 13 => ![961643401764,99077445873,15383060160,561363325]
    | 15 => ![777269797624,99063527334,15383060160,565819783]
    | 16 => ![657279086984,100157210956,15383060160,674007747]
    | 17 => ![835221519564,101488469157,15407831821,561363325]
    | 18 => ![658163017184,100080136264,15859559512,673118891]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,136334485115,15411991386,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 4923413, 4923413, 5348674, 4923413, 4923413, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,136334485115,15411991386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 4923413, 4923413, 5348674, 4923413, 4923413, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,136334485115,15411991386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 4923413, 4923413, 5348674, 4923413, 4923413, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,99011279782,15406395570,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 96343500, 103936882, 103936882, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103358207, 100432974, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 3934532, 3934532, 4113826, 3792967, 3792967, 5163205, 4522211, 3009143, 3009143, 3009143, 3009143, 4522211, 4522211, 4522211, 4522211, 6210644, 3817419, 3941025, 2588085, 2355825]⟩,
⟨49888,100088926013,13013385062,0,0,0,0,[106535897, 106535897, 106535897, 106535897, 106535897, 112997616, 112997616, 104293745, 112997616, 112997616, 82686943, 92809921, 137865377, 137865377, 137865377, 137865377, 92809921, 92809921, 92809921, 92809921, 66463656, 104985620, 102014329, 149227916, 163841823],[3702638, 3702638, 3702638, 3702638, 3702638, 3478060, 3478060, 3780565, 3478060, 3478060, 4828122, 4278679, 2820066, 2820066, 2820066, 2820066, 4278679, 4278679, 4278679, 4278679, 6052149, 3756518, 3874205, 2582760, 2339498]⟩,
⟨53272,103248063899,15406269674,0,0,0,0,[89895233, 89895233, 89895233, 89895233, 89895233, 102033781, 102033781, 94174423, 102033781, 102033781, 76111210, 87986220, 126901543, 126901543, 126901543, 126901543, 87986220, 87986220, 87986220, 87986220, 64364526, 103358207, 100432974, 148820771, 162860960],[4425832, 4425832, 4425832, 4425832, 4425832, 3873383, 3873383, 4209790, 3873383, 3873383, 5260665, 4522211, 3074204, 3074204, 3074204, 3074204, 4522211, 4522211, 4522211, 4522211, 6256818, 3817419, 3941025, 2589537, 2355825]⟩,
⟨58946,107703226629,17054573796,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 110207858, 110207858, 101718874, 110207858, 110207858, 81013741, 93906877, 135075619, 135075619, 135075619, 135075619, 93906877, 93906877, 93906877, 93906877, 65929531, 105355710, 102373944, 149124318, 163756080],[3862064, 3862064, 3862064, 3862064, 3862064, 3575018, 3575018, 3886689, 3575018, 3575018, 4927593, 4223298, 2881303, 2881303, 2881303, 2881303, 4223298, 4223298, 4223298, 4223298, 6100610, 3743656, 3859009, 2584485, 2340925]⟩,
⟨51784,98943763669,13808954288,0,0,0,0,[82448217, 82448217, 82448217, 82448217, 82448217, 97127255, 97127256, 89645832, 97127255, 97127255, 73168443, 88097870, 121995017, 121995017, 121995017, 121995017, 88097870, 88097870, 88097870, 88097870, 63425125, 103966220, 101023780, 148638566, 163354047],[4842314, 4842314, 4842314, 4842314, 4842314, 4080708, 4080708, 4438423, 4080708, 4080708, 5480753, 4516574, 3211523, 3211523, 3211523, 3211523, 4516574, 4516574, 4516574, 4516574, 6353219, 3791948, 3916061, 2592570, 2347618]⟩,
⟨46746,99076665870,11171505399,0,0,0,0,[112282179, 112282179, 112282179, 112282179, 112282179, 103936882, 103936882, 111703805, 103936882, 103936882, 87502144, 87986220, 145893846, 145893846, 145893846, 145893846, 87986220, 87986220, 87986220, 87986220, 68000783, 103358207, 100432974, 149526056, 162860960],[3502925, 3502925, 3502925, 3502925, 3502925, 3792967, 3792967, 3523026, 3792967, 3792967, 4546651, 4522211, 2643836, 2643836, 2643836, 2643836, 4522211, 4522211, 4522211, 4522211, 5912686, 3817419, 3941025, 2577797, 2355825]⟩,
⟨49416,99062747331,13055230193,0,0,0,0,[95959160, 95959160, 95959160, 95959160, 95959160, 103223725, 103223725, 97861946, 103936882, 103936882, 78507434, 87986221, 130896810, 130896810, 130896810, 130896810, 87986221, 87986221, 87986221, 87986221, 65129458, 103358207, 100432974, 148969137, 162860960],[4130066, 4130066, 4130066, 4130066, 4130066, 3823102, 3823102, 4049664, 3792967, 3792967, 5094979, 4522211, 2973031, 2973031, 2973031, 2973031, 4522211, 4522211, 4522211, 4522211, 6178321, 3817419, 3941025, 2587068, 2355825]⟩,
⟨48940,98940526225,13622257459,0,0,0,0,[81145504, 81145504, 81145504, 81145504, 81145504, 96268953, 96268953, 88853641, 96268953, 96268953, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 103358206, 100432974, 148606693, 162860960],[4919760, 4919760, 4919760, 4919760, 4919760, 4116976, 4116976, 4478418, 4116976, 4116976, 5521714, 4522211, 3235545, 3235545, 3235545, 3235545, 4522211, 4522211, 4522211, 4522211, 6370082, 3817419, 3941025, 2593101, 2355825]⟩,
⟨54848,101487689154,15406805617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 102212692, 103936882, 103936882, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103358207, 100432974, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3792967, 3792967, 3865823, 3792967, 3792967, 4908516, 4522211, 2869559, 2869559, 2869559, 2869559, 4522211, 4522211, 4522211, 4522211, 6091316, 3817419, 3941025, 2584154, 2355825]⟩,
⟨50132,98928415685,13261498300,0,0,0,0,[81254640, 81254640, 81254640, 81254640, 81254640, 96340857, 96340858, 88920008, 96340857, 96340857, 72696788, 87986220, 121208619, 121208619, 121208619, 121208619, 87986220, 87986220, 87986220, 87986220, 63274561, 103936882, 100995272, 148609363, 163329877],[4913272, 4913272, 4913272, 4913272, 4913272, 4113938, 4113937, 4475068, 4113938, 4113938, 5518283, 4522211, 3233532, 3233532, 3233532, 3233532, 4522211, 4522211, 4522211, 4522211, 6368669, 3792967, 3917265, 2593056, 2348020]⟩,
⟨45067,99069542297,12892570579,0,0,0,0,[96335274, 96335274, 96335274, 96335274, 96335274, 103571885, 103571885, 98090664, 103936882, 103936882, 78656059, 87986220, 131144615, 131144615, 131144615, 131144615, 87986220, 87986220, 87986220, 87986220, 65176902, 103358207, 100432974, 148978339, 162860960],[4114173, 4114173, 4114173, 4114173, 4114173, 3808390, 3808390, 4039999, 3792967, 3792967, 5084702, 4522211, 2967591, 2967591, 2967591, 2967591, 4522211, 4522211, 4522211, 4522211, 6173452, 3817419, 3941025, 2586914, 2355825]⟩]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 96215922445613936 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 ![5000000000000,1490000000000,0,0] 96215922445613936 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 96215922445613936 ≤ 98562164707208878 := by decide +kernel
end p_31_31_27_0_0_v

namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145734477270,0,0,0],
![0,0,0,0],
![68563329151,21601117978,0,867005615],
![0,0,0,0],
![0,0,0,0],
![570362486472,51125442716,0,0],
![0,0,4044697975,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,417898835205,63515075588,277995998],
![3490506966797,0,0,1635628110],
![41645122547958,0,0,0],
![0,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749432617524,100161276492,17631702860,612878603]
  | some i => match i.val with
    | 1 => ![440467767737,126477461313,17637796881,406863627]
    | 3 => ![440467767737,126477461313,17637796881,406863627]
    | 4 => ![440467767737,126477461313,17637796881,406863627]
    | 5 => ![757044017984,91502171159,17607789944,607789919]
    | 7 => ![887256611838,92891692262,19550723367,527945833]
    | 9 => ![720549949944,92695743459,17632032159,634730951]
    | 10 => ![828644211838,98623087374,19065306081,560176247]
    | 12 => ![678807011838,91502171159,19116140035,668075499]
    | 13 => ![1032167127204,91502171159,17607789944,561363325]
    | 15 => ![835311898944,91502171159,17607789944,561363325]
    | 16 => ![655307293624,92470590832,17607789944,688613015]
    | 17 => ![835221519564,91502171159,17632561604,561363325]
    | 18 => ![672468611838,91502171159,19887866675,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126476681310,17636721169,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6104246, 6104246, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,126476681310,17636721169,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 65889449, 65889449, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6104246, 6104246, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,126476681310,17636721169,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 65889449, 65889449, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6104246, 6104246, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,91501391156,17072346823,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 96512506, 96512506, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 103358207, 100432974, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 4106684, 4106684, 5500241, 3796962, 3796962, 5322813, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6210644, 3817419, 3941025, 2588085, 2355825]⟩,
⟨49888,92890912259,14572821338,0,0,0,0,[109537769, 109537769, 109537769, 109537769, 109537769, 110433014, 110433014, 82699230, 117762854, 117762854, 81564847, 84875357, 159428035, 159428035, 159428035, 159428035, 84875357, 84875357, 84875357, 84875357, 66842327, 105716535, 102724558, 149301363, 163902611],[3598307, 3598307, 3598307, 3598307, 3598307, 3567193, 3567193, 4827391, 3329969, 3329969, 4894830, 4698021, 2412970, 2412970, 2412970, 2412970, 4698021, 4698021, 4698021, 4698021, 6017792, 3731115, 3844194, 2581537, 2338486]⟩,
⟨53272,92694963456,17630999457,0,0,0,0,[88956738, 88956738, 88956738, 88956738, 88956738, 92611081, 92611081, 70183738, 99940922, 99940922, 73432036, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64246140, 103358207, 100432974, 148797809, 162860960],[4473213, 4473213, 4473213, 4473213, 4473213, 4288718, 4288718, 5718249, 3961817, 3961817, 5459778, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6268967, 3817419, 3941025, 2589920, 2355825]⟩,
⟨58946,98622307371,19064259725,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104166983, 104166983, 78298896, 111496824, 111496824, 78705424, 83032320, 155966114, 155966114, 155966114, 155966114, 83032320, 83032320, 83032320, 83032320, 65929531, 105094734, 102120355, 149124318, 163756080],[3862064, 3862064, 3862064, 3862064, 3862064, 3784970, 3784970, 5109398, 3530220, 3530220, 5081289, 4807589, 2470597, 2470597, 2470597, 2470597, 4807589, 4807589, 4807589, 4807589, 6100610, 3752726, 3869725, 2584485, 2340925]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[83803278, 83803278, 83803278, 83803278, 83803278, 88148495, 88148496, 67049877, 95478336, 95478336, 71395592, 83312175, 156453586, 156453586, 156453586, 156453586, 83312175, 83312175, 83312175, 83312175, 63596058, 103949432, 102212100, 148671720, 163381487],[4761756, 4761756, 4761756, 4761756, 4761756, 4514019, 4514018, 5998961, 4150383, 4150383, 5621820, 4790952, 2462482, 2462482, 2462482, 2462482, 4790952, 4790952, 4790952, 4790952, 6335678, 3792531, 3865848, 2592018, 2347161]⟩,
⟨46746,91501391156,12804660674,0,0,0,0,[127427973, 127427973, 127427973, 127427973, 127427973, 103936882, 103936882, 93578407, 118968840, 118968840, 88634349, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69099080, 103358207, 100432974, 149739080, 162860960],[3059471, 3059471, 3059471, 3059471, 3059471, 3792967, 3792967, 4239881, 3296217, 3296217, 4489489, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5813038, 3817419, 3941025, 2574251, 2355825]⟩,
⟨49416,91501391156,14683939510,0,0,0,0,[103124881, 103124881, 103124881, 103124881, 103124881, 103936882, 103936882, 78799500, 112209679, 112209679, 79030727, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66033375, 103358207, 100432974, 149144459, 162860960],[3827278, 3827278, 3827278, 3827278, 3827278, 3792967, 3792967, 5074784, 3505445, 3505445, 5058796, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6091188, 3817419, 3941025, 2584149, 2355825]⟩,
⟨48940,92427107941,14977120219,0,0,0,0,[80902094, 80902094, 80902094, 80902094, 80902094, 85636245, 85636245, 65285644, 92966086, 92966086, 70249159, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63230089, 103358207, 100432974, 148600737, 162860960],[4934230, 4934230, 4934230, 4934230, 4934230, 4652786, 4652786, 6162293, 4270795, 4270795, 5713043, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6373233, 3817419, 3941025, 2593200, 2355825]⟩,
⟨54848,91501391156,17631535400,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 78792714, 112200015, 112200015, 79026316, 77885203, 146297880, 146297880, 146297880, 146297880, 77885202, 77885203, 77885203, 77885203, 66031967, 103358206, 100432974, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3792967, 3792967, 5075254, 3505780, 3505780, 5059101, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6091316, 3817419, 3941025, 2584154, 2355825]⟩,
⟨50132,91501391156,14881394813,0,0,0,0,[83020754, 83020754, 83020754, 83020754, 83020754, 87470877, 87470877, 66574018, 94800718, 94800718, 71086370, 86088172, 155775968, 155775968, 155775968, 155775968, 86088172, 86088172, 86088172, 86088172, 63497347, 103949432, 103122155, 148652574, 163365641],[4808277, 4808277, 4808277, 4808277, 4808277, 4548229, 4548229, 6042136, 4179016, 4179016, 5646426, 4625920, 2473762, 2473762, 2473762, 2473762, 4625920, 4625920, 4625920, 4625920, 6345807, 3792531, 3827394, 2592337, 2347425]⟩,
⟨51867,100160496489,17630649295,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 95698805, 95698805, 72352099, 103028646, 103028646, 74841080, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64695940, 103358207, 100432974, 148885052, 162860960],[4293191, 4293191, 4293191, 4293191, 4293191, 4141067, 4141067, 5545710, 3831345, 3831345, 5348488, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6222808, 3817419, 3941025, 2588467, 2355825]⟩]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 95825081856013340 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 ![5000000000000,1490000000000,0,0] 95825081856013340 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 95825081856013340 ≤ 98199925126624752 := by decide +kernel
end p_31_31_30_0_0_v

namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136637451661,0,0,0],
![0,0,0,0],
![77660354760,22920858880,0,146685459],
![0,0,0,0],
![0,0,0,0],
![570362486472,37484135099,0,720074792],
![0,13594188289,4043441536,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,418430105975,0,266411127],
![3490506966797,0,63515075588,1454258182],
![41645122547958,0,0,192954799],
![0,721987469222,61407701393,0],
![16133335159506,185892309424,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761162404384,90358433672,17609046383,611118587]
  | some i => match i.val with
    | 1 => ![440467767737,126471894021,17639053319,406863627]
    | 3 => ![440467767737,126471894021,17639053319,406863627]
    | 4 => ![440467767737,126471894021,17639053319,406863627]
    | 5 => ![757044017984,90229549585,17609046383,616725715]
    | 7 => ![932904083164,93727505782,18550008983,521848513]
    | 9 => ![729647147684,92689783491,17633288597,634730951]
    | 10 => ![828644211838,96821824019,19463941232,566002859]
    | 12 => ![687904211838,89736943548,19312706986,668075499]
    | 13 => ![1038635046424,91496531297,17609046383,561608689]
    | 15 => ![840442997884,91496531297,17609046383,561608689]
    | 16 => ![664404491364,90617429903,17609046383,688613073]
    | 17 => ![835221519564,91496531297,17633818042,561608689]
    | 18 => ![681565811838,89691713118,20038537322,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 103358207, 100432974, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 4167061, 4167061, 5500241, 3796962, 3796962, 5322813, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6210644, 3817419, 3941025, 2588085, 2355825]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 83791786, 81269961, 152655738, 152655738, 152655738, 152655738, 81269961, 81269961, 81269961, 81269961, 67553218, 104500152, 101542600, 149439246, 163906474],[3402443, 3402443, 3402443, 3402443, 3402443, 3431387, 3431387, 4623656, 3193391, 3193391, 4762439, 4912361, 2525701, 2525701, 2525701, 2525701, 4912361, 4912361, 4912361, 4912361, 5953293, 3773391, 3894138, 2579242, 2338422]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 103358207, 100432974, 148825288, 162860960],[4416512, 4416512, 4416512, 4416512, 4416512, 4288718, 4288718, 5663905, 3920723, 3920723, 5424465, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6254428, 3817419, 3941025, 2589462, 2355825]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 105576990, 102588962, 149124318, 163756080],[3862064, 3862064, 3862064, 3862064, 3862064, 3824339, 3824339, 5109398, 3530220, 3530220, 5081289, 4722610, 2425902, 2425902, 2425902, 2425902, 4722610, 4722610, 4722610, 4722610, 6100610, 3735965, 3849924, 2584485, 2340925]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 104023342, 102442419, 148699199, 163404230],[4694988, 4694988, 4694988, 4694988, 4694988, 4514019, 4514018, 5936997, 4109289, 4109289, 5586507, 4749185, 2446293, 2446293, 2446293, 2446293, 4749185, 4749185, 4749185, 4749185, 6321139, 3789962, 3856116, 2591561, 2346782]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 103358207, 100432974, 149758617, 162860960],[3037123, 3037123, 3037123, 3037123, 3037123, 3794625, 3794625, 4215366, 3295980, 3295980, 4473559, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5803899, 3817419, 3941025, 2573926, 2355825]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 103358207, 100432974, 149159958, 162860960],[3800512, 3800512, 3800512, 3800512, 3800512, 3794625, 3794625, 5048150, 3486381, 3486381, 5041489, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6083938, 3817419, 3941025, 2583891, 2355825]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 103358207, 100432974, 148628216, 162860960],[4867463, 4867463, 4867463, 4867463, 4867463, 4652786, 4652786, 6097065, 4221696, 4221696, 5677730, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6358695, 3817419, 3941025, 2592743, 2355825]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 103358207, 100432974, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3794625, 3794625, 5075254, 3505780, 3505780, 5059101, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6091316, 3817419, 3941025, 2584154, 2355825]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 103936882, 103298351, 148680053, 163388384],[4741509, 4741509, 4741509, 4741509, 4741509, 4548229, 4548229, 5980171, 4137922, 4137922, 5611112, 4593968, 2457573, 2457573, 2457573, 2457573, 4593968, 4593968, 4593968, 4593968, 6331269, 3792967, 3819948, 2591880, 2347046]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 103358206, 100432974, 148920483, 162860960],[4220081, 4220081, 4220081, 4220081, 4220081, 4129175, 4129175, 5475639, 3780951, 3780951, 5308920, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6204063, 3817419, 3941025, 2587878, 2355825]⟩]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 94588080325212604 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 ![5000000000000,1490000000000,0,0] 94588080325212604 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 94588080325212604 ≤ 96934322586807546 := by decide +kernel
end p_31_31_31_0_0_v

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136637451661,0,0,0],
![0,0,0,0],
![77660354760,22920858880,0,146685459],
![0,0,0,0],
![0,0,0,0],
![1116180037232,18239197317,5791161372,0],
![0,57413876722,0,609384763],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,260327847338,71742455848,1485604862],
![4092688924308,139697874793,0,0],
![42869872125291,0,0,169738293],
![0,699985448058,33454509760,0],
![16790647291951,201723963781,24153861863,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750447962568,91040906009,17609046357,618281639]
  | some i => match i.val with
    | 1 => ![440467756696,126471894021,17639053319,406863627]
    | 3 => ![440467756696,126471894021,17639053319,406863627]
    | 4 => ![440467756696,126471894021,17639053319,406863627]
    | 5 => ![757044002008,91040906009,17609046357,613871979]
    | 7 => ![932904067188,93727505782,18550008957,528905140]
    | 9 => ![729647131708,92689783491,17633288597,634730951]
    | 10 => ![828644200797,96821824019,19463941232,566002859]
    | 12 => ![687904200797,89736943548,19312723344,668075499]
    | 13 => ![1038635030448,91496531297,17609046357,561608935]
    | 15 => ![840442981908,91496531297,17609046357,561608935]
    | 16 => ![664404475388,91040906009,17609046357,688613073]
    | 17 => ![835221503588,91496531297,17633818042,561608935]
    | 18 => ![681565800797,89691713118,20476431200,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411047, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68872021, 115463910, 112196064, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 4147779, 4147779, 5500241, 3796962, 3796962, 3881561, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5833639, 3394310, 3505918, 2483125, 2241602]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 110419630, 87556723, 164464656, 164464656, 164464656, 164464656, 87556723, 87556723, 87556723, 87556723, 71610764, 116605856, 113305690, 155744673, 170768441],[3402443, 3402443, 3402443, 3402443, 3402443, 3431387, 3431387, 4623656, 3193391, 3193391, 3567658, 4543895, 2329130, 2329130, 2329130, 2329130, 4543895, 4543895, 4543895, 4543895, 5604699, 3362350, 3467352, 2474283, 2225625]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68445357, 115463910, 112196064, 155130715, 169722927],[4416512, 4416512, 4416512, 4416512, 4416512, 4288718, 4288718, 5663905, 3920723, 3920723, 3938037, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5872350, 3394310, 3505918, 2484503, 2241602]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 117682694, 114352051, 155429745, 170618047],[3862064, 3862064, 3862064, 3862064, 3862064, 3824339, 3824339, 5109398, 3530220, 3530220, 3744436, 4382753, 2229348, 2229348, 2229348, 2229348, 4382753, 4382753, 4382753, 4382753, 5733898, 3332213, 3430986, 2479525, 2227441]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 115508895, 114205509, 155004626, 170266197],[4694988, 4694988, 4694988, 4694988, 4694988, 4514019, 4514018, 5936997, 4109289, 4109289, 4024087, 4412737, 2243309, 2243309, 2243309, 2243309, 4412737, 4412737, 4412737, 4412737, 5931332, 3393051, 3436079, 2486601, 2232558]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 115463910, 112196064, 156064044, 169722927],[3037123, 3037123, 3037123, 3037123, 3037123, 3794625, 3794625, 4215366, 3295980, 3295980, 3391124, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5473678, 3394310, 3505918, 2468966, 2241602]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70170826, 115463910, 112196064, 155465385, 169722927],[3800512, 3800512, 3800512, 3800512, 3800512, 3794625, 3794625, 5048150, 3486381, 3486381, 3724430, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5719276, 3394310, 3505918, 2478932, 2241602]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 115463910, 112196064, 154933643, 169722927],[4867463, 4867463, 4867463, 4867463, 4867463, 4652786, 4652786, 6097065, 4221696, 4221696, 4072530, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5964536, 3394310, 3505918, 2487783, 2241602]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 115463910, 112196064, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3794625, 3794625, 5075254, 3505780, 3505780, 3733283, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5725747, 3394310, 3505918, 2479194, 2241602]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 115463910, 115577806, 154985480, 170250351],[4741509, 4741509, 4741509, 4741509, 4741509, 4548229, 4548229, 5980171, 4137922, 4137922, 4037153, 4427030, 2144558, 2144558, 2144558, 2144558, 4427030, 4427030, 4427030, 4427030, 5940288, 3394310, 3391122, 2486920, 2232822]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68769300, 115463910, 112196064, 155193546, 169722927],[4286862, 4286862, 4286862, 4286862, 4286862, 4177574, 4177574, 5539644, 3826758, 3826758, 3895158, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5842959, 3394310, 3505918, 2483457, 2241602]⟩]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 98818254270980116 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 ![5000000000000,1490000000000,0,0] 98818254270980116 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 98818254270980116 ≤ 101164496532575058 := by decide +kernel
end p_31_31_7_0_0_v

namespace p_31_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663618629091,15835228538,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1126766079790,14508526471,4437200263,0],
![0,79027752341,7598529358,545290561],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,426445983044,0,466240464],
![6100235842148,0,76038346880,1000497405],
![0,0,0,159019405],
![42432093660913,641813243824,53074464400,0],
![17337171977006,215855829701,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733769022,101858777836,17309857633,537009665]
  | some i => match i.val with
    | 1 => ![440467522995,130328854160,16768606487,407526438]
    | 3 => ![440467522995,130328854160,16768606487,407526438]
    | 4 => ![440467522995,130328854160,16768606487,407526438]
    | 5 => ![1071753231742,96514216087,16738598999,524752960]
    | 7 => ![1122748069396,97491142043,17870216609,500497932]
    | 9 => ![1015266781362,96524676977,16824843553,556195008]
    | 10 => ![1172989269396,99484474213,18874673728,477495906]
    | 12 => ![1012486208422,96514216087,19791065953,557742834]
    | 13 => ![1377888055402,96514216087,16738598999,514251469]
    | 15 => ![1108680326262,96514216087,16738598999,514251469]
    | 16 => ![1134474204042,96940940998,17233032899,500413805]
    | 17 => ![1197915231842,96514216087,16738598999,514251469]
    | 18 => ![1177697066582,97732250002,18938533393,475341291]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 146945236, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2620757, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095932, 122176627, 113095932, 113095932, 139630090, 103503337, 193518430, 193518430, 170456466, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 127199363, 123599381, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3474643, 3474643, 3206441, 3474643, 3474643, 2781330, 3811287, 1950967, 1950967, 2229391, 1950967, 3811287, 3811287, 3811287, 3811287, 5478908, 3065869, 3166622, 2390250, 2169350]⟩,
⟨49888,97490362040,13576359108,0,0,0,0,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 128573071, 124934210, 160946973, 176550692],[3653265, 3653265, 3653265, 3653265, 3653265, 3246532, 3246532, 2983082, 3246532, 3246532, 2726721, 3666522, 1909341, 1909341, 1909341, 1909341, 3666522, 3666522, 3666522, 3666522, 5415716, 3027423, 3129264, 2387686, 2155817]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 127214072, 123672496, 160622315, 175498601],[4059813, 4059813, 4059813, 4059813, 4059813, 3460083, 3460083, 3193775, 3460083, 3460083, 2841819, 3806948, 1997077, 1997077, 1997077, 1997077, 3806948, 3806948, 3806948, 3806948, 5548906, 3065457, 3164576, 2393090, 2168518]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 129759383, 126086947, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 3150400, 3150400, 2826459, 3150400, 3150400, 2672919, 3602041, 1868330, 1868330, 1868330, 1868330, 3602041, 3602041, 3602041, 3602041, 5353526, 2997998, 3097002, 2385159, 2154300]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388, 97354388, 97354388, 97354388, 97354388, 113095932, 113095932, 125833654, 113095932, 113095932, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 127199363, 127199363, 160613916, 176275037],[4071111, 4071111, 4071111, 4071111, 4071111, 3474643, 3474643, 3104091, 3474643, 3474643, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5552352, 3065869, 3065869, 2393230, 2159144]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 127199363, 123599381, 161717649, 175429710],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 2493920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5132887, 3065869, 3166622, 2374857, 2169350]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095932, 122176627, 113095932, 113095932, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 127199363, 123599381, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3474643, 3474643, 3206441, 3474643, 3474643, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3065869, 3166622, 2388393, 2169350]⟩,
⟨48940,96940160995,14038355464,0,0,0,0,[109084021, 109084021, 109084021, 109084021, 109084021, 116436700, 116436700, 125785632, 116436700, 116436700, 142689947, 105281875, 197759197, 197759197, 197759197, 197759197, 105281875, 105281875, 105281875, 105281875, 74168403, 127799403, 124182439, 160982393, 175979081],[3614077, 3614077, 3614077, 3614077, 3614077, 3367084, 3367084, 3105435, 3367084, 3367084, 2714164, 3746222, 1899769, 1899769, 1899769, 1899769, 3746222, 3746222, 3746222, 3746222, 5401185, 3049075, 3150304, 2387096, 2162717]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75156396, 127199362, 123599381, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3065869, 3166622, 2383906, 2169350]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 128912106, 126194018, 161112952, 176688064],[3469634, 3469634, 3469634, 3469634, 3469634, 3141492, 3141492, 2811912, 3141492, 3141492, 2667878, 3595999, 1864487, 1864487, 1864487, 1864487, 3595999, 3595999, 3595999, 3595999, 5348457, 3017934, 3094005, 2384923, 2154158]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 127863616, 124244835, 160726426, 176037871],[3919774, 3919774, 3919774, 3919774, 3919774, 3383636, 3383636, 3094626, 3383636, 3383636, 2804910, 3760231, 1968942, 1968942, 1968942, 1968942, 3760231, 3760231, 3760231, 3760231, 5506195, 3047278, 3148557, 2391357, 2162008]⟩]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 109046987993775623 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 ![5000000000000,1490000000000,0,0] 109046987993775623 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 109046987993775623 ≤ 111421831264387035 := by decide +kernel
end p_31_3_0_0_0_v

namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,16945678605,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246573359151,14508526471,4437200263,0],
![0,79027752341,7598529358,545290561],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,426445983044,0,443885658],
![6100235842148,0,76038346880,1032131174],
![0,0,0,149740442],
![42432093660913,641654121761,53074464400,0],
![17337171977006,216014951764,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033467135920,95403766021,16738598999,547430487]
  | some i => match i.val with
    | 1 => ![440467522993,130328854160,16768606487,407526438]
    | 3 => ![440467522993,130328854160,16768606487,407526438]
    | 4 => ![440467522993,130328854160,16768606487,407526438]
    | 5 => ![1118581337680,95403766021,16738598999,517829413]
    | 7 => ![1207202469394,96501122105,18009755457,490231299]
    | 9 => ![1135074084760,96524676977,16824843553,512516461]
    | 10 => ![1172989269394,99809917560,18802650302,499813115]
    | 12 => ![1045070126800,95403766021,19755268481,543395119]
    | 13 => ![1377888055400,95403766021,16738598999,514251469]
    | 15 => ![1108680326260,95403766021,16738598999,521272227]
    | 16 => ![1156495984180,95642285450,17014964699,506516861]
    | 17 => ![1197915231840,95403766021,16763371210,514251469]
    | 18 => ![1206824869394,95854973845,18733337745,490340719]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841801, 64841801, 64841801, 64841801, 64841801, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 146945236, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2620757, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 170456466, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 127199362, 123599381, 160934387, 175429710],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 2731183, 3811287, 1940102, 1940102, 2229391, 1940102, 3811287, 3811287, 3811287, 3811287, 5420879, 3065869, 3166622, 2387895, 2169350]⟩,
⟨49888,96500342102,13790845084,0,0,0,0,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 146238012, 108076986, 202676590, 202676590, 202676590, 202676590, 108076986, 108076986, 108076986, 108076986, 75301030, 128742414, 125098761, 161202076, 176761828],[3377148, 3377148, 3377148, 3377148, 3377148, 3312369, 3312369, 2960724, 3312369, 3312369, 2636281, 3649077, 1840402, 1840402, 1840402, 1840402, 3649077, 3649077, 3649077, 3649077, 5316685, 3022683, 3124659, 2383439, 2153267]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 127274607, 123672496, 160984205, 175498601],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 2713522, 3801863, 1935044, 1935044, 1935044, 1935044, 3801863, 3801863, 3801863, 3801863, 5400442, 3063763, 3164576, 2387066, 2168518]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 129671976, 126002014, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 2672919, 3602041, 1868330, 1868330, 1868330, 1868330, 3602041, 3602041, 3602041, 3602041, 5353526, 2999917, 3099379, 2385159, 2154300]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 127199362, 127157149, 160712339, 176356497],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 2809904, 3766216, 1972748, 1972748, 1972748, 1972748, 3766216, 3766216, 3766216, 3766216, 5511974, 3065869, 3067050, 2391591, 2158161]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77959187, 127199362, 123599381, 161717649, 175429710],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 2493920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5132887, 3065869, 3166622, 2374857, 2169350]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 127199362, 123599381, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3065869, 3166622, 2388393, 2169350]⟩,
⟨48940,95641505447,14308490125,0,0,0,0,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 127534758, 123925283, 161048912, 175736783],[3540485, 3540485, 3540485, 3540485, 3540485, 3409743, 3409743, 3149983, 3409743, 3409743, 2690582, 3773484, 1917558, 1917558, 1917558, 1917558, 3773484, 3773484, 3773484, 3773484, 5373896, 3056482, 3157501, 2385989, 2165643]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 127199362, 123599381, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3065869, 3166622, 2383906, 2169350]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 127833830, 125952042, 161200935, 176760884],[3378165, 3378165, 3378165, 3378165, 3378165, 3313084, 3313084, 2961347, 3313084, 3313084, 2636686, 3558616, 1840710, 1840710, 1840710, 1840710, 3558616, 3558616, 3558616, 3558616, 5317091, 3048112, 3100778, 2383458, 2153279]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503336, 190929770, 190929770, 190929770, 190929770, 103503336, 103503336, 103503336, 103503336, 72595376, 127199362, 123599381, 160677291, 175429710],[3985865, 3985865, 3985865, 3985865, 3985865, 3698850, 3698850, 3311738, 3698850, 3698850, 2822329, 3811287, 1982220, 1982220, 1982220, 1982220, 3811287, 3811287, 3811287, 3811287, 5526352, 3065869, 3166622, 2392175, 2169350]⟩]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 108256095744416352 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 ![5000000000000,1490000000000,0,0] 108256095744416352 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 108256095744416352 ≤ 110602338006011294 := by decide +kernel
end p_31_3_1_0_0_v

namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![848948132430,20197791727,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1266613974570,93759346532,3201984801,535135912],
![0,0,8642430208,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1716224845837,230118728335,76038346880,1466737868],
![6100235842148,196327254709,0,0],
![0,0,0,159019405],
![42432093660913,857669073525,28091462654,0],
![17337171977006,0,24983001746,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![781655136742,91990567616,16929913611,562685383]
  | some i => match i.val with
    | 1 => ![440467522995,129481136869,16959921098,406863627]
    | 3 => ![440467522995,129481136869,16959921098,406863627]
    | 4 => ![440467522995,129481136869,16959921098,406863627]
    | 5 => ![757044136342,92039045870,16954272495,581668377]
    | 7 => ![934804367096,93151438012,18346479485,484751100]
    | 9 => ![778447165342,95911276094,16954156376,564978078]
    | 10 => ![828644137842,100363959084,18680036123,529103395]
    | 12 => ![700305567096,91943252335,18559868197,630744380]
    | 13 => ![1032863464742,92102357156,16929913611,524406119]
    | 15 => ![835221637922,92102357156,16929913611,524406119]
    | 16 => ![687308664762,91928585178,16929913611,643812673]
    | 17 => ![835221637922,94544998931,16954685821,524406119]
    | 18 => ![687308767096,91928585178,17417517411,643812673]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199362, 123599381, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 3094780, 4149441, 2176246, 2176246, 2176246, 2176246, 4149441, 4149441, 4149441, 4149441, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199362, 123599381, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 3094780, 4149441, 2176246, 2176246, 2176246, 2176246, 4149441, 4149441, 4149441, 4149441, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199363, 123599381, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 3094780, 4149441, 2176246, 2176246, 2176246, 2176246, 4149441, 4149441, 4149441, 4149441, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586317, 120569943, 108586317, 108586317, 140140775, 103503337, 194226208, 194226208, 194226208, 194226208, 103503337, 103503337, 103503337, 103503337, 71463753, 127199363, 123599381, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3251407, 3631375, 3631375, 2770120, 3811287, 1942422, 1942422, 1942422, 1942422, 3811287, 3811287, 3811287, 3811287, 5616397, 3065869, 3166622, 2395828, 2169350]⟩,
⟨49888,93150658009,14516547905,0,0,0,0,[115407864, 115407864, 115407864, 115407864, 115407864, 120605262, 120605262, 133915303, 120605262, 120605262, 148812851, 108600042, 203991969, 203991969, 202924354, 203991969, 108600042, 108600042, 108600042, 108600042, 74232086, 128918882, 125270234, 160994745, 176590231],[3395879, 3395879, 3395879, 3395879, 3395879, 3250418, 3250418, 2906773, 3250418, 3250418, 2589669, 3630898, 1828623, 1828623, 1837411, 1828623, 3630898, 3630898, 3630898, 3630898, 5396117, 3017744, 3119859, 2386890, 2155339]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 141184939, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 71797074, 127199363, 123599381, 160522453, 175429710],[4123923, 4123923, 4123923, 4123923, 4123923, 3581079, 3581079, 3206436, 3581079, 3581079, 2747200, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5589874, 3065869, 3166622, 2394752, 2169350]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 143633798, 108722511, 199067315, 199067315, 199067315, 199067315, 108722511, 108722511, 108722511, 108722511, 72578809, 129290994, 125631815, 160674078, 176324830],[3862064, 3862064, 3862064, 3862064, 3862064, 3463122, 3463122, 3100966, 3463122, 3463122, 2693446, 3626642, 1883976, 1883976, 1883976, 1883976, 3626642, 3626642, 3626642, 3626642, 5527671, 3008280, 3109740, 2392228, 2158543]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 137372771, 103983274, 190389930, 190389930, 190389930, 190389930, 103983274, 103983274, 103983274, 103983274, 70580140, 127219987, 125521872, 160286418, 176003984],[4603969, 4603969, 4603969, 4603969, 4603969, 3764706, 3764706, 3370622, 3764706, 3764706, 2830879, 3791355, 1988737, 1988737, 1988737, 1988737, 3791355, 3791355, 3791355, 3791355, 5686707, 3065292, 3112817, 2398681, 2162417]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 146945236, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75759205, 127199363, 123599381, 161290943, 175429710],[3167358, 3167358, 3167358, 3167358, 3167358, 3543255, 3543255, 3167358, 3543255, 3543255, 2620757, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5285004, 3065869, 3166622, 2381960, 2169350]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 111121767, 111121767, 123573084, 111121767, 111121767, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 127199362, 123599381, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3543255, 3543255, 3167358, 3543255, 3543255, 2686402, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5519520, 3065869, 3166622, 2391897, 2169350]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 127199362, 123599381, 160247160, 175429710],[4699358, 4699358, 4699358, 4699358, 4699358, 3795739, 3795739, 3397930, 3795739, 3795739, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5702812, 3065869, 3166622, 2399335, 2169350]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 72681245, 127199362, 123599381, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3447665, 3447665, 3167358, 3447665, 3447665, 2686402, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5519520, 3065869, 3166622, 2391897, 2169350]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 127199362, 124174385, 160247160, 175971492],[4699358, 4699358, 4699358, 4699358, 4699358, 3795739, 3795739, 3397930, 3795739, 3795739, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5702812, 3065869, 3150529, 2399335, 2162809]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 141341439, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71847033, 127199362, 123599381, 160532143, 175429710],[4107188, 4107188, 4107188, 4107188, 4107188, 3698850, 3698850, 3199696, 3698850, 3698850, 2743764, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5585899, 3065869, 3166622, 2394591, 2169350]⟩]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 105854087211711361 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 ![5000000000000,1490000000000,0,0] 105854087211711361 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 105854087211711361 ≤ 108200329473306303 := by decide +kernel
end p_31_3_3_0_0_v

namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383005277751,7663748577,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![646288829662,14164455407,1764606396,0],
![0,61189001296,8217910197,619415076],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,253574719994,0,438482193],
![5632854796916,185490804705,71153775944,1143539649],
![0,0,0,159019405],
![43065895001329,646791782886,35403070730,0],
![17337171977006,216388698322,24057301382,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973783401,119573284664,18399307206,473280293]
  | some i => match i.val with
    | 1 => ![440467563418,127883484004,17320482739,406356235]
    | 3 => ![415724972652,128760082678,17320482739,430885918]
    | 4 => ![415724972652,128760082678,17320482739,430885918]
    | 5 => ![1397627503661,104737568821,17290475251,503566090]
    | 7 => ![1405530236921,104737568821,17290475251,503566090]
    | 9 => ![1295880185381,104737568821,17596282651,521180000]
    | 10 => ![1529516179641,105165391575,17617437609,495160389]
    | 12 => ![1354160451495,105545862240,19613788173,498706899]
    | 13 => ![1821675967521,104737568821,17290475251,503566090]
    | 15 => ![1461173477481,104737568821,17290475251,503566090]
    | 16 => ![1603319716501,106483608376,19111869853,452581461]
    | 17 => ![1577561924261,104737568821,17290475251,503566090]
    | 18 => ![1681619651495,108726191885,23720268029,411748379]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 119449474, 116068829, 159667295, 175429710],[5495874, 5495874, 5495874, 5495874, 5495874, 4542969, 4542969, 4075949, 4542969, 4542969, 4182522, 4588260, 2964778, 2964778, 2964778, 2964778, 4588260, 4588260, 4588260, 4588260, 6212502, 3282766, 3377380, 2408987, 2169350]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449475, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 118397947, 98102845, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 119449474, 116068829, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 3312195, 4039485, 2335333, 2335333, 2335333, 2335333, 4039485, 4039485, 4039485, 4039485, 5545427, 3282766, 3377380, 2384581, 2169350]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 118783487, 98102844, 164626363, 164626363, 164626363, 164626363, 98102844, 98102844, 98102844, 98102844, 72478733, 119449474, 116068829, 161157356, 175429710],[3497357, 3497357, 3497357, 3497357, 3497357, 3402443, 3402443, 3093700, 3402443, 3402443, 3301405, 4039485, 2326439, 2326439, 2326439, 2326439, 4039485, 4039485, 4039485, 4039485, 5535634, 3282766, 3377380, 2384184, 2169350]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 113434172, 98102844, 157212552, 157212552, 157212552, 157212552, 98102845, 98102845, 98102845, 98102845, 70771104, 119449474, 116429451, 160826147, 175769496],[3804229, 3804229, 3804229, 3804229, 3804229, 3460083, 3460083, 3098249, 3460083, 3460083, 3462887, 4039485, 2449848, 2449848, 2449848, 2449848, 4039485, 4039485, 4039485, 4039485, 5671512, 3282766, 3367287, 2389697, 2165248]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 124832175, 99183220, 173009460, 173009460, 173009460, 173009460, 99183220, 99183220, 99183220, 99183220, 74409618, 119813970, 116423009, 161531868, 175763426],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 3032344, 3306709, 3306709, 3132119, 3993833, 2198569, 2198569, 2198569, 2198569, 3993833, 3993833, 3993833, 3993833, 5381991, 3272564, 3367468, 2377949, 2165321]⟩,
⟨51784,105545082237,12336059490,0,0,0,0,[108332791, 108332791, 108332791, 108332791, 108332791, 117455386, 117455386, 130417805, 117455386, 117455386, 116277393, 106461229, 161153076, 161153076, 161153076, 161153076, 106461229, 106461229, 106461229, 106461229, 71678728, 120586060, 118808960, 161002188, 176596391],[3640187, 3640187, 3640187, 3640187, 3640187, 3338574, 3338574, 2983545, 3338574, 3338574, 3371543, 3705233, 2384255, 2384255, 2384255, 2384255, 3705233, 3705233, 3705233, 3705233, 5599291, 3250956, 3300692, 2386766, 2155265]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 139085259, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102845, 98102845, 78959542, 119449474, 116068829, 162414366, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2793289, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 5063718, 3282766, 3377380, 2363259, 2169350]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 119449474, 116068829, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 3225432, 4039485, 2263813, 2263813, 2263813, 2263813, 4039485, 4039485, 4039485, 4039485, 5466681, 3282766, 3377380, 2381386, 2169350]⟩,
⟨48940,106482828373,12053375520,0,0,0,0,[128265533, 128265533, 128265533, 128265533, 128265533, 129133696, 129133696, 139502095, 129133696, 129133696, 128432689, 104655768, 177999545, 177999545, 177999545, 177999545, 104655768, 104655768, 104655768, 104655768, 75558988, 121660291, 118217075, 161754799, 177219289],[3036030, 3036030, 3036030, 3036030, 3036030, 3011732, 3011732, 2784139, 3011732, 3011732, 3031352, 3767982, 2138325, 2138325, 2138325, 2138325, 3767982, 3767982, 3767982, 3767982, 5298848, 3220891, 3317257, 2374239, 2147745]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 119449474, 116068829, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3066520, 4039485, 2159350, 2159350, 2159350, 2159350, 4039485, 4039485, 4039485, 4039485, 5326584, 3282766, 3377380, 2375534, 2169350]⟩,
⟨50132,108725411882,11124691033,0,0,0,0,[134529518, 134529518, 134529518, 134529518, 134529518, 139595961, 139595961, 155001821, 139595961, 139595961, 132252566, 118776815, 183293650, 183293650, 183293650, 183293650, 118776815, 118776815, 118776815, 118776815, 76778384, 125058093, 123651507, 161991311, 177415039],[2893291, 2893291, 2893291, 2893291, 2893291, 2782079, 2782079, 2486648, 2782079, 2782079, 2943271, 3301591, 2074410, 2074410, 2074410, 2074410, 3301591, 3301591, 3301591, 3301591, 5214534, 3125797, 3165163, 2370302, 2145381]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 121098024, 101995378, 167834165, 167834165, 167834165, 167834165, 101995378, 101995378, 101995378, 101995378, 73217589, 120762732, 117344919, 161300664, 176632070],[3372649, 3372649, 3372649, 3372649, 3372649, 3151590, 3151590, 2902639, 3151590, 3151590, 3236627, 3875006, 2273042, 2273042, 2273042, 2273042, 3875006, 3875006, 3875006, 3875006, 5476842, 3246011, 3341666, 2381798, 2154834]⟩]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 111736388007440107 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 ![5000000000000,1490000000000,0,0] 111736388007440107 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 111736388007440107 ≤ 114183062008892883 := by decide +kernel
end p_31_8_0_0_0_v

namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383005277751,7663748577,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72241915062,51951204854,0,110944999],
![0,0,8234796757,588914974],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,460180941000,73041417919,448047178],
![4903369256141,0,0,1208633157],
![44055923685857,0,0,0],
![0,865467316754,35263148591,0],
![17337171977006,0,24057301382,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973783401,119573284664,18399307206,473280572]
  | some i => match i.val with
    | 1 => ![440467563418,127883484004,17320482739,406356235]
    | 3 => ![415724972652,127883484004,17320482739,430885918]
    | 4 => ![415724972652,127883484004,17320482739,430885918]
    | 5 => ![1397627503661,104737568821,17290475251,503565716]
    | 7 => ![1405530236921,104737568821,17290475251,503565716]
    | 9 => ![1295880185381,104737568821,17596282651,528290812]
    | 10 => ![1529516179641,105165391575,17617437609,495160340]
    | 12 => ![1364029251495,105133739176,18362692951,504426948]
    | 13 => ![1821675967521,104737568821,17290475251,503565716]
    | 15 => ![1461173477481,104737568821,17290475251,503565716]
    | 16 => ![1677108024601,105866122416,18381499351,473030932]
    | 17 => ![1577561924261,104737568821,17290475251,503565716]
    | 18 => ![1681619651495,108726191885,21372565170,411748379]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 116233832, 159667295, 175429710],[5495874, 5495874, 5495874, 5495874, 5495874, 4542969, 4542969, 4075949, 4542969, 4542969, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3664045, 3372762, 2408987, 2169350]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116233832, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3372762, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116233832, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3372762, 2410231, 2169350]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 113581567, 116233832, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3457764, 3372762, 2384581, 2169350]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 113678200, 116233832, 161157356, 175429710],[3497357, 3497357, 3497357, 3497357, 3497357, 3402443, 3402443, 3093700, 3402443, 3402443, 4381240, 4328855, 3104664, 3104664, 3104664, 3104664, 4328855, 4328855, 4328855, 4328855, 5874543, 3454406, 3372762, 2384184, 2169350]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816083, 91816083, 91816083, 91816083, 66713558, 112337437, 116233832, 160826147, 175769496],[3804229, 3804229, 3804229, 3804229, 3804229, 3460083, 3460083, 3098249, 3460083, 3460083, 4665098, 4328855, 3312155, 3312155, 3312155, 3312155, 4328855, 4328855, 4328855, 4328855, 6029475, 3501004, 3372762, 2389697, 2165248]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 96827154, 92896458, 134196281, 134196281, 134196281, 134196281, 92896458, 92896458, 92896458, 92896458, 70352072, 115194255, 116588011, 161531868, 175763426],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 3032344, 3306709, 3306709, 4093389, 4274310, 2900605, 2900605, 2900605, 2900605, 4274310, 4274310, 4274310, 4274310, 5704855, 3401857, 3362850, 2377949, 2165321]⟩,
⟨51784,105132959173,12428012925,0,0,0,0,[109122277, 109122277, 109122277, 109122277, 109122277, 118122633, 118122633, 131158689, 118122633, 118122633, 88753813, 94698049, 123007144, 123007144, 123007144, 123007144, 94698049, 94698049, 94698049, 94698049, 67774869, 113170737, 116790908, 161031997, 176621063],[3612748, 3612748, 3612748, 3612748, 3612748, 3319900, 3319900, 2967282, 3319900, 3319900, 4483458, 4183354, 3183197, 3183197, 3183197, 3183197, 4183354, 4183354, 4183354, 4183354, 5933183, 3472043, 3357171, 2386270, 2154967]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 116233832, 116233832, 162414366, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3544699, 4328855, 2504154, 2504154, 2504154, 2504154, 4328855, 4328855, 4328855, 4328855, 5344276, 3372762, 3372762, 2363259, 2169350]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 114358583, 116233832, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3430759, 3372762, 2381386, 2169350]⟩,
⟨48940,105865342413,12181819402,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 116998951, 117520416, 161977684, 176641959],[2901213, 2901213, 2901213, 2901213, 2901213, 3149907, 3149907, 2901213, 3149907, 3149907, 3789820, 4139300, 2681556, 2681556, 2681556, 2681556, 4139300, 4139300, 4139300, 4139300, 5521960, 3351349, 3336754, 2370528, 2154715]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 115781740, 116233832, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3385415, 3372762, 2375534, 2169350]⟩,
⟨50132,108725411882,11124691033,0,0,0,0,[134529518, 134529518, 134529518, 134529518, 134529518, 139595961, 139595961, 155001821, 139595961, 139595961, 104247545, 106501004, 144480471, 144480471, 144480471, 144480471, 106501004, 106501004, 106501004, 106501004, 72720838, 117054116, 121047992, 161991311, 177415039],[2893291, 2893291, 2893291, 2893291, 2893291, 2782079, 2782079, 2486648, 2782079, 2782079, 3782170, 3703851, 2674861, 2674861, 2674861, 2674861, 3703851, 3703851, 3703851, 3703851, 5516369, 3349805, 3238028, 2370302, 2145381]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 114258320, 117509921, 161300664, 176632070],[3372649, 3372649, 3372649, 3372649, 3372649, 3151590, 3151590, 2902639, 3151590, 3151590, 4264388, 4140653, 3014887, 3014887, 3014887, 3014887, 4140653, 4140653, 4140653, 4140653, 5807507, 3434244, 3337048, 2381798, 2154834]⟩]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 109309494824620747 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 ![5000000000000,1490000000000,0,0] 109309494824620747 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 109309494824620747 ≤ 111756168826073523 := by decide +kernel
end p_31_8_8_0_0_v

namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489388640240,0,0,331207885],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264765184181,11855807849,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722160811492,14476761140,9982516593,0],
![0,60909766441,0,612602659],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,439065524698,71153775944,425847707],
![5632854796916,0,0,1162444423],
![0,0,0,152749118],
![43065895001329,863180481207,35297617567,0],
![17337171977006,0,24162754545,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312513348021,100512438671,17290475251,547430487]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406356217]
    | 3 => ![440467522995,127883484004,17320482739,406356217]
    | 4 => ![440467522995,127883484004,17320482739,406356217]
    | 5 => ![1397627549781,100512438671,17290475251,517828859]
    | 7 => ![1458091355001,100890435079,17728448551,498120341]
    | 9 => ![1414119965801,100512438671,17290475251,512093680]
    | 10 => ![1529516225761,101313929499,18469799459,478117717]
    | 12 => ![1386661849401,101226463147,19491269133,521642523]
    | 13 => ![1821676013641,100512438671,17290475251,510378181]
    | 15 => ![1461173523601,100512438671,17290475251,510378181]
    | 16 => ![1624330563235,102115722155,18903809029,465217093]
    | 17 => ![1577561970381,100512438671,17290475251,510378181]
    | 18 => ![1739395363235,103657829946,23084614861,425029603]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 116331008, 98102845, 161227384, 161227384, 161227384, 161227384, 98102845, 98102845, 98102845, 98102845, 71695843, 119449474, 116068829, 161005508, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3498839, 3498839, 3132902, 3498839, 3498839, 3370042, 4039485, 2383018, 2383018, 2383018, 2383018, 4039485, 4039485, 4039485, 4039485, 5597929, 3282766, 3377380, 2386711, 2169350]⟩,
⟨49888,100889655076,12839908602,0,0,0,0,[116647266, 116647266, 116647266, 116647266, 116647266, 116487898, 116487898, 129343544, 116487898, 116487898, 119280750, 99678289, 165315539, 165315539, 165315539, 165315539, 99678289, 99678289, 99678289, 99678289, 72637471, 119980996, 116585307, 161188145, 175916347],[3361191, 3361191, 3361191, 3361191, 3361191, 3365652, 3365652, 3007126, 3365652, 3365652, 3287488, 3972914, 2314967, 2314967, 2314967, 2314967, 3972914, 3972914, 3972914, 3972914, 5523003, 3267890, 3362925, 2383671, 2163475]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102845, 98102845, 98102845, 98102845, 71952690, 119449474, 116068829, 161055325, 175429710],[3473474, 3473474, 3473474, 3473474, 3473474, 3460083, 3460083, 3098249, 3460083, 3460083, 3347524, 4039485, 2364456, 2364456, 2364456, 2364456, 4039485, 4039485, 4039485, 4039485, 5577492, 3282766, 3377380, 2385882, 2169350]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 122765236, 102249270, 170144814, 170144814, 170144814, 170144814, 102249270, 102249270, 102249270, 102249270, 73749802, 120576494, 117428152, 161403891, 176710495],[3201273, 3201273, 3201273, 3201273, 3201273, 3230494, 3230494, 2891330, 3230494, 3230494, 3189967, 3864277, 2234579, 2234579, 2234579, 2234579, 3864277, 3864277, 3864277, 3864277, 5434493, 3251224, 3339337, 2380080, 2153887]⟩,
⟨51784,101225683144,13299809442,0,0,0,0,[110932903, 110932903, 110932903, 110932903, 110932903, 111658315, 111658315, 123980966, 111658315, 111658315, 115796043, 106020515, 160485956, 160485956, 160485956, 160485956, 106020515, 106020515, 106020515, 106020515, 71525070, 120453503, 118664480, 160972385, 176571724],[3549819, 3549819, 3549819, 3549819, 3549819, 3524607, 3524607, 3155942, 3524607, 3524607, 3385015, 3720550, 2395360, 2395360, 2395360, 2395360, 3720550, 3720550, 3720550, 3720550, 5611518, 3254666, 3304735, 2387263, 2155563]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 137018320, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 78299726, 119449474, 116068829, 162286389, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3448473, 3448473, 3093700, 3448473, 3448473, 2838660, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 5109341, 3282766, 3377380, 2365390, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 119431111, 98102844, 165523929, 165523929, 165523929, 165523929, 98102844, 98102844, 98102844, 98102844, 72685470, 119449474, 116068829, 161197455, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3448473, 3448473, 3093700, 3448473, 3448473, 3283280, 4039485, 2311498, 2311498, 2311498, 2311498, 4039485, 4039485, 4039485, 4039485, 5519183, 3282766, 3377380, 2383516, 2169350]⟩,
⟨48940,102114942152,12961943974,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 127390776, 103907347, 176555519, 176555519, 176555519, 176555519, 103907347, 103907347, 103907347, 103907347, 75226385, 121407790, 117971720, 161690287, 177165896],[2993893, 2993893, 2993893, 2993893, 2993893, 3051077, 3051077, 2817476, 3051077, 3051077, 3060512, 3794215, 2155758, 2155758, 2155758, 2155758, 3794215, 3794215, 3794215, 3794215, 5321846, 3227958, 3324124, 2375312, 2148389]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 125109157, 98102844, 173393340, 173393340, 173393340, 173393340, 98102844, 98102844, 98102844, 98102844, 74498038, 119449474, 116068829, 161549018, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3448473, 3448473, 3093700, 3448473, 3448473, 3124368, 4039485, 2193935, 2193935, 2193935, 2193935, 4039485, 4039485, 4039485, 4039485, 5374955, 3282766, 3377380, 2377664, 2169350]⟩,
⟨50132,103657049943,12230143399,0,0,0,0,[139151578, 139151578, 139151578, 139151578, 139151578, 135507769, 135507769, 150462455, 135507769, 135507769, 133004231, 116469278, 184335410, 184335410, 184335410, 184335410, 116469278, 116469278, 116469278, 116469278, 77018333, 123872379, 122901916, 162037852, 177453558],[2791833, 2791833, 2791833, 2791833, 2791833, 2871817, 2871817, 2562210, 2871817, 2871817, 2926772, 3366173, 2061833, 2061833, 2061833, 2061833, 3366173, 3366173, 3366173, 3366173, 5197942, 3158981, 3186142, 2369527, 2144916]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 112178689, 98102844, 155472533, 155472533, 155472533, 155472533, 98102844, 98102844, 98102844, 98102844, 70370324, 119449474, 116068829, 160748412, 175429710],[3755983, 3755983, 3755983, 3755983, 3755983, 3698850, 3698850, 3311738, 3698850, 3698850, 3506522, 4039485, 2478813, 2478813, 2478813, 2478813, 4039485, 4039485, 4039485, 4039485, 5703402, 3282766, 3377380, 2390991, 2169350]⟩]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 109291886704007295 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 ![5000000000000,1490000000000,0,0] 109291886704007295 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 109291886704007295 ≤ 111638128965602237 := by decide +kernel
end p_31_9_1_0_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace p_31_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307133295920,11972925445,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148113896892,51867158136,0,99219384],
![0,0,8234796757,603424043],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,460597844708,73538541654,430900002],
![4903369256141,0,0,1211867286],
![44055923685857,0,0,0],
![0,865050413046,34766024856,0],
![17337171977006,0,24057301382,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406219172782,100512438671,17565122724,500782221]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406356315]
    | 3 => ![440467522995,127883484004,17320482739,406356315]
    | 4 => ![440467522995,127883484004,17320482739,406356315]
    | 5 => ![1397627503662,100512438671,17290475251,503790645]
    | 7 => ![1436968687702,100772471161,17453208751,496227565]
    | 9 => ![1371751854062,100512438671,17290475251,512852173]
    | 10 => ![1529516179642,101459361421,18437614117,469422285]
    | 12 => ![1396951479142,100908609026,18436767451,504027957]
    | 13 => ![1821675967522,100512438671,17290475251,500782173]
    | 15 => ![1461173477482,100512438671,17290475251,500782173]
    | 16 => ![1677108024602,102008549218,18381499351,470247389]
    | 17 => ![1577561924262,100512438671,17290475251,500782173]
    | 18 => ![1730123651496,104020373955,21041576507,417759843]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343771, 116820062, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4941952, 4941952, 4436383, 4941952, 4941952, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3356355, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116820062, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3356355, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116820062, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3356355, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204921, 115264388, 115264388, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 113581567, 116820062, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3399894, 3399894, 3093700, 3399894, 3399894, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3457764, 3356355, 2384581, 2169350]⟩,
⟨49888,100771691158,12865465265,0,0,0,0,[114957453, 114957453, 114957453, 114957453, 114957453, 117924372, 117924372, 127392752, 117924372, 117924372, 92312194, 92401453, 127938834, 127938834, 127938834, 127938834, 92401453, 92401453, 92401453, 92401453, 68910790, 114062616, 117011964, 161252319, 175610525],[3409945, 3409945, 3409945, 3409945, 3409945, 3325449, 3325449, 3060456, 3325449, 3325449, 4303808, 4299302, 3045173, 3045173, 3045173, 3045173, 4299302, 4299302, 4299302, 4299302, 5830122, 3441045, 3350984, 2382603, 2167167]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 113265171, 116820062, 161055325, 175429710],[3591275, 3591275, 3591275, 3591275, 3591275, 3460083, 3460083, 3098249, 3460083, 3460083, 4464436, 4328855, 3168582, 3168582, 3168582, 3168582, 4328855, 4328855, 4328855, 4328855, 5922271, 3468761, 3356355, 2385882, 2169350]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 96827154, 95846733, 134196281, 134196281, 134196281, 134196281, 95846733, 95846733, 95846733, 95846733, 70352072, 115194255, 118141431, 161531868, 176674733],[3201273, 3201273, 3201273, 3201273, 3201273, 3171744, 3171744, 2896487, 3171744, 3171744, 4093389, 4134817, 2900605, 2900605, 2900605, 2900605, 4134817, 4134817, 4134817, 4134817, 5704855, 3401857, 3319374, 2377949, 2154319]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111756067, 111756067, 111756067, 111756067, 111756067, 115218671, 115218671, 127934245, 115218671, 115218671, 90359940, 94698049, 125233133, 125233133, 125233133, 125233133, 94698049, 94698049, 94698049, 94698049, 68287583, 113573299, 117377139, 161131443, 176703368],[3521210, 3521210, 3521210, 3521210, 3521210, 3401173, 3401173, 3045302, 3401173, 3401173, 4402370, 4183354, 3120898, 3120898, 3120898, 3120898, 4183354, 4183354, 4183354, 4183354, 5886665, 3458052, 3340764, 2384615, 2153973]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115845291, 115845291, 126204920, 115845291, 115845291, 111080238, 91816082, 153950150, 153950150, 153950150, 153950150, 91816082, 91816082, 91816082, 91816082, 74901996, 116820062, 116820062, 162414366, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3383636, 3383636, 3093700, 3383636, 3383636, 3544699, 4328855, 2504154, 2504154, 2504154, 2504154, 4328855, 4328855, 4328855, 4328855, 5344276, 3356355, 3356355, 2363259, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204921, 115845292, 115845292, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 114358583, 116820062, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3383636, 3383636, 3093700, 3383636, 3383636, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3430759, 3356355, 2381386, 2169350]⟩,
⟨48940,102007769215,12984237125,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 116998951, 118106647, 161977684, 176641959],[2901213, 2901213, 2901213, 2901213, 2901213, 3149907, 3149907, 2901213, 3149907, 3149907, 3789820, 4139300, 2681556, 2681556, 2681556, 2681556, 4139300, 4139300, 4139300, 4139300, 5521960, 3351349, 3320347, 2370528, 2154715]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 115781740, 116820062, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3383636, 3383636, 3093700, 3383636, 3383636, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3385415, 3356355, 2375534, 2169350]⟩,
⟨50132,104019593952,12151069501,0,0,0,0,[138409838, 138409838, 138409838, 138409838, 138409838, 137745522, 137745522, 152947167, 137745522, 137745522, 106613824, 105310397, 147759984, 147759984, 147759984, 147759984, 105310397, 105310397, 105310397, 105310397, 73476210, 117647205, 121243906, 162137822, 177536299],[2808115, 2808115, 2808115, 2808115, 2808115, 2822697, 2822697, 2520850, 2822697, 2822697, 3699930, 3745231, 2607195, 2607195, 2607195, 2607195, 3745231, 3745231, 3745231, 3745231, 5456263, 3333206, 3232545, 2367863, 2143917]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845292, 128035096, 115845292, 115845292, 90812068, 91816082, 125859754, 125859754, 125859754, 125859754, 91816083, 91816083, 91816083, 91816083, 68431913, 113686622, 116820062, 161159437, 175708303],[3495442, 3495442, 3495442, 3495442, 3495442, 3383636, 3383636, 3042479, 3383636, 3383636, 4379544, 4328855, 3103361, 3103361, 3103361, 3103361, 4328855, 4328855, 4328855, 4328855, 5873570, 3454113, 3356355, 2384149, 2165987]⟩]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 107287946621568866 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 ![5000000000000,1490000000000,0,0] 107287946621568866 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 107287946621568866 ≤ 109662789892180278 := by decide +kernel
end p_31_9_8_0_0_v

namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489388640240,0,0,331207885],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264765184181,11855807849,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148113896892,51984275732,8234796757,103488857],
![0,0,0,589558700],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,460445589414,0,1653361681],
![4903369256141,0,73159995968,0],
![44055923685857,0,0,0],
![0,865202668340,59201871924,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312513348021,100512438671,17290475251,547433970]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406445114]
    | 3 => ![440467522995,127883484004,17320482739,406445114]
    | 4 => ![440467522995,127883484004,17320482739,406445114]
    | 5 => ![1397627549781,100512438671,17290475251,517828859]
    | 7 => ![1471701893721,100825024754,17376807751,507961762]
    | 9 => ![1414119965801,100512438671,17290475251,512092971]
    | 10 => ![1529516225761,101313929499,18469799459,478117250]
    | 12 => ![1394272963235,100908609026,18335413051,518995543]
    | 13 => ![1821676013641,100512438671,17290475251,510378562]
    | 15 => ![1461173523601,100512438671,17290475251,510378562]
    | 16 => ![1677108070721,102008549218,18381499351,479843778]
    | 17 => ![1577561970381,100512438671,17290475251,510378562]
    | 18 => ![1739395363235,103657829946,20791938209,425029603]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116373664, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3368849, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 116373664, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3368849, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 116373664, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3368849, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 88325987, 91816082, 122414205, 122414205, 122414205, 122414205, 91816082, 91816082, 91816082, 91816082, 67638297, 113063506, 116373664, 161005508, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3498839, 3498839, 3132902, 3498839, 3498839, 4505058, 4328855, 3199791, 3199791, 3199791, 3199791, 4328855, 4328855, 4328855, 4328855, 5945574, 3475770, 3368849, 2386711, 2169350]⟩,
⟨49888,100824244751,12854079627,0,0,0,0,[117736112, 117736112, 117736112, 117736112, 117736112, 117408153, 117408153, 126835085, 117408153, 117408153, 91939725, 92126631, 127422615, 127422615, 127422615, 127422615, 92126631, 92126631, 92126631, 92126631, 68791888, 113969260, 116475471, 161229257, 175525635],[3330718, 3330718, 3330718, 3330718, 3330718, 3339896, 3339896, 3076064, 3339896, 3339896, 4322613, 4313176, 3059621, 3059621, 3059621, 3059621, 4313176, 4313176, 4313176, 4313176, 5840910, 3444290, 3365999, 2382987, 2168192]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816083, 91816083, 91816083, 91816083, 67895144, 113265171, 116373664, 161055325, 175429710],[3473474, 3473474, 3473474, 3473474, 3473474, 3460083, 3460083, 3098249, 3460083, 3460083, 4464436, 4328855, 3168582, 3168582, 3168582, 3168582, 4328855, 4328855, 4328855, 4328855, 5922271, 3468761, 3368849, 2385882, 2169350]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 94760215, 95962508, 131331635, 131331635, 131331635, 131331635, 95962508, 95962508, 95962508, 95962508, 69692256, 114676193, 117732987, 161403891, 176710495],[3201273, 3201273, 3201273, 3201273, 3201273, 3230494, 3230494, 2891330, 3230494, 3230494, 4180728, 4129925, 2963486, 2963486, 2963486, 2963486, 4129925, 4129925, 4129925, 4129925, 5759220, 3419720, 3330805, 2380080, 2153887]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111541802, 111541802, 111541802, 111541802, 111541802, 112172935, 112172935, 124552381, 112172935, 112172935, 88162338, 94698049, 122187398, 122187398, 122187398, 122187398, 94698049, 94698049, 94698049, 94698049, 67586057, 113022488, 117163044, 160995375, 176590752],[3528657, 3528657, 3528657, 3528657, 3528657, 3506722, 3506722, 3139950, 3506722, 3506722, 4513320, 4183354, 3206139, 3206139, 3206139, 3206139, 4183354, 4183354, 4183354, 4183354, 5950314, 3477195, 3346756, 2386880, 2155333]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 113848898, 113848898, 126204921, 113848898, 113848898, 109013300, 91816083, 151085505, 151085505, 151085505, 151085505, 91816083, 91816083, 91816083, 91816083, 74242180, 116605968, 116373664, 162286389, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3448473, 3448473, 3093700, 3448473, 3448473, 3616535, 4328855, 2551839, 2551839, 2551839, 2551839, 4328855, 4328855, 4328855, 4328855, 5395314, 3362347, 3368849, 2365390, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 91426090, 91816082, 126710750, 126710750, 126710750, 126710750, 91816082, 91816082, 91816082, 91816082, 68627924, 113840521, 116373664, 161197455, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3448473, 3448473, 3093700, 3448473, 3448473, 4348544, 4328855, 3079544, 3079544, 3079544, 3079544, 4328855, 4328855, 4328855, 4328855, 5855786, 3448764, 3368849, 2383516, 2169350]⟩,
⟨48940,102007769215,12984237125,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 101960512, 95740629, 141310789, 141310789, 141310789, 141310789, 95740629, 95740629, 95740629, 95740629, 71990762, 116480889, 117660249, 161849707, 176641959],[2901213, 2901213, 2901213, 2901213, 2901213, 3149907, 3149907, 2901213, 3149907, 3149907, 3876479, 4139300, 2744437, 2744437, 2744437, 2744437, 4139300, 4139300, 4139300, 4139300, 5574462, 3365848, 3332841, 2372659, 2154715]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 97104137, 91816082, 134580161, 134580161, 134580161, 134580161, 91816082, 91816083, 91816082, 91816082, 70440492, 115263678, 116373664, 161549018, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3448473, 3448473, 3093700, 3448473, 3448473, 4081685, 4328855, 2892179, 2892179, 2892179, 2892179, 4328855, 4328855, 4328855, 4328855, 5697819, 3399914, 3368849, 2377664, 2169350]⟩,
⟨50132,103657049943,12230143399,0,0,0,0,[139151578, 139151578, 139151578, 139151578, 139151578, 135507769, 135507769, 150462455, 135507769, 135507769, 104999210, 104412418, 145522231, 145522231, 145522231, 145522231, 104412418, 104412418, 104412418, 104412418, 72960787, 117242515, 120503123, 162037852, 177453558],[2791833, 2791833, 2791833, 2791833, 2791833, 2871817, 2871817, 2562210, 2871817, 2871817, 3756046, 3776440, 2651993, 2651993, 2651993, 2651993, 3776440, 3776440, 3776440, 3776440, 5497276, 3344532, 3253277, 2369527, 2144916]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 84173668, 91816082, 116659354, 116659354, 116659354, 116659354, 91816082, 91816083, 91816083, 91816083, 66312778, 112022760, 116373664, 160748412, 175429710],[3755983, 3755983, 3755983, 3755983, 3755983, 3698850, 3698850, 3311738, 3698850, 3698850, 4739736, 4328855, 3360853, 3360853, 3360853, 3360853, 4328855, 4328855, 4328855, 4328855, 6065838, 3511941, 3368849, 2390991, 2169350]⟩]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 106921625830594484 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 ![5000000000000,1490000000000,0,0] 106921625830594484 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 106921625830594484 ≤ 109267868092189426 := by decide +kernel
end p_31_9_9_0_0_v

namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23235358803,481297034,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1649435726596,11933726600,8689182251,487640293],
![0,91512206394,4732702958,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,184003623197,0,454599051],
![9768778871605,287394045612,86770572425,820490026],
![0,0,0,125562890],
![40821032811375,791409380731,20371336118,0],
![18052455836401,0,25731437530,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688815924,100512438671,18192530684,460191620]
  | some i => match i.val with
    | 1 => ![440467644162,125488342865,17861023201,406356315]
    | 3 => ![440467644162,125488342865,17861023201,406356315]
    | 4 => ![440467644162,125488342865,17861023201,406356315]
    | 5 => ![1397627646204,100512438671,17831015984,482148837]
    | 7 => ![1467947107624,100528438720,18445628684,457461346]
    | 9 => ![1417713056404,100512438671,17847627284,474497935]
    | 10 => ![1529516322184,100608356906,18625948773,451261926]
    | 12 => ![1390765772663,100512438671,20895689958,484762660]
    | 13 => ![1577562066804,100512438671,17831015984,468126356]
    | 15 => ![1461173288964,100512438671,17831015984,468126356]
    | 16 => ![1604757652624,102057728834,19384524884,434026580]
    | 17 => ![1577562066804,100512438671,17831015984,468126356]
    | 18 => ![1749596972663,103258931590,22871339158,403070695]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815983, 139745719, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689446, 2778791, 2296015, 2079200]⟩,
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 188310127, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 143815982, 139745719, 167994968, 182896826],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 2013846, 3437996, 1743768, 1743768, 1743768, 1743768, 3437996, 3437996, 3437996, 3437996, 5110612, 2689447, 2778791, 2270365, 2079200]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 170456466, 116361187, 218204570, 218204570, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 143835503, 140470498, 168207375, 183579729],[3339124, 3339124, 3339124, 3339124, 3339124, 3081795, 3081795, 2813823, 3081795, 3081795, 2229391, 3369198, 1711632, 1711632, 1711632, 1711632, 3369198, 3369198, 3369198, 3369198, 5034890, 2689018, 2762882, 2266829, 2070956]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 170456466, 114210102, 170456466, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 143815983, 139765308, 168055638, 182915283],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 2229391, 3435919, 2229391, 1741881, 1741881, 1741881, 3435919, 3435919, 3435919, 3435919, 5088983, 2689446, 2778361, 2269355, 2078978]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 170456466, 219608864, 170456466, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 143933007, 140651751, 168393351, 183750509],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 1936167, 3353724, 2229391, 1700072, 2229391, 2229391, 3353724, 3353724, 3353724, 3353724, 4968591, 2686878, 2758903, 2263734, 2068894]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 170456466, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 143815982, 143360076, 167974240, 184155020],[3538409, 3538409, 3538409, 3538409, 3538409, 3201720, 3201720, 2469439, 3201720, 3201720, 2229391, 3372397, 1746904, 1746904, 2229391, 1746904, 3372397, 3372397, 3372397, 3372397, 5118001, 2689447, 2699454, 2270710, 2064010]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150348, 114150348, 81083546, 143815983, 139745719, 168538478, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4923443, 2689446, 2778791, 2261318, 2079200]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 143815982, 139745719, 168186914, 182896826],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 1976419, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5042184, 2689447, 2778791, 2267170, 2079200]⟩,
⟨48940,102056948831,12974007224,0,0,0,0,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 170456466, 119738509, 224914226, 170456466, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 145701309, 141577687, 168620625, 184622947],[3032810, 3032810, 3032810, 3032810, 3032810, 2899957, 2899957, 2663389, 2899957, 2899957, 2229391, 3274676, 1656401, 2229391, 1656401, 1656401, 3274676, 3274676, 3274676, 3274676, 4898264, 2648062, 2738579, 2259951, 2058361]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 143815983, 139745719, 168538478, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2689446, 2778791, 2261318, 2079200]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 170456466, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 147080120, 145689851, 169058126, 185052098],[2773919, 2773919, 2773919, 2773919, 2773919, 2723446, 2723446, 2229391, 2723446, 2723446, 2229391, 3069415, 1582918, 1582918, 1582918, 1582918, 3069415, 3069415, 3069415, 3069415, 4764167, 2618512, 2648314, 2252668, 2053180]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171801, 191337800, 115450762, 216860215, 170456466, 170456466, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 143815982, 140172034, 168182430, 183298509],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 1977294, 3394678, 1722698, 2229391, 2229391, 1722698, 3394678, 3394678, 3394678, 3394678, 5043783, 2689447, 2769434, 2267245, 2074351]⟩]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 119044146169925811 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 ![5000000000000,1490000000000,0,0] 119044146169925811 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 119044146169925811 ≤ 121418989440537223 := by decide +kernel
end p_3_1_0_0_0_v

namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![834828015060,6938808508,5105981550,576602593],
![0,75201438734,5559051951,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,236516048298,0,1513449749],
![8992943482884,247922906889,80499634300,0],
![41810948439615,0,0,0],
![0,799577861869,29549160171,0],
![18052455836401,0,24765538149,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890849062152,111476029485,19927630687,429661394]
  | some i => match i.val with
    | 1 => ![440467644162,119740601946,19158185395,406356295]
    | 3 => ![440467644162,119740601946,19158185395,406356295]
    | 4 => ![440467644162,119740601946,19158185395,406356295]
    | 5 => ![1843888863272,110293415723,19128178179,446623938]
    | 7 => ![1866722733592,110293415723,19128178179,446623938]
    | 9 => ![1699532573971,110293415723,21258969625,477051478]
    | 10 => ![2017716220052,110293415723,19128178179,446623938]
    | 12 => ![1927040210292,111488577853,22289310825,421896295]
    | 13 => ![2259939248592,110293415723,19128178179,446623938]
    | 15 => ![1948521369452,110293415723,19128178179,446623938]
    | 16 => ![2219272173971,114234599719,22599191225,373703795]
    | 17 => ![2102101427692,110293415723,19128178179,446623938]
    | 18 => ![2448792173971,117282299314,26717917049,342311219]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 156591633, 107168382, 170456466, 170456466, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 133850054, 130061845, 168453964, 182896826],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 2460184, 3680656, 2229391, 2229391, 2135853, 2135853, 3680656, 3680656, 3680656, 3680656, 5177509, 2908205, 2991359, 2262725, 2079200]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985281, 123985280, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 157705592, 107168382, 170456466, 179471976, 179471976, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 133850054, 130061845, 168522936, 182896826],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 2441641, 3680656, 2229391, 2120548, 2120548, 2120548, 3680656, 3680656, 3680656, 3680656, 5152921, 2908205, 2991359, 2261577, 2079200]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 149549167, 107168382, 170189808, 170189808, 170189808, 170189808, 107168382, 107168382, 107168382, 107168382, 75065733, 133850055, 132574926, 168017921, 184191172],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 2577413, 3680656, 2233830, 2233830, 2233830, 2233830, 3680656, 3680656, 3680656, 3680656, 5332954, 2908205, 2936195, 2269983, 2063574]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 170456466, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 133850054, 130061845, 168979027, 182896826],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2319023, 3680656, 2229391, 2229391, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 4990328, 2908205, 2991359, 2253985, 2079200]⟩,
⟨51784,111487797850,11010113042,0,0,0,0,[127991470, 127991470, 127991470, 127991470, 127991470, 136472263, 136472263, 162694964, 136472263, 136472263, 160648181, 118540445, 182820698, 182820698, 170456466, 182820698, 118540445, 118540445, 118540445, 118540445, 78608803, 135308208, 133789951, 168705131, 184759941],[3043700, 3043700, 3043700, 3043700, 3043700, 2850646, 2850646, 2358589, 2850646, 2850646, 2392659, 3308207, 2080120, 2080120, 2229391, 2080120, 3308207, 3308207, 3308207, 3308207, 5087970, 2876198, 2909525, 2258544, 2056707]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 176888747, 107168382, 201302772, 170456466, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 133850054, 130061845, 169710686, 182896826],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2151735, 3680656, 1856988, 2229391, 1856988, 1856988, 3680656, 3680656, 3680656, 3680656, 4762356, 2908205, 2991359, 2241805, 2079200]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 161696154, 107168382, 170456466, 184013311, 184013311, 170456466, 107168382, 107168382, 107168382, 107168382, 78943341, 133850054, 130061845, 168770017, 182896826],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 2375215, 3680656, 2229391, 2065721, 2065721, 2229391, 3680656, 3680656, 3680656, 3680656, 5064839, 2908205, 2991359, 2257464, 2079200]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 174904794, 119655124, 170456466, 170456466, 199044996, 199044996, 119655124, 119655124, 119655124, 119655124, 83159853, 138062814, 134155376, 169587847, 185490521],[2613168, 2613168, 2613168, 2613168, 2613168, 2525021, 2525021, 2320937, 2525021, 2525021, 2175687, 3277010, 2229391, 2229391, 1884246, 1884246, 3277010, 3277010, 3277010, 3277010, 4800007, 2815732, 2901503, 2243850, 2047887]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168382, 192539842, 192539842, 170456466, 192539842, 107168383, 107168382, 107168383, 107168383, 81335104, 133850054, 130061845, 169233921, 182896826],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2250496, 3680656, 1962782, 1962782, 2229391, 1962782, 3680656, 3680656, 3680656, 3680656, 4908488, 2908205, 2991359, 2249742, 2079200]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 170456466, 134470684, 211787616, 170456466, 211787616, 211787616, 134470684, 134470684, 134470684, 134470684, 86734264, 142376818, 139012364, 170281135, 186064321],[2359411, 2359411, 2359411, 2359411, 2359411, 2312909, 2312909, 1932832, 2312909, 2312909, 2229391, 2894582, 1764453, 2229391, 1764453, 1764453, 2894582, 2894582, 2894582, 2894582, 4587510, 2721037, 2794889, 2232310, 2040960]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 158882589, 109948041, 180811421, 180811421, 180811421, 180811421, 109948041, 109948041, 109948041, 109948041, 78045184, 134787852, 130973101, 168595812, 183755431],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 2422049, 3584048, 2104377, 2104377, 2104377, 2104377, 3584048, 3584048, 3584048, 3584048, 5126941, 2887620, 2971356, 2260364, 2068835]⟩]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 121508276038363065 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 ![5000000000000,1490000000000,0,0] 121508276038363065 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 121508276038363065 ≤ 123954950039815841 := by decide +kernel
end p_9_0_0_0_0_v

namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![817902676281,0,0,247829265],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![366656804944,13392305694,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922693893096,5545473249,4272309230,0],
![0,76761462237,6440274367,556196624],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,484438955187,0,1374599262],
![8992943482884,0,80499634300,0],
![41810948439615,0,0,139459344],
![0,799577861869,29791841594,0],
![18052455836401,0,24522856726,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1740232635144,110284721770,19080628083,496114447]
  | some i => match i.val with
    | 1 => ![440467644162,119951296980,19110635299,406356226]
    | 3 => ![440467644162,119951296980,19110635299,406356226]
    | 4 => ![440467644162,119951296980,19110635299,406356226]
    | 5 => ![1843888845384,110284721770,19080628083,472277271]
    | 7 => ![1866722715704,110284721770,19080628083,467027014]
    | 9 => ![1863974586644,110284721770,19262157183,467658339]
    | 10 => ![2017716202164,110451410014,19080628083,467027014]
    | 12 => ![1930870720443,111450117930,22206414393,452274775]
    | 13 => ![2434017862024,110284721770,19080628083,467027014]
    | 15 => ![1948521351564,110284721770,19080628083,467027014]
    | 16 => ![2292452320443,113180766192,21849316129,405639802]
    | 17 => ![2102101409804,110293415723,19128177783,465377162]
    | 18 => ![2427497966384,118114948706,26952198985,367715271]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[4775072, 4775072, 4775072, 4775072, 4775072, 4409481, 4409481, 3654111, 4409481, 4409481, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,110283941767,12905731940,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139271728, 122726252, 122726252, 152855847, 107168382, 173952873, 170456466, 173952873, 173952873, 107168382, 107168382, 107168383, 107168383, 76121304, 133850054, 130061845, 168222658, 182896826],[3198267, 3198267, 3198267, 3198267, 3198267, 3191058, 3191058, 2789196, 3191058, 3191058, 2522370, 3680656, 2187180, 2229391, 2187180, 2187180, 3680656, 3680656, 3680656, 3680656, 5259967, 2908205, 2991359, 2266575, 2079200]⟩,
⟨49888,110283941767,10804653884,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 123993959, 123993959, 139271728, 123993959, 123993959, 153969806, 107168382, 175220580, 175220580, 175220580, 175220580, 107168382, 107168382, 107168382, 107168382, 76476907, 133850054, 130061845, 168291630, 182896826],[3155822, 3155822, 3155822, 3155822, 3155822, 3155579, 3155579, 2789196, 3155579, 3155579, 2503827, 3680656, 2171875, 2171875, 2171875, 2171875, 3680656, 3680656, 3680656, 3680656, 5235379, 2908205, 2991359, 2265427, 2079200]⟩,
⟨53272,110283941767,13923015806,0,0,0,0,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140596761, 123841372, 123841372, 153835725, 107168383, 175067993, 175067993, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 76434105, 133850054, 130275913, 168283329, 183098525],[3160930, 3160930, 3160930, 3160930, 3160930, 3159849, 3159849, 2760111, 3159849, 3159849, 2506059, 3680656, 2173717, 2173717, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5238339, 2908205, 2986660, 2265565, 2076765]⟩,
⟨58946,110450630011,16446549679,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 161336058, 107168382, 170456466, 183603515, 183603515, 183603515, 107168382, 107168382, 107168382, 107168382, 78828390, 133850054, 130061845, 168747721, 182896826],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 2381209, 3680656, 2229391, 2070669, 2070669, 2070669, 3680656, 3680656, 3680656, 3680656, 5072787, 2908205, 2991359, 2257835, 2079200]⟩,
⟨51784,111449337927,11018694270,0,0,0,0,[128245895, 128245895, 128245895, 128245895, 128245895, 127555352, 127555352, 152598764, 127555352, 127555352, 157099273, 118413299, 178781972, 170456466, 170456466, 178781972, 118413299, 118413299, 118413299, 118413299, 77475907, 135271892, 133748269, 168485395, 184578077],[3036579, 3036579, 3036579, 3036579, 3036579, 3055906, 3055906, 2526649, 3055906, 3055906, 2451734, 3311765, 2128879, 2229391, 2229391, 2128879, 3311765, 3311765, 3311765, 3311765, 5166304, 2876995, 2910439, 2262202, 2058903]⟩,
⟨46746,110283941767,8755326128,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 124143804, 124143804, 139271728, 124143804, 124143804, 170456466, 107168382, 201302772, 201302772, 201302772, 170456466, 107168382, 107168382, 107168383, 107168382, 85311626, 133850054, 130061845, 170005202, 182896826],[2789196, 2789196, 2789196, 2789196, 2789196, 3151385, 3151385, 2789196, 3151385, 3151385, 2229391, 3680656, 1856988, 1856988, 1856988, 2229391, 3680656, 3680656, 3680656, 3680656, 4672085, 2908205, 2991359, 2236903, 2079200]⟩,
⟨49416,110283941767,10638195006,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 124143804, 124143804, 139271728, 124143804, 124143804, 157960367, 107168383, 170456466, 179761915, 170456466, 179761915, 107168383, 107168383, 107168383, 107168383, 77750789, 133850054, 130061845, 168538711, 182896826],[3005487, 3005487, 3005487, 3005487, 3005487, 3151385, 3151385, 2789196, 3151385, 3151385, 2437400, 3680656, 2229391, 2117048, 2229391, 2117048, 3680656, 3680656, 3680656, 3680656, 5147297, 2908205, 2991359, 2261314, 2079200]⟩,
⟨48940,113179986189,10660292912,0,0,0,0,[152261674, 152261674, 152261674, 152261674, 152261674, 147629834, 147629834, 159483324, 147629834, 147629834, 174739119, 117128774, 198856454, 198856454, 170456466, 198856454, 117128774, 117128774, 117128774, 117128774, 83106966, 137210478, 133327162, 169577589, 185482031],[2532260, 2532260, 2532260, 2532260, 2532260, 2609362, 2609362, 2412049, 2609362, 2609362, 2177687, 3347715, 1886522, 1886522, 2229391, 1886522, 3347715, 3347715, 3347715, 3347715, 4803151, 2834442, 2919683, 2244021, 2047990]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 124392940, 124392940, 139618808, 124392940, 124392940, 165452799, 107339426, 188288445, 188288445, 188288445, 188288445, 107339426, 107339426, 107339426, 107339426, 80142552, 133860662, 130117919, 169002615, 182949659],[2781577, 2781577, 2781577, 2781577, 2781577, 3144412, 3144412, 2781577, 3144412, 3144412, 2312682, 3674711, 2014108, 2014108, 2014108, 2014108, 3674711, 3674711, 3674711, 3674711, 4981920, 2907972, 2990128, 2253592, 2078563]⟩,
⟨50132,118114168703,9076924208,0,0,0,0,[161231230, 161231230, 161231230, 161231230, 161231230, 155127371, 155127371, 185584100, 155127371, 155127371, 181327354, 135484467, 206353992, 206353992, 206353992, 170456466, 135484467, 135484467, 135484467, 135484467, 85210088, 143403297, 139344713, 169985508, 185819645],[2382954, 2382954, 2382954, 2382954, 2382954, 2484558, 2484558, 2046757, 2484558, 2484558, 2098149, 2872329, 1809180, 1809180, 1809180, 2229391, 2872329, 2872329, 2872329, 2872329, 4678121, 2698505, 2787594, 2237231, 2043914]⟩,
⟨45067,110283941767,10752507906,0,0,0,0,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139271728, 116971401, 116971401, 147798945, 107168382, 168198022, 168198022, 168198022, 168198022, 107168382, 107168382, 107168382, 107168382, 74507021, 133850054, 130061845, 167909554, 182896826],[3390950, 3390950, 3390950, 3390950, 3390950, 3352120, 3352120, 2789196, 3352120, 3352120, 2606547, 3680656, 2266985, 2266985, 2266985, 2266985, 3680656, 3680656, 3680656, 3680656, 5374241, 2908205, 2991359, 2271787, 2079200]⟩]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 120253822159500095 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 ![5000000000000,1490000000000,0,0] 120253822159500095 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 120253822159500095 ≤ 122600064421095037 := by decide +kernel
end p_9_1_1_0_0_v

namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41121726657,7415976888,707154031],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2162526598740,521228345707,0,453455193],
![7447650968460,0,79430015605,1045559182],
![1090107558286,0,0,0],
![42539106247376,803806991933,33917692802,0],
![18005194100537,0,24262863098,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890849076826,111476029485,19927630687,460013490]
  | some i => match i.val with
    | 1 => ![440467567340,119740601946,19158185395,406357018]
    | 3 => ![440467567340,119740601946,19158185395,406357018]
    | 4 => ![440467567340,119740601946,19158185395,406357018]
    | 5 => ![1843888877946,110293415723,19128178007,470916658]
    | 7 => ![1866722748266,110293415723,19128178007,465615042]
    | 9 => ![1699532497149,110293415723,21258969189,504431210]
    | 10 => ![2017716234726,110293415723,19128178007,446623666]
    | 12 => ![1923346497149,111642833043,22333982181,452468946]
    | 13 => ![2433960952266,110293415723,19128178007,446623666]
    | 15 => ![1948521384126,110293415723,19128178007,446623666]
    | 16 => ![2312832097149,113058729438,21673013507,389525291]
    | 17 => ![2102101111306,110293415723,19128178007,446623666]
    | 18 => ![2448792109206,117282299314,26717917461,342311219]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 124969068, 165988896, 182393695],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3128288, 2303758, 2085275]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 124969068, 165988896, 182393695],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3128288, 2303758, 2085275]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 124969068, 165988896, 182393695],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 4775988, 4150265, 4166485, 4166485, 4166485, 4166485, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3128288, 2303758, 2085275]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481129, 95481128, 95481128, 95481128, 70664578, 120660071, 124969068, 167988820, 182393695],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 3383103, 4150265, 2951980, 2951980, 2951980, 2951980, 4150265, 4150265, 4150265, 4150265, 5679988, 3248885, 3128288, 2270468, 2085275]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618809, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 120889951, 124969068, 168057792, 182393695],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 3351927, 4150265, 2924153, 2924153, 2924153, 2924153, 4150265, 4150265, 4150265, 4150265, 5651692, 3242451, 3128288, 2269319, 2085275]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 119206769, 127482148, 167552777, 183688041],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5874972, 3289558, 3057954, 2277726, 2069648]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920450, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481129, 95481129, 95481128, 73371664, 122410070, 124969068, 168513883, 182393695],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 3145767, 4150265, 2740142, 2740142, 2740142, 2740142, 4150265, 4150265, 4150265, 4150265, 5464582, 3199907, 3128288, 2261727, 2085275]⟩,
⟨51784,111642053040,10975695423,0,0,0,0,[127746136, 127746136, 127746136, 127746136, 127746136, 136267191, 136267191, 163021031, 136267191, 136267191, 119740689, 100356340, 136267191, 136267191, 136267191, 136267191, 100356340, 100356340, 100356340, 100356340, 71902001, 121460005, 128749852, 168228829, 184247576],[3050566, 3050566, 3050566, 3050566, 3050566, 2855147, 2855147, 2353161, 2855147, 2855147, 3274615, 3944263, 2855147, 2855147, 2855147, 2855147, 3944263, 3944263, 3944263, 3944263, 5581525, 3226497, 3022475, 2266472, 2062893]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 126600594, 124969068, 169771192, 182393695],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2671114, 4150265, 2326615, 2326615, 2326615, 2326615, 4150265, 4150265, 4150265, 4150265, 5001870, 3082627, 3128288, 2240798, 2085275]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 121713454, 124969068, 168304873, 182393695],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 3240242, 4150265, 2824467, 2824467, 2824467, 2824467, 4150265, 4150265, 4150265, 4150265, 5550328, 3219403, 3128288, 2265207, 2085275]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 138741853, 104635214, 157890879, 157890879, 157890879, 157890879, 104635214, 104635214, 104635214, 104635214, 77967625, 125381135, 127970054, 169405310, 185221290],[2509728, 2509728, 2509728, 2509728, 2509728, 2631923, 2631923, 2433507, 2631923, 2631923, 2800827, 3768697, 2438557, 2438557, 2438557, 2438557, 3768697, 3768697, 3768697, 3768697, 5132304, 3116756, 3044299, 2246889, 2051138]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 123259612, 124969068, 168768776, 182393695],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 3030551, 4150265, 2637304, 2637304, 2637304, 2637304, 4150265, 4150265, 4150265, 4150265, 5360013, 3176131, 3128288, 2257484, 2085275]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 126749906, 133919587, 169815991, 185561190],[2359411, 2359411, 2359411, 2359411, 2359411, 2312909, 2312909, 1932832, 2312909, 2312909, 2655232, 3396402, 2312909, 2312909, 2312909, 2312909, 3396402, 3396402, 3396402, 3396402, 4985900, 3078448, 2906679, 2240053, 2047034]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 121132839, 125880324, 168130668, 183252301],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 3318986, 4032811, 2894751, 2894751, 2894751, 2894751, 4032811, 4032811, 4032811, 4032811, 5621795, 3235653, 3102785, 2268106, 2074909]⟩]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 116969455672369803 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 ![5000000000000,1490000000000,0,0] 116969455672369803 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 116969455672369803 ≤ 119416129673822579 := by decide +kernel
end p_9_8_8_0_0_v

namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951416,13557741499,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360358434432,3527044297,9211246821,0],
![0,60648504895,0,632178150],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186097,497966347093,0,1472379167],
![8389567403028,0,75615063364,0],
![42580744814655,0,0,159019405],
![0,568998908988,60700606031,0],
![18052455836401,235112177260,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829373868632,110190055975,19080628084,458005483]
  | some i => match i.val with
    | 1 => ![440467644162,119951296980,19110635299,406356295]
    | 3 => ![440467644162,119951296980,19110635299,406356295]
    | 4 => ![440467644162,119951296980,19110635299,406356295]
    | 5 => ![1843888863272,110190055975,19080628084,458005483]
    | 7 => ![1866722733592,110262415742,19080628084,449416599]
    | 9 => ![1787398440172,110190055975,20178484084,467658339]
    | 10 => ![2017716220052,110285974210,19080628084,447746924]
    | 12 => ![1902885773971,112491568088,22544857001,442100663]
    | 13 => ![2434017879912,110276488252,19080628084,447746924]
    | 15 => ![1948521369452,110276488252,19080628084,447746924]
    | 16 => ![2301248973971,112874561691,21762208713,387636219]
    | 17 => ![2102101427692,110293415723,19128177784,445740515]
    | 18 => ![2471208573971,116405779809,26471291985,351262999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100167, 122531294, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 126100166, 122531294, 168453964, 182896826],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 3011200, 3884618, 2620108, 2620108, 2620108, 2620108, 3884618, 3884618, 3884618, 3884618, 5357125, 3096632, 3196514, 2262725, 2079200]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 126100166, 122531294, 168522936, 182896826],[3155822, 3155822, 3155822, 3155822, 3155822, 3036594, 3036594, 2789196, 3036594, 3036594, 2986748, 3884618, 2599006, 2599006, 2599006, 2599006, 3884618, 3884618, 3884618, 3884618, 5332125, 3096632, 3196514, 2261577, 2079200]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767890, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 126100166, 123825935, 168283329, 184116666],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 3088183, 3884618, 2688745, 2688745, 2688745, 2688745, 3884618, 3884618, 3884618, 3884618, 5427127, 3096632, 3160281, 2265565, 2064474]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920451, 128920451, 137638170, 101767891, 156634866, 156634866, 156634866, 156634866, 101767891, 101767891, 101767891, 101767891, 77429210, 126100166, 122531294, 168979027, 182896826],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 2825054, 3884618, 2459465, 2459465, 2459465, 2459465, 3884618, 3884618, 3884618, 3884618, 5169532, 3096632, 3196514, 2253985, 2079200]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 130304693, 126616824, 168632170, 184699555],[3088600, 3088600, 3088600, 3088600, 3088600, 2987162, 2987162, 2472927, 2987162, 2987162, 2948022, 3435220, 2565586, 2565586, 2565586, 2565586, 3435220, 3435220, 3435220, 3435220, 5293184, 2986028, 3082172, 2259758, 2057436]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 157947545, 101767891, 179747323, 179747323, 179747323, 179747323, 101767891, 101767891, 101767891, 101767891, 83912446, 126100167, 122531294, 170236508, 182896826],[2789196, 2789196, 2789196, 2789196, 2789196, 3025308, 3025308, 2789196, 3025308, 3025308, 2437614, 3884618, 2117224, 2117224, 2117224, 2117224, 3884618, 3884618, 3884618, 3884618, 4755266, 3096632, 3196514, 2233053, 2079200]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 126100166, 122531294, 168770017, 182896826],[3005487, 3005487, 3005487, 3005487, 3005487, 3025308, 3025308, 2789196, 3025308, 3025308, 2899152, 3884618, 2523412, 2523412, 2523412, 2523412, 3884618, 3884618, 3884618, 3884618, 5244043, 3096632, 3196514, 2257464, 2079200]⟩,
⟨48940,112873781688,10723986822,0,0,0,0,[152845925, 152845925, 152845925, 152845925, 152845925, 147041271, 147041271, 158847504, 147041271, 147041271, 151470370, 111414946, 172376174, 172376174, 172376174, 172376174, 111414946, 111414946, 111414946, 111414946, 81844777, 129354877, 125693890, 169835465, 185695463],[2522535, 2522535, 2522535, 2522535, 2522535, 2619159, 2619159, 2422633, 2619159, 2619159, 2545432, 3533066, 2206215, 2206215, 2206215, 2206215, 3533066, 3533066, 3533066, 3533066, 4878188, 3006877, 3108003, 2239728, 2045413]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 126157873, 122587367, 169233921, 182949659],[2781577, 2781577, 2781577, 2781577, 2781577, 3011732, 3011732, 2781577, 3011732, 3011732, 2734688, 3877391, 2381480, 2381480, 2381480, 2381480, 3877391, 3877391, 3877391, 3877391, 5078665, 3095017, 3194945, 2249742, 2078563]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 159761895, 125332671, 181812087, 181812087, 170456466, 181812087, 125332671, 125332671, 125332671, 125332671, 84491630, 135069784, 131247054, 170348846, 186120362],[2334627, 2334627, 2334627, 2334627, 2334627, 2373394, 2373394, 1954566, 2373394, 2373394, 2407412, 3118112, 2092296, 2092296, 2229391, 2092296, 3118112, 3118112, 3118112, 3118112, 4720833, 2881431, 2965343, 2231183, 2040283]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171802, 126171801, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767891, 101767891, 101767891, 101767891, 74496078, 126100166, 122531294, 168410120, 182896826],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 3030871, 3884618, 2637590, 2637590, 2637590, 2637590, 3884618, 3884618, 3884618, 3884618, 5375111, 3096632, 3196514, 2263455, 2079200]⟩]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 118473067088208105 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 ![5000000000000,1490000000000,0,0] 118473067088208105 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 118473067088208105 ≤ 120847910358819517 := by decide +kernel
end p_9_9_0_0_0_v

namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443232951417,13573258591,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8667805517,7463526985,706379069],
![0,32549839376,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,314461815373,0,454230155],
![7447650968460,1010573522267,77775606908,1044784219],
![1092947039829,0,1678649917,0],
![42536266765834,0,33893593089,0],
![18005194100537,0,24262721592,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829373883304,110174538883,19080627909,475060957]
  | some i => match i.val with
    | 1 => ![440467567339,119951296980,19110635299,406357018]
    | 3 => ![440467567339,119951296980,19110635299,406357018]
    | 4 => ![440467567339,119951296980,19110635299,406357018]
    | 5 => ![1843888877944,110174538883,19080627909,471691621]
    | 7 => ![1866722748264,110174538883,19080627909,466390005]
    | 9 => ![1787398454844,110174538883,20178483909,484806405]
    | 10 => ![2017716234724,110270457118,19080627909,447395871]
    | 12 => ![1943922629664,110765888366,21721689232,448466357]
    | 13 => ![2434017894584,110263928171,19080627909,447395871]
    | 15 => ![1948521384124,110263928171,19080627909,447398453]
    | 16 => ![2314670497147,113087958046,21629599809,390478263]
    | 17 => ![2102101111304,110293415723,19128177609,445389717]
    | 18 => ![2471504897147,116394196330,26468032576,351222595]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 124997654, 165988896, 182393695],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3127488, 2303758, 2085275]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 124997654, 165988896, 182393695],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3127488, 2303758, 2085275]⟩,
⟨66736,119950516977,19109559587,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 90219103, 90219103, 107932151, 90219103, 90219103, 79277319, 95481129, 90219103, 90219103, 90219103, 90219103, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 124997654, 165988896, 182393695],[5095964, 5095964, 5095964, 5095964, 5095964, 4409481, 4409481, 3654111, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3127488, 2303758, 2085275]⟩,
⟨53888,110173758880,12930174289,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 120660071, 124997654, 167988820, 182393695],[3198267, 3198267, 3198267, 3198267, 3198267, 3094627, 3094627, 2789196, 3094627, 3094627, 3527406, 4150265, 3072074, 3072074, 3072074, 3072074, 4150265, 4150265, 4150265, 4150265, 5679988, 3248885, 3127488, 2270468, 2085275]⟩,
⟨49888,110173758880,10828524801,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 126171801, 126171801, 139271728, 126171801, 126171801, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 120889951, 124997654, 168057792, 182393695],[3155822, 3155822, 3155822, 3155822, 3155822, 3094627, 3094627, 2789196, 3094627, 3094627, 3488690, 4150265, 3036594, 3036594, 3036594, 3036594, 4150265, 4150265, 4150265, 4150265, 5651692, 3242451, 3127488, 2269319, 2085275]⟩,
⟨53272,110173758880,13946243781,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 120091355, 126292296, 167818185, 183613535],[3303275, 3303275, 3303275, 3303275, 3303275, 3159849, 3159849, 2615097, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5750821, 3264801, 3091255, 2273308, 2070548]⟩,
⟨58946,110269677115,16486596119,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 122410070, 124997654, 168513883, 182393695],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2789196, 3017701, 3017701, 3265735, 4150265, 2847221, 2847221, 2847221, 2847221, 4150265, 4150265, 4150265, 4150265, 5464582, 3199907, 3127488, 2261727, 2085275]⟩,
⟨51784,110765108363,11171360461,0,0,0,0,[129112783, 129112783, 129112783, 129112783, 129112783, 132531369, 132531369, 158551741, 132531369, 132531369, 116457948, 97617572, 132531369, 132531369, 132531369, 132531369, 97617572, 97617572, 97617572, 97617572, 72222443, 121667155, 128112468, 168290982, 184299016],[3012318, 3012318, 3012318, 3012318, 3012318, 2937151, 2937151, 2427556, 2937151, 2937151, 3366490, 4059990, 2937151, 2937151, 2937151, 2937151, 4059990, 4059990, 4059990, 4059990, 5556027, 3220699, 3040314, 2265438, 2062272]⟩,
⟨46746,110263148168,8759809025,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128733356, 128733356, 139271728, 128733356, 128733356, 140367370, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 126601166, 124997654, 169771364, 182393695],[2789196, 2789196, 2789196, 2789196, 2789196, 3022937, 3022937, 2789196, 3022937, 3022937, 2765146, 4150265, 2407764, 2407764, 2407764, 2407764, 4150265, 4150265, 4150265, 4150265, 5001809, 3082611, 3127488, 2240795, 2085275]⟩,
⟨49416,110263148168,10642673929,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128733356, 128733356, 139271728, 128733356, 128733356, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 121713454, 124997654, 168304873, 182393695],[3005487, 3005487, 3005487, 3005487, 3005487, 3022937, 3022937, 2789196, 3022937, 3022937, 3360211, 4150265, 2931547, 2931547, 2931547, 2931547, 4150265, 4150265, 4150265, 4150265, 5550328, 3219403, 3127488, 2265207, 2085275]⟩,
⟨48940,113087178043,10679598029,0,0,0,0,[153737383, 153737383, 153737383, 153737383, 153737383, 146143235, 146143235, 157877364, 146143235, 146143235, 134544980, 104650093, 153114757, 153114757, 153114757, 153114757, 104650093, 104650093, 104650093, 104650093, 77996255, 125399642, 128003518, 169410863, 185225886],[2507696, 2507696, 2507696, 2507696, 2507696, 2638362, 2638362, 2438782, 2638362, 2638362, 2892951, 3768180, 2518060, 2518060, 2518060, 2518060, 3768180, 3768180, 3768180, 3768180, 5130324, 3116238, 3043363, 2246796, 2051082]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129241735, 129241735, 139618808, 129241735, 129241735, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 123259612, 125053728, 168768776, 182446528],[2781577, 2781577, 2781577, 2781577, 2781577, 3009361, 3009361, 2781577, 3009361, 3009361, 3150519, 4143038, 2744384, 2744384, 2744384, 2744384, 4143038, 4143038, 4143038, 4143038, 5360013, 3176131, 3125919, 2257484, 2084637]⟩,
⟨50132,116393416327,9452234774,0,0,0,0,[164154103, 164154103, 164154103, 164154103, 164154103, 161821959, 161821959, 193196585, 161821959, 161821959, 142196171, 113545146, 161821959, 161821959, 161821959, 161821959, 113545146, 113545146, 113545146, 113545146, 80438697, 126978562, 133709571, 169884597, 185617972],[2334300, 2334300, 2334300, 2334300, 2334300, 2373121, 2373121, 1954853, 2373121, 2373121, 2725002, 3459030, 2373121, 2373121, 2373121, 2373121, 3459030, 3459030, 3459030, 3459030, 4961779, 3072048, 2911289, 2238911, 2046348]⟩,
⟨51867,110173758880,15732140808,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 120513943, 124997654, 167944976, 182393695],[3225248, 3225248, 3225248, 3225248, 3225248, 3094627, 3094627, 2789196, 3094627, 3094627, 3552017, 4150265, 3094627, 3094627, 3094627, 3094627, 4150265, 4150265, 4150265, 4150265, 5697975, 3252974, 3127488, 2271197, 2085275]⟩]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 115826139372430863 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 ![5000000000000,1490000000000,0,0] 115826139372430863 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 115826139372430863 ≤ 118200982643042275 := by decide +kernel
end p_9_9_8_0_0_v

namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,0,0,22797390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![207213029612,64271492239,0,478077804],
![0,0,9962950365,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186097,274703918733,0,1616711499],
![8389567403028,223262428361,76115602342,0],
![0,0,0,0],
![42580744814655,804111086247,34497395670,0],
![18052455836401,0,26203210361,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377390562,129525494510,26283627660,382135530]
  | some i => match i.val with
    | 1 => ![440467374900,125499998305,17858392777,406356056]
    | 3 => ![415725093819,126376597972,17858392777,432056320]
    | 4 => ![415725093819,126376596980,17858392777,432056320]
    | 5 => ![1106728539043,123651854426,18328924162,579052915]
    | 7 => ![1284456113683,123651854426,18328924162,579052915]
    | 9 => ![1126814280303,123666473653,18328924162,579052915]
    | 10 => ![1172989204863,123755933104,18708331762,568434259]
    | 12 => ![1008439804583,123651854426,20146215743,579049880]
    | 13 => ![1375986589303,123651854426,18328924162,579052915]
    | 15 => ![1108680468803,123651854426,18328924162,579052915]
    | 16 => ![1108949620583,123785519089,18328924162,579052915]
    | 17 => ![1197915374383,123651854426,18328924162,579052915]
    | 18 => ![975823111263,123669262058,21389701116,579130452]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125499218302,17857317065,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 130131271, 100095183, 100095183, 98064565, 89785933, 111599348, 111599348, 111599348, 111599348, 89785933, 89785933, 89785933, 89785933, 64796372, 126100166, 122531294, 166528777, 182896826],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2989835, 3955298, 3955298, 4041102, 4431350, 3526657, 3526657, 3526657, 3526657, 4431350, 4431350, 4431350, 4431350, 6212502, 3096632, 3196514, 2294771, 2079200]⟩,
⟨66736,125499218302,17857317065,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 126100166, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2989835, 4013343, 4013343, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,125499218302,17857317065,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2989835, 4013343, 4013343, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,123651074423,9940442772,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133784840, 122726252, 122726252, 117950936, 101767890, 134230418, 134230418, 134230418, 134230418, 101767890, 101767890, 101767890, 101767890, 71144576, 126100166, 123121552, 167760067, 183452980],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2909637, 3191058, 3191058, 3324705, 3884618, 2899856, 2899856, 2899856, 2899856, 3884618, 3884618, 3884618, 3884618, 5641794, 3096632, 3179995, 2274275, 2072486]⟩,
⟨49888,123651074423,7908689486,0,0,0,0,[123505358, 123505358, 123505358, 123505358, 123505358, 123422442, 123422442, 133784840, 123422442, 123422442, 126621422, 101767890, 144097596, 144097596, 144097596, 144097596, 101767890, 101767890, 101767890, 101767890, 73912401, 126100166, 123121552, 168296911, 183452980],[3169253, 3169253, 3169253, 3169253, 3169253, 3171574, 3171574, 2909637, 3171574, 3171574, 3082044, 3884618, 2683265, 2683265, 2683265, 2683265, 3884618, 3884618, 3884618, 3884618, 5421555, 3096632, 3179995, 2265339, 2072486]⟩,
⟨53272,123665693650,11101969790,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 133784840, 123841372, 123841372, 118930814, 101767890, 135345538, 135345538, 135345538, 135345538, 101767890, 101767890, 101767890, 101767890, 71457376, 126166605, 123121552, 167820738, 183452980],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2909637, 3159849, 3159849, 3297281, 3884618, 2875378, 2875378, 2875378, 2875378, 3884618, 3884618, 3884618, 3884618, 5616904, 3094773, 3179995, 2273265, 2072486]⟩,
⟨58946,123755153101,13502143712,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 121183470, 103132666, 137909103, 137909103, 137909103, 137909103, 103132666, 103132666, 103132666, 103132666, 72176477, 126573161, 123568967, 167960214, 183874544],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 3234236, 3826950, 2819106, 2819106, 2819106, 2819106, 3826950, 3826950, 3826950, 3826950, 5559685, 3083394, 3167473, 2270944, 2067397]⟩,
⟨51784,123651074423,8296226929,0,0,0,0,[96965310, 96965310, 96965310, 96965310, 96965310, 117269396, 117269396, 147051938, 117269396, 117269396, 113155888, 101767890, 128773562, 128773562, 128773562, 128773562, 101767891, 101767891, 101767891, 101767891, 69613882, 126100166, 125264939, 167463176, 183732037],[4087551, 4087551, 4087551, 4087551, 4087551, 3343780, 3343780, 2618981, 3343780, 3343780, 3472559, 3884618, 3021812, 3021812, 3021812, 3021812, 3884618, 3884618, 3884618, 3884618, 5766331, 3096632, 3120008, 2279217, 2069117]⟩,
⟨46746,123651074423,5873502825,0,0,0,0,[132306361, 132306361, 132306361, 132306361, 132306361, 123422441, 123422441, 133784840, 123422441, 123422441, 131086756, 101767890, 149179232, 149179232, 149179232, 149179232, 101767890, 101767890, 101767890, 101767890, 75337842, 126100166, 123121552, 168573388, 183452980],[2942090, 2942090, 2942090, 2942090, 2942090, 3171574, 3171574, 2909637, 3171574, 3171574, 2968861, 3884618, 2583570, 2583570, 2583570, 2583570, 3884618, 3884618, 3884618, 3884618, 5314139, 3096632, 3179995, 2260737, 2072486]⟩,
⟨49416,123651074423,7758926658,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133784840, 122834610, 122834610, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767890, 101767890, 101767890, 101767890, 71174971, 126100166, 123121552, 167765963, 183452980],[3700277, 3700277, 3700277, 3700277, 3700277, 3188026, 3188026, 2909637, 3188026, 3188026, 3322041, 3884618, 2897477, 2897477, 2897477, 2897477, 3884618, 3884618, 3884618, 3884618, 5639376, 3096632, 3179995, 2274177, 2072486]⟩,
⟨48940,123784739086,8454387479,0,0,0,0,[106629731, 106629731, 106629731, 106629731, 106629731, 122849564, 122849564, 133784840, 122849564, 122849564, 118059292, 101767890, 134353729, 134353729, 134353729, 134353729, 101767890, 101767890, 101767890, 101767890, 71179166, 126707617, 123121552, 167766776, 183452980],[3699377, 3699377, 3699377, 3699377, 3699377, 3187607, 3187607, 2909637, 3187607, 3187607, 3321673, 3884618, 2897149, 2897149, 2897149, 2897149, 3884618, 3884618, 3884618, 3884618, 5639042, 3079631, 3179995, 2274164, 2072486]⟩,
⟨54848,123651074423,10469285896,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767890, 101767890, 101767891, 72564664, 126100166, 123121552, 168035506, 183452980],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2909637, 3171574, 3171574, 3200203, 3884618, 2788730, 2788730, 2788730, 2788730, 3884618, 3884618, 3884618, 3884618, 5528796, 3096632, 3179995, 2269690, 2072486]⟩,
⟨50132,123668482055,7865481753,0,0,0,0,[93829092, 93829092, 93829092, 93829092, 93829092, 115458567, 115458567, 156129107, 115458567, 115458567, 111564676, 102146361, 126962732, 126962732, 126962732, 126962732, 102146361, 102146361, 102146361, 102146361, 69105929, 126179277, 126179277, 167364654, 183650495],[4227225, 4227225, 4227225, 4227225, 4227225, 3394459, 3394459, 2467883, 3394459, 3394459, 3527862, 3868626, 3072491, 3072491, 3072491, 3072491, 3868626, 3868626, 3868626, 3868626, 5812417, 3094418, 3094418, 2280857, 2070102]⟩,
⟨72374,129524714507,26282469223,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 134618342, 123253832, 153198245, 153198245, 153198245, 153198245, 123253832, 123253832, 123253832, 123253832, 76465209, 133892594, 132462964, 168792051, 184831881],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 1974054, 2736024, 2736024, 2891341, 3176293, 2516670, 2516670, 2516670, 2516670, 3176293, 3176293, 3176293, 3176293, 5236188, 2907271, 2938653, 2257097, 2055839]⟩]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 123420164519468715 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 ![5000000000000,1490000000000,0,0] 123420164519468715 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 123420164519468715 ≤ 125961983573665425 := by decide +kernel
end pk1_10_10_0_0_v

namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12014377366,0,0],
![1425895431312,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189031290708,3579024863,0,493373965],
![0,60849837130,10179120497,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2050439935632,497966347093,75615063365,1495586729],
![8389567403028,0,0,0],
![0,0,0,135133401],
![42580744814655,804111086247,60700606031,0],
![18052455836401,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322088264,113780299630,22603553516,461680930]
  | some i => match i.val with
    | 1 => ![440467374902,124239956609,18142761623,406356056]
    | 3 => ![415725093821,124239956609,18142761623,431393508]
    | 4 => ![415725093821,124239956609,18142761623,431393508]
    | 5 => ![757043947825,111480107307,18112754407,586553625]
    | 7 => ![990685570105,111480107307,18112754407,586553625]
    | 9 => ![742028721525,111530607570,18112754407,594489933]
    | 10 => ![828643949325,111601126142,18112754407,586553625]
    | 12 => ![663453288264,111480107307,18589748732,667799455]
    | 13 => ![1054245779505,111480107307,18112754407,586553625]
    | 15 => ![853301629185,111480107307,18112754407,586553625]
    | 16 => ![663453285825,111480107307,18112754407,667799455]
    | 17 => ![835221780465,111497047465,18112754407,586553625]
    | 18 => ![663453288264,111480107307,21010642028,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 126100166, 122531294, 166528777, 182896826],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 3834677, 4205533, 3346874, 3346874, 3346874, 3346874, 4205533, 4205533, 4205533, 4205533, 6212502, 3096632, 3196514, 2294771, 2079200]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098202, 58098202, 58098202, 58098202, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 126100166, 122531294, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 3885682, 4261330, 3385319, 3385319, 3385319, 3385319, 4261330, 4261330, 4261330, 4261330, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 126100166, 122531294, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 3885682, 4261330, 3385319, 3385319, 3385319, 3385319, 4261330, 4261330, 4261330, 4261330, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,111479327304,12640554368,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767890, 101767890, 101767890, 101767890, 68872021, 126100166, 122531294, 167319285, 182896826],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 3387222, 3884618, 2955656, 2955656, 2955656, 2955656, 3884618, 3884618, 3884618, 3884618, 5833639, 3096632, 3196514, 2281613, 2079200]⟩,
⟨49888,111479327304,10545675833,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 127115414, 101767891, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767891, 101767891, 72510617, 126100166, 122531294, 168025023, 182896826],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 3068218, 3884618, 2670925, 2670925, 2670925, 2670925, 3884618, 3884618, 3884618, 3884618, 5533097, 3096632, 3196514, 2269865, 2079200]⟩,
⟨53272,111529827567,13660366999,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359972, 120359972, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 126100166, 122531294, 167273930, 182896826],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 3409000, 3884618, 2973955, 2973955, 2973955, 2973955, 3884618, 3884618, 3884618, 3884618, 5854855, 3096632, 3196514, 2282368, 2079200]⟩,
⟨58946,111600346139,16192107561,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 126100167, 122531294, 167535560, 182896826],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 3289463, 3884618, 2868400, 2868400, 2868400, 2868400, 3884618, 3884618, 3884618, 3884618, 5733898, 3096632, 3196514, 2278012, 2079200]⟩,
⟨51784,111479327304,11012003001,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767890, 101767890, 101767890, 67414494, 126100166, 123094142, 167036585, 183378969],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3096632, 3180762, 2286318, 2073380]⟩,
⟨46746,111479327304,8497612676,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 130216219, 101767890, 148188544, 148188544, 148188544, 148188544, 101767890, 101767890, 101767891, 101767891, 73500467, 126100166, 122531294, 168217013, 182896826],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 2987970, 3884618, 2600061, 2600061, 2600061, 2600061, 3884618, 3884618, 3884618, 3884618, 5454333, 3096632, 3196514, 2266669, 2079200]⟩,
⟨49416,111479327304,10380710037,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767891, 101767891, 101767891, 70371080, 126100166, 122531294, 167610041, 182896826],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 3255796, 3884618, 2838350, 2838350, 2838350, 2838350, 3884618, 3884618, 3884618, 3884618, 5703342, 3096632, 3196514, 2276773, 2079200]⟩,
⟨48940,111479327304,11014048696,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 126100166, 122531294, 167036585, 182896826],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3096632, 3196514, 2286318, 2079200]⟩,
⟨54848,111496267462,13177112266,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 126100166, 122531294, 167555429, 182896826],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 3280482, 3884618, 2860384, 2860384, 2860384, 2860384, 3884618, 3884618, 3884618, 3884618, 5725747, 3096632, 3196514, 2277682, 2079200]⟩,
⟨50132,111479327304,10524038919,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767891, 101767891, 67414494, 126100166, 125948969, 167036585, 183378969],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2513951, 3379374, 3379374, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5965880, 3096632, 3100864, 2286318, 2073380]⟩,
⟨63174,113779519627,22602445679,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 164774907, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 130849246, 127792861, 167878936, 184076141],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2323966, 2960231, 2960231, 3134252, 3435434, 2729864, 2729864, 2729864, 2729864, 3435434, 3435434, 3435434, 3435434, 5593029, 2974075, 3049258, 2272297, 2064963]⟩]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 115449610616236674 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 ![5000000000000,1490000000000,0,0] 115449610616236674 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 115449610616236674 ≤ 117883589800371284 := by decide +kernel
end pk1_10_10_2_0_v

namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071147661835,3105037647,0,28689754],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11783321650,0,25625038],
![0,29695120610,8105930025,452256224],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2129916549766,321822743529,0,1762389397],
![7447650968460,1003212594111,71973232134,0],
![43629213805662,0,0,0],
![0,0,40003881750,0],
![18005194100537,0,25633457622,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377313740,131067596825,25988705936,382138203]
  | some i => match i.val with
    | 1 => ![440467389574,122797792400,18468232258,406356056]
    | 3 => ![415725016997,122797792400,18468232258,432056320]
    | 4 => ![415725016997,122797792400,18468232258,432056320]
    | 5 => ![1139398216637,120522522219,18438224869,647203924]
    | 7 => ![1311578218857,120381962459,18438224869,647203924]
    | 9 => ![1159483626837,120561436006,18438224869,647203924]
    | 10 => ![1205658551397,120650895457,18708331969,635790634]
    | 12 => ![1041109313740,120381962459,20251163379,647203924]
    | 13 => ![1375855835277,120381962459,18438224869,647203924]
    | 15 => ![1108680483477,120381962459,18438224869,647203924]
    | 16 => ![1103763911417,120453484259,18438224869,647203924]
    | 17 => ![1197915389057,120546816779,18438224869,647203924]
    | 18 => ![1007095713740,120381962459,20131597923,647203924]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481129, 98281421, 98281421, 98281421, 98281421, 95481129, 95481129, 95481129, 95481129, 60738826, 114243557, 116175691, 166063633, 182393695],[5983445, 5983445, 5983445, 5983445, 5983445, 4031939, 4031939, 2929032, 4031939, 4031939, 4609650, 4150265, 4031939, 4031939, 4031939, 4031939, 4150265, 4150265, 4150265, 4150265, 6641769, 3434757, 3374389, 2302514, 2085275]⟩,
⟨66736,122797012397,18467156546,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481129, 96907750, 96907750, 96907750, 96907750, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 116175691, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 4089983, 4089983, 2969806, 4089983, 4089983, 4681410, 4150265, 4089983, 4089983, 4089983, 4089983, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3374389, 2303758, 2085275]⟩,
⟨66736,122797012397,18467156546,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481129, 96907750, 96907750, 96907750, 96907750, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 116175691, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 4089983, 4089983, 2969806, 4089983, 4089983, 4681410, 4150265, 4089983, 4089983, 4089983, 4089983, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3374389, 2303758, 2085275]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 118676259, 116175691, 167393605, 182393695],[3597623, 3597623, 3597623, 3597623, 3597623, 3191058, 3191058, 2892124, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5949430, 3304406, 3374389, 2280375, 2085275]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481129, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 119559449, 116175691, 167913692, 182393695],[3096266, 3096266, 3096266, 3096266, 3096266, 3303787, 3303787, 2892124, 3303787, 3303787, 3372538, 4150265, 2942549, 2942549, 2942549, 2942549, 4150265, 4150265, 4150265, 4150265, 5710809, 3279688, 3374389, 2271718, 2085275]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841373, 134582654, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 118878469, 116175691, 167454275, 182393695],[3530500, 3530500, 3530500, 3530500, 3530500, 3159849, 3159849, 2892124, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5921049, 3298746, 3374389, 2279366, 2085275]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 119343333, 116494214, 167593751, 182693814],[3381303, 3381303, 3381303, 3381303, 3381303, 3088102, 3088102, 2848847, 3088102, 3088102, 3544897, 4109210, 3088102, 3088102, 3088102, 3088102, 4109210, 4109210, 4109210, 4109210, 5855806, 3285736, 3365475, 2277044, 2081651]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 147817977, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 117686740, 118313945, 167096713, 183310580],[3954816, 3954816, 3954816, 3954816, 3954816, 3343780, 3343780, 2606230, 3343780, 3343780, 3830571, 4150265, 3343780, 3343780, 3343780, 3343780, 4150265, 4150265, 4150265, 4150265, 6088308, 3332099, 3314546, 2285317, 2074205]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795, 132293795, 132293795, 132293795, 132293795, 118698348, 118698348, 134582654, 118698348, 118698348, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481128, 95481128, 95481128, 71278261, 119559449, 116175691, 168107849, 182393695],[2942366, 2942366, 2942366, 2942366, 2942366, 3303787, 3303787, 2892124, 3303787, 3303787, 3284776, 4150265, 2864216, 2864216, 2864216, 2864216, 4150265, 4150265, 4150265, 4150265, 5631157, 3279688, 3374389, 2268486, 2085275]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118698348, 118698348, 134582654, 118698348, 118698348, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481128, 95481128, 95481128, 67117425, 118367010, 116175691, 167300819, 182393695],[3700277, 3700277, 3700277, 3700277, 3700277, 3303787, 3303787, 2892124, 3303787, 3303787, 3709327, 4150265, 3238787, 3238787, 3238787, 3238787, 4150265, 4150265, 4150265, 4150265, 5992833, 3313061, 3374389, 2281920, 2085275]⟩,
⟨48940,120452704256,9147487432,0,0,0,0,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481128, 120747889, 120747889, 120747889, 120747889, 95481128, 95481128, 95481128, 95481128, 67040858, 118317513, 116175691, 167285968, 182393695],[3716707, 3716707, 3716707, 3716707, 3716707, 3246427, 3246427, 2892124, 3246427, 3246427, 3717664, 4150265, 3246427, 3246427, 3246427, 3246427, 4150265, 4150265, 4150265, 4150265, 5999780, 3314446, 3374389, 2282167, 2085275]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 119265379, 116175691, 167570362, 182393695],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2892124, 3171574, 3171574, 3558026, 4150265, 3100134, 3100134, 3100134, 3100134, 4150265, 4150265, 4150265, 4150265, 5866747, 3287918, 3374389, 2277433, 2085275]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 146945236, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 117344309, 118172948, 166993971, 183225546],[4093013, 4093013, 4093013, 4093013, 4093013, 3396630, 3396630, 2620757, 3396630, 3396630, 3900688, 4150265, 3396630, 3396630, 3396630, 3396630, 4150265, 4150265, 4150265, 4150265, 6136663, 3341683, 3318492, 2287028, 2075232]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 121786890, 125040426, 168326907, 184328750],[2789300, 2789300, 2789300, 2789300, 2789300, 2775837, 2775837, 2003665, 2775837, 2775837, 3185758, 3196781, 2775837, 2775837, 2775837, 2775837, 3196781, 3196781, 3196781, 3196781, 5541289, 3217348, 3126291, 2264840, 2061913]⟩]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 120825882730450433 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 ![5000000000000,1490000000000,0,0] 120825882730450433 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 120825882730450433 ≤ 123367701784647143 := by decide +kernel
end pk1_10_10_8_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace pk1_10_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,22797390],
![1103817139645,3899053712,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![787997368912,82356403084,1942519215,477366028],
![0,0,9142360306,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736213141981,484438955187,80499634300,523543875],
![8992943482884,0,0,989905874],
![41810948439615,0,0,0],
![0,567186220870,28610897839,0],
![18052455836401,232391640999,25703800481,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377390562,126115498016,26935777674,382135529]
  | some i => match i.val with
    | 1 => ![440467374900,121600944593,18738339375,406356056]
    | 3 => ![415725093819,121600944593,18738339375,432056320]
    | 4 => ![415725093819,121600944593,18738339375,432056320]
    | 5 => ![1106728539043,119728506154,18708332159,523063113]
    | 7 => ![1293550994003,119728506154,18708332159,523063113]
    | 9 => ![1126814280303,119767419941,18708332159,523063113]
    | 10 => ![1172989204863,119856879392,18708332159,523063113]
    | 12 => ![1010305790562,119728506154,20123648197,558956380]
    | 13 => ![1375533037103,119728506154,18708332159,523063113]
    | 15 => ![1108680468803,119728506154,18708332159,523063113]
    | 16 => ![1090948233083,119728506154,18708332159,523063113]
    | 17 => ![1197915374383,119752800714,18708332159,523063113]
    | 18 => ![1010305790562,119728506154,21744452645,558956380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 133850054, 130061845, 166528777, 182896826],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2875194, 3955298, 3955298, 3088289, 4142022, 2688839, 2688839, 2688839, 2688839, 4142022, 4142022, 4142022, 4142022, 5968274, 2908205, 2991359, 2294771, 2079200]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841801, 64841802, 64841801, 64841801, 64841801, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 3122071, 4180630, 2718992, 2718992, 2718992, 2718992, 4180630, 4180630, 4180630, 4180630, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 3122071, 4180630, 2718992, 2718992, 2718992, 2718992, 4180630, 4180630, 4180630, 4180630, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726252, 122726252, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168382, 107168382, 107168382, 73736308, 133850054, 130061845, 167760067, 182896826],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2848847, 3191058, 3191058, 2635258, 3680656, 2295671, 2295671, 2295671, 2295671, 3680656, 3680656, 3680656, 3680656, 5435567, 2908205, 2991359, 2274275, 2079200]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726252, 122726252, 136554239, 122726252, 122726252, 150733211, 107168382, 176846817, 176846817, 176846817, 176846817, 107168382, 107168382, 107168382, 107168382, 76645768, 133850054, 130061845, 168324383, 182896826],[3144779, 3144779, 3144779, 3144779, 3144779, 3191058, 3191058, 2848847, 3191058, 3191058, 2557703, 3680656, 2152241, 2152241, 2152241, 2152241, 3680656, 3680656, 3680656, 3680656, 5223703, 2908205, 2991359, 2264882, 2079200]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841372, 123841372, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 133850054, 130061845, 167820738, 182896826],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2848847, 3159849, 3159849, 2615443, 3680656, 2277109, 2277109, 2277109, 2277109, 3680656, 3680656, 3680656, 3680656, 5410677, 2908205, 2991359, 2273265, 2079200]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 133850054, 130061845, 167960214, 182896826],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 2577945, 3680656, 2234436, 2234436, 2234436, 2234436, 3680656, 3680656, 3680656, 3680656, 5353526, 2908205, 2991359, 2270944, 2079200]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 133850054, 131731205, 167468812, 183736702],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2622031, 3340880, 3340880, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5555054, 2908205, 2954715, 2279124, 2069061]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 150733211, 107168382, 170456466, 181398347, 181398347, 170456466, 107168382, 107168382, 107168382, 107168382, 77922510, 133850054, 130061845, 168572018, 182896826],[2943048, 2943048, 2943048, 2943048, 2943048, 3191058, 3191058, 2848847, 3191058, 3191058, 2557703, 3680656, 2229391, 2097291, 2097291, 2229391, 3680656, 3680656, 3680656, 3680656, 5135423, 2908205, 2991359, 2260760, 2079200]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168382, 107168383, 107168383, 73766703, 133850054, 130061845, 167765963, 182896826],[3700277, 3700277, 3700277, 3700277, 3700277, 3191058, 3191058, 2848847, 3191058, 3191058, 2633168, 3680656, 2293867, 2293867, 2293867, 2293867, 3680656, 3680656, 3680656, 3680656, 5433148, 2908205, 2991359, 2274177, 2079200]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 133850054, 130061845, 167712401, 182896826],[3759535, 3759535, 3759535, 3759535, 3759535, 3215578, 3215578, 2848847, 3215578, 3215578, 2652156, 3680656, 2310255, 2310255, 2310255, 2310255, 3680656, 3680656, 3680656, 3680656, 5455122, 2908205, 2991359, 2275069, 2079200]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 133850054, 130061845, 168035506, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2848847, 3171574, 3171574, 2557703, 3680656, 2216343, 2216343, 2216343, 2216343, 3680656, 3680656, 3680656, 3680656, 5326685, 2908205, 2991359, 2269690, 2079200]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 133850054, 133642531, 167468812, 183736702],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2424791, 3340880, 3340880, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5555054, 2908205, 2912761, 2279124, 2069061]⟩,
⟨72374,126114718013,26934619237,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 162952050, 123345315, 185442545, 185442545, 185442545, 170456466, 123345315, 123345315, 123345315, 123345315, 79056941, 141642482, 139724888, 168792051, 184831881],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 1974054, 2736024, 2736024, 2354309, 3173732, 2048466, 2048466, 2048466, 2229391, 3173732, 3173732, 3173732, 3173732, 5056984, 2737156, 2779249, 2257097, 2055839]⟩]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 125369353745408700 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 ![5000000000000,1490000000000,0,0] 125369353745408700 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 125369353745408700 ≤ 127911172799605410 := by decide +kernel
end pk1_10_2_0_0_v

namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,0,0,45524540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698615539782,14642526002,10092983437,0],
![0,60780187616,0,479192076],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,260679731772,0,548809443],
![8389567403028,237455187888,76633946152,1038857777],
![0,0,0,0],
![42580744814655,570780338400,35001353762,0],
![18052455836401,233330747847,25699252270,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377390562,133520991889,25519502631,382138364]
  | some i => match i.val with
    | 1 => ![440467374900,128372963888,17210015895,406356056]
    | 3 => ![415725093819,129249562562,17210015895,432056320]
    | 4 => ![415725093819,129249562562,17210015895,432056320]
    | 5 => ![1118581480223,112332060482,17180008679,598263884]
    | 7 => ![1263111020183,112332060482,17180008679,598263884]
    | 9 => ![1135073896243,112359905515,17180008679,598263884]
    | 10 => ![1172989204863,112514522647,17180008679,598263884]
    | 12 => ![1045070190562,112332060482,18014116979,598261484]
    | 13 => ![1377360488303,112332060482,17180008679,598263884]
    | 15 => ![1108680468803,112332060482,17180008679,598263884]
    | 16 => ![1163461298063,112433951697,17180008679,598263884]
    | 17 => ![1197915374383,112349444625,17180008679,598263884]
    | 18 => ![1067604199303,112565658240,19311410301,538603692]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 126100166, 122531294, 166528777, 182896826],[5983445, 5983445, 5983445, 5983445, 5983445, 4747855, 4747855, 4253358, 4747855, 4747855, 4182522, 4588260, 2964778, 2964778, 2964778, 2964778, 4588260, 4588260, 4588260, 4588260, 6212502, 3096632, 3196514, 2294771, 2079200]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100167, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,128372183885,17208940183,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 126100166, 122531294, 167795870, 182896826],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3132902, 3498839, 3498839, 3402190, 4039485, 2409518, 2409518, 2409518, 2409518, 4039485, 4039485, 4039485, 4039485, 5627106, 3096632, 3196514, 2273679, 2079200]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 126100166, 122531294, 168232436, 182896826],[3226695, 3226695, 3226695, 3226695, 3226695, 3498839, 3498839, 3116267, 3498839, 3498839, 3204856, 4039485, 2246852, 2246852, 2246852, 2246852, 4039485, 4039485, 4039485, 4039485, 5448006, 3096632, 3196514, 2266412, 2079200]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 126100166, 122531294, 167845687, 182896826],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3116267, 3460083, 3460083, 3379672, 4039485, 2390956, 2390956, 2390956, 2390956, 4039485, 4039485, 4039485, 4039485, 5606669, 3096632, 3196514, 2272850, 2079200]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 126100166, 122531294, 167960214, 182896826],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3116267, 3377111, 3377111, 3327904, 4039485, 2348283, 2348283, 2348283, 2348283, 4039485, 4039485, 4039485, 4039485, 5559685, 3096632, 3196514, 2270944, 2079200]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 126100166, 123514912, 167573821, 183823613],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 3526770, 4039485, 2492253, 2492253, 2492253, 2492253, 4039485, 4039485, 4039485, 4039485, 5718201, 3096632, 3168986, 2277376, 2068012]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102845, 98102844, 75359236, 126100166, 122531294, 168577538, 182896826],[3116267, 3116267, 3116267, 3116267, 3116267, 3498839, 3498839, 3116267, 3498839, 3498839, 3048864, 4039485, 2148795, 2148795, 2148795, 2148795, 4039485, 4039485, 4039485, 4039485, 5312660, 3096632, 3196514, 2260668, 2079200]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 126100166, 122531294, 167765963, 182896826],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3153705, 3522105, 3522105, 3418916, 4039485, 2420661, 2420661, 2420661, 2420661, 4039485, 4039485, 4039485, 4039485, 5639376, 3096632, 3196514, 2274177, 2079200]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 126100166, 122531294, 167931434, 182896826],[3517207, 3517207, 3517207, 3517207, 3517207, 3395141, 3395141, 3116267, 3395141, 3395141, 3340913, 4039485, 2359006, 2359006, 2359006, 2359006, 4039485, 4039485, 4039485, 4039485, 5571491, 3096632, 3196514, 2271423, 2079200]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 126100166, 122531294, 168035506, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3116267, 3474643, 3474643, 3293871, 4039485, 2320228, 2320228, 2320228, 2320228, 4039485, 4039485, 4039485, 4039485, 5528796, 3096632, 3196514, 2269690, 2079200]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 127161771, 125045094, 167641888, 183879948],[3847167, 3847167, 3847167, 3847167, 3847167, 3618630, 3618630, 3240011, 3618630, 3618630, 3488563, 3824880, 2466892, 2466892, 2466892, 2466892, 3824880, 3824880, 3824880, 3824880, 5690277, 3066921, 3126160, 2276243, 2067331]⟩,
⟨72374,133520211886,25518344194,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 133892594, 132326469, 168792051, 184831881],[2789300, 2789300, 2789300, 2789300, 2789300, 2889586, 2889586, 2577171, 2889586, 2889586, 2964806, 3262053, 2090825, 2090825, 2090825, 2090825, 3262053, 3262053, 3262053, 3262053, 5236188, 2907271, 2941649, 2257097, 2055839]⟩]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 121551513224329577 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 ![5000000000000,1490000000000,0,0] 121551513224329577 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 121551513224329577 ≤ 124093332278526287 := by decide +kernel
end pk1_14_10_0_0_v

namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849537946291,0,0,17114580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22601330922,32995727528,8940841353,544129152],
![0,19166699386,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,306029613019,72528089832,1698357830],
![7447650968461,788628222701,0,0],
![43629213805662,0,0,0],
![0,0,40084121514,0],
![18005194100537,230990422035,26017242947,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322022556,116460771943,22087021752,461681214]
  | some i => match i.val with
    | 1 => ![440467389573,131011975903,16614438143,406356056]
    | 3 => ![415725016996,131011975903,16614438143,431393508]
    | 4 => ![415725016996,131011975903,16614438143,431393508]
    | 5 => ![757043962496,112236837597,16584430754,642179228]
    | 7 => ![980922294316,112190095337,16584430754,642179228]
    | 9 => ![777857373636,112272973414,16584430754,642179228]
    | 10 => ![828643963996,112323433471,16584430754,642179228]
    | 12 => ![699715626536,112190095337,16976091854,642179228]
    | 13 => ![1017902358436,112190095337,16584430754,642179228]
    | 15 => ![823028193216,112190095337,16584430754,642179228]
    | 16 => ![681940353016,112406282366,16584430754,649210747]
    | 17 => ![835221464076,112248959245,16584430754,642179228]
    | 18 => ![686719211439,112190095337,19738516369,644405746]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 114243557, 115628492, 166063633, 182393695],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3434757, 3389704, 2302514, 2085275]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 115628492, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3389704, 2303758, 2085275]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 115628492, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3389704, 2303758, 2085275]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 116878265, 115628492, 166854141, 182393695],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 5027726, 4328855, 3576878, 3576878, 3576878, 3576878, 4328855, 4328855, 4328855, 4328855, 6210644, 3354726, 3389704, 2289355, 2085275]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 118996312, 115628492, 167530388, 182393695],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 4400245, 4328855, 3119265, 3119265, 3119265, 3119265, 4328855, 4328855, 4328855, 4328855, 5885446, 3295448, 3389704, 2278099, 2085275]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816083, 111561611, 111561611, 111561611, 111561611, 91816083, 91816083, 91816083, 91816083, 65138611, 117087803, 115628492, 166917010, 182393695],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 4958404, 4328855, 3527968, 3527968, 3527968, 3527968, 4328855, 4328855, 4328855, 4328855, 6177382, 3348862, 3389704, 2288309, 2085275]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 117599094, 115628492, 167070416, 182393695],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 4811109, 4328855, 3408624, 3408624, 3408624, 3408624, 4328855, 4328855, 4328855, 4328855, 6100610, 3334552, 3389704, 2285755, 2085275]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816083, 91816083, 91816083, 63921676, 116301114, 116090356, 166680975, 182828874],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 5221108, 4328855, 3711595, 3711595, 3711595, 3711595, 4328855, 4328855, 4328855, 4328855, 6302263, 3370879, 3376778, 2292238, 2080021]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714414, 121051310, 106714414, 106714414, 92206133, 91816082, 127791839, 127791839, 127791839, 127791839, 91816082, 91816082, 91816082, 91816082, 68876932, 118996312, 115628492, 167642090, 182393695],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 4309163, 4328855, 3049287, 3049287, 3049287, 3049287, 4328855, 4328855, 4328855, 4328855, 5833194, 3295448, 3389704, 2276239, 2085275]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375, 101608375, 101608375, 101608375, 101608375, 106714414, 106714414, 121051310, 106714414, 106714414, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816083, 91816082, 91816082, 91816082, 65842076, 117542559, 115628492, 167053453, 182393695],[3891358, 3891358, 3891358, 3891358, 3891358, 3696434, 3696434, 3237935, 3696434, 3696434, 4827396, 4328855, 3421821, 3421821, 3421821, 3421821, 4328855, 4328855, 4328855, 4328855, 6108544, 3336135, 3389704, 2286038, 2085275]⟩,
⟨48940,112405502363,10821394080,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816083, 91816083, 91816083, 63644853, 116122161, 115628492, 166627283, 182393695],[4738760, 4738760, 4738760, 4738760, 4738760, 3809392, 3809392, 3409307, 3809392, 3809392, 5281068, 4328855, 3753365, 3753365, 3753365, 3753365, 4328855, 4328855, 4328855, 4328855, 6330670, 3375887, 3389704, 2293132, 2085275]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 115628492, 167090284, 182393695],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 4792032, 4328855, 3394974, 3394974, 3394974, 3394974, 4328855, 4328855, 4328855, 4328855, 6091316, 3332699, 3389704, 2285424, 2085275]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 116170270, 119348287, 166641717, 182934003],[4703687, 4703687, 4703687, 4703687, 4703687, 3795739, 3795739, 3397930, 3795739, 3795739, 5264949, 4328855, 3742136, 3742136, 3742136, 3742136, 4328855, 4328855, 4328855, 4328855, 6323033, 3374541, 3285598, 2292891, 2078752]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 118743542, 122083210, 167413792, 183573010],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 4495317, 3679570, 3192308, 3192308, 3192308, 3192308, 3679570, 3679570, 3679570, 3679570, 5939986, 3302523, 3209055, 2280039, 2071037]⟩]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 110779111349600198 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 ![5000000000000,1490000000000,0,0] 110779111349600198 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 110779111349600198 ≤ 113213090533734808 := by decide +kernel
end pk1_14_10_10_0_v

namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228687835844,0,0,39953221],
![0,0,0,2896742],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![960615374436,84951714900,0,0],
![0,0,8163971378,500328512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272304145073,254980500124,0,1470278747],
![8389567403028,243252238615,77698647788,0],
![42580744814655,0,0,71426783],
![0,804111086247,60700606031,0],
![18052455836401,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377390563,109579811756,30098170376,382137906]
  | some i => match i.val with
    | 1 => ![440467374901,124543194252,18074326317,406356056]
    | 3 => ![415725093820,125419792928,18074326317,432056320]
    | 4 => ![415725093820,125419792928,18074326317,432056320]
    | 5 => ![1071753374284,102705240120,18044319103,625763715]
    | 7 => ![1233910535004,102705240120,18044319103,625763715]
    | 9 => ![1068516269604,102829820703,18044319103,625763715]
    | 10 => ![1172989204864,103116220754,18070936825,625763715]
    | 12 => ![998335390563,102705240120,18793613860,604785043]
    | 13 => ![1376326918984,102705240120,18044319103,625763715]
    | 15 => ![1108680468804,102705240120,18044319103,625763715]
    | 16 => ![1122453226924,103319961528,18044319103,625763715]
    | 17 => ![1197915374384,102783017966,18044319103,625763715]
    | 18 => ![1137818590563,103459591617,22137769700,511192131]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5983445, 5983445, 5983445, 5983445, 5983445, 5305243, 5305243, 5762733, 5305243, 5305243, 4313204, 4729326, 2509926, 2509926, 2509926, 2509926, 4729326, 4729326, 4729326, 4729326, 6212502, 3096632, 3196514, 2294771, 2079200]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 4374145, 4795028, 2543427, 2543427, 2543427, 2543427, 4795028, 4795028, 4795028, 4795028, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 126100166, 122531294, 167654421, 182896826],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4059436, 3776869, 3776869, 3571601, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5685135, 3096632, 3196514, 2276034, 2079200]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 126100166, 122531294, 168144233, 182896826],[3305275, 3305275, 3305275, 3305275, 3305275, 3776869, 3776869, 3589032, 3776869, 3776869, 3317257, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5484191, 3096632, 3196514, 2267881, 2079200]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515182, 105515182, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 126100166, 122531294, 167644643, 182896826],[3843461, 3843461, 3843461, 3843461, 3843461, 3738113, 3738113, 4069705, 3738113, 3738113, 3577090, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5689147, 3096632, 3196514, 2276197, 2079200]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 126100166, 122531294, 167960214, 182896826],[3485367, 3485367, 3485367, 3485367, 3485367, 3649016, 3649016, 3747991, 3649016, 3649016, 3400437, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5559685, 3096632, 3196514, 2270944, 2079200]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 126100166, 123415251, 167432654, 183706776],[4128605, 4128605, 4128605, 4128605, 4128605, 3967491, 3967491, 4313571, 3967491, 3967491, 3696084, 4129351, 2139001, 2139001, 2139001, 2139001, 4129351, 4129351, 4129351, 4129351, 5780608, 3096632, 3171775, 2279725, 2069422]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 125164877, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75343142, 126100166, 122531294, 168574416, 182896826],[2955237, 2955237, 2955237, 2955237, 2955237, 3776869, 3776869, 3253461, 3776869, 3776869, 3122808, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5313773, 3096632, 3196514, 2260720, 2079200]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 126100166, 122531294, 167765963, 182896826],[3700277, 3700277, 3700277, 3700277, 3700277, 3776869, 3776869, 3942292, 3776869, 3776869, 3508990, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5639376, 3096632, 3196514, 2274177, 2079200]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71389460, 126100166, 122531294, 167807565, 182896826],[3654250, 3654250, 3654250, 3654250, 3654250, 3585633, 3585633, 3898601, 3585633, 3585633, 3485637, 4204814, 2149422, 2149422, 2149422, 2149422, 4204814, 4204814, 4204814, 4204814, 5622308, 3096632, 3196514, 2273485, 2079200]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 126100166, 122531294, 168035506, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3682952, 3752673, 3752673, 3366404, 4204815, 2149422, 2149422, 2149422, 2149422, 4204815, 4204815, 4204815, 4204815, 5528796, 3096632, 3196514, 2269690, 2079200]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 129239653, 127358831, 167853977, 184055484],[3602902, 3602902, 3602902, 3602902, 3602902, 3542195, 3542195, 3849857, 3542195, 3542195, 3459585, 3792684, 2002026, 2002026, 2002026, 2002026, 3792684, 3792684, 3792684, 3792684, 5603268, 3009407, 3061406, 2272712, 2065212]⟩,
⟨72374,109579031753,30097011939,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 214550172, 214550172, 214550172, 202924354, 117816680, 117816680, 117816680, 117816680, 76465209, 133892594, 136706607, 168792051, 184831881],[2789300, 2789300, 2789300, 2789300, 2789300, 2851941, 2851941, 3102074, 2851941, 2851941, 3024434, 3328463, 1741713, 1741713, 1741713, 1837411, 3328463, 3328463, 3328463, 3328463, 5236188, 2907271, 2845502, 2257097, 2055839]⟩]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 120162720484390995 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 ![5000000000000,1490000000000,0,0] 120162720484390995 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 120162720484390995 ≤ 122704539538587705 := by decide +kernel
end pk1_14_14_0_0_v

namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![479568619278,0,0,39880351],
![0,0,0,4692001],
![0,591369301,0,0],
![0,0,0,0],
![0,0,0,0],
![352407561870,60646572182,6316755940,579931773],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,304760518472,0,565135309],
![7447650968460,1021414212334,73005364978,1069962128],
![43629213805662,0,0,0],
![0,0,66688790951,0],
![18005194100537,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322022558,105320188000,24233832018,461681214]
  | some i => match i.val with
    | 1 => ![440467389575,124102328070,18173821920,406356056]
    | 3 => ![415725016998,124102328070,18173821920,431393508]
    | 4 => ![415725016998,124102328070,18173821920,431393508]
    | 5 => ![757043962498,102588107716,18143814531,632675038]
    | 7 => ![1016034848978,102588107716,18143814531,632675038]
    | 9 => ![774835126898,102616351356,18143814531,632675038]
    | 10 => ![828643963998,102666642281,18170432427,632675038]
    | 12 => ![714514339598,102588107716,18143814531,632675038]
    | 13 => ![1061357956158,102588107716,18143814531,632675038]
    | 15 => ![858971708478,102588107716,18143814531,632675038]
    | 16 => ![672098601338,104500102725,18143814531,659106394]
    | 17 => ![835221464078,102597581958,18143814531,632675038]
    | 18 => ![704846411441,102588107716,18670877931,632671803]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 114935772, 166063633, 182393695],[6594058, 6594058, 6594058, 6594058, 6594058, 5040220, 5040220, 5478943, 5040220, 5040220, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3434757, 3410699, 2302514, 2085275]⟩,
⟨66736,124101548067,18172746208,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 114935772, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 5179379, 5179379, 5626750, 5179379, 5179379, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3443414, 3410699, 2303758, 2085275]⟩,
⟨66736,124101548067,18172746208,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 114935772, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 5179379, 5179379, 5626750, 5179379, 5179379, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3443414, 3410699, 2303758, 2085275]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 116878265, 114935772, 166854141, 182393695],[4245750, 4245750, 4245750, 4245750, 4245750, 3934532, 3934532, 4277224, 3934532, 3934532, 5163205, 4522211, 3009143, 3009143, 3009143, 3009143, 4522211, 4522211, 4522211, 4522211, 6210644, 3354726, 3410699, 2289355, 2085275]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 118283416, 114935772, 167636449, 182393695],[3115211, 3115211, 3115211, 3115211, 3115211, 3934532, 3934532, 3502914, 3629337, 3629337, 4412684, 4522211, 2564613, 2564613, 2564613, 2564613, 4522211, 4522211, 4522211, 4522211, 5835833, 3315400, 3410699, 2276333, 2085275]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986220, 130698786, 130698786, 130698786, 130698786, 87986220, 87986220, 87986220, 87986220, 65091544, 117057377, 114935772, 166907881, 182393695],[4142766, 4142766, 4142766, 4142766, 4142766, 3873383, 3873383, 4209790, 3873383, 3873383, 5103191, 4522211, 2977378, 2977378, 2977378, 2977378, 4522211, 4522211, 4522211, 4522211, 6182212, 3349713, 3410699, 2288461, 2085275]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 117599094, 114935772, 167070416, 182393695],[3862064, 3862064, 3862064, 3862064, 3862064, 3788877, 3788877, 4034783, 3706992, 3706992, 4927593, 4522211, 2881303, 2881303, 2881303, 2881303, 4522211, 4522211, 4522211, 4522211, 6100610, 3334552, 3410699, 2285755, 2085275]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 116450100, 114935772, 166725676, 182393695],[4510833, 4510833, 4510833, 4510833, 4510833, 4080708, 4080708, 4438423, 4080708, 4080708, 5306668, 4522211, 3105249, 3105249, 3105249, 3105249, 4522211, 4522211, 4522211, 4522211, 6278612, 3366709, 3410699, 2291494, 2085275]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 118283416, 114935772, 167773352, 182393695],[2970068, 2970068, 2970068, 2970068, 2970068, 3934532, 3934532, 3388118, 3629337, 3629337, 4301053, 4522211, 2503246, 2503246, 2503246, 2503246, 4522211, 4522211, 4522211, 4522211, 5771792, 3315400, 3410699, 2274054, 2085275]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839, 106045839, 106045839, 106045839, 106045839, 100586638, 100586638, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 117904418, 114935772, 167162024, 182393695],[3719670, 3719670, 3719670, 3719670, 3719670, 3934532, 3934532, 3938574, 3629337, 3629337, 4839634, 4522211, 2827154, 2827154, 2827154, 2827154, 4522211, 4522211, 4522211, 4522211, 6057757, 3326007, 3410699, 2284230, 2085275]⟩,
⟨48940,103096387827,12757792461,0,0,0,0,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 116023082, 114935772, 166597555, 182393695],[4810991, 4810991, 4810991, 4810991, 4810991, 4234896, 4234896, 4603727, 4234896, 4234896, 5464186, 4522211, 3201808, 3201808, 3201808, 3201808, 4522211, 4522211, 4522211, 4522211, 6346398, 3378660, 3410699, 2293626, 2085275]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 117665314, 114935772, 167090284, 182393695],[3827750, 3827750, 3827750, 3827750, 3827750, 3914020, 3914020, 4013916, 3688397, 3688397, 4908516, 4522211, 2869559, 2869559, 2869559, 2869559, 4522211, 4522211, 4522211, 4522211, 6091316, 3332699, 3410699, 2285424, 2085275]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 116352768, 115557309, 166696473, 182979321],[4571093, 4571093, 4571093, 4571093, 4571093, 4113938, 4113938, 4475068, 4113938, 4113938, 5339280, 4522211, 3127258, 3127258, 3127258, 3127258, 4522211, 4522211, 4522211, 4522211, 6294063, 3369433, 3391696, 2291980, 2078205]⟩,
⟨63174,105319407997,24232724181,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 101235231, 144322241, 144322241, 144322241, 144322241, 101235231, 101235231, 101235231, 101235231, 67699885, 118743542, 122083210, 167413792, 183573010],[3369903, 3369903, 3369903, 3369903, 3369903, 3388899, 3388899, 3695249, 3388899, 3388899, 4597896, 3907126, 2678334, 2678334, 2678334, 2678334, 3907126, 3907126, 3907126, 3907126, 5939986, 3302523, 3209055, 2280039, 2071037]⟩]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 109431093856846807 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 ![5000000000000,1490000000000,0,0] 109431093856846807 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 109431093856846807 ≤ 111865073040981417 := by decide +kernel
end pk1_14_14_10_0_v

namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10538504121,16428580186,0,228069628],
![0,0,0,0],
![0,0,0,0],
![570362486472,36905229931,0,0],
![0,19900224072,1119580817,616858182],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,1325772048153,77305661204,1424032601],
![7447650968460,0,0,0],
![722099248440,0,0,0],
![42907114557223,0,65196577728,0],
![18005194100537,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377313739,104611552414,31048332761,382138165]
  | some i => match i.val with
    | 1 => ![440467389573,113516232823,20562914039,406356056]
    | 3 => ![415725016996,113750632414,20562914039,433304964]
    | 4 => ![415725016996,113750632414,20562914039,433304964]
    | 5 => ![1071753388956,90994697664,20532906651,583438294]
    | 7 => ![1243326889256,90994697664,20532906651,583438294]
    | 9 => ![1001534238716,90994697664,20532906651,583438294]
    | 10 => ![1172989219536,91514399850,20638520079,577978717]
    | 12 => ![985286913739,91520424577,21890229949,572882704]
    | 13 => ![1373351366376,90994697664,20532906651,583438294]
    | 15 => ![1108680483476,90994697664,20532906651,583438294]
    | 16 => ![1004379368356,92237423097,20532906651,583438294]
    | 17 => ![1197915389056,91823254502,20532906651,583438294]
    | 18 => ![1232252913739,92480070097,23425842621,537843787]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113515452820,20561838327,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 114243557, 116695457, 166063633, 182393695],[5983445, 5983445, 5983445, 5983445, 5983445, 5355878, 5355878, 7599007, 5277729, 5277729, 6453795, 5294408, 2842581, 2842581, 2842581, 2842581, 5294408, 5294408, 5294408, 5294408, 6641769, 3434757, 3359843, 2302514, 2085275]⟩,
⟨66736,113515452820,20561838327,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 116695457, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3359843, 2303758, 2085275]⟩,
⟨66736,113515452820,20561838327,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 116695457, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 5566354, 5566354, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3359843, 2303758, 2085275]⟩,
⟨53888,90993917661,17184921875,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 100406547, 100406547, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 117995249, 116695457, 167189277, 182393695],[3830309, 3830309, 3830309, 3830309, 3830309, 3942142, 3942142, 4913363, 3387602, 3387602, 4950696, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6045009, 3323465, 3359843, 2283777, 2085275]⟩,
⟨49888,90993917661,14983801686,0,0,0,0,[108744431, 108744431, 108744431, 108744431, 108744431, 100406547, 100406547, 94134004, 134045855, 134045855, 88995386, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69214332, 119722558, 116695457, 167707532, 182393695],[3625880, 3625880, 3625880, 3625880, 3625880, 3942142, 3942142, 4211831, 2903907, 2903907, 4471262, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5802582, 3275123, 3359843, 2275150, 2085275]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 117288320, 116695457, 166977173, 182393695],[4115609, 4115609, 4115609, 4115609, 4115609, 3942142, 3942142, 5269641, 3644916, 3644916, 5185418, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6145551, 3343250, 3359843, 2287307, 2085275]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78169359, 146831634, 146831634, 146831634, 146831634, 78169359, 78169359, 78169359, 78169359, 68118931, 119014435, 116788612, 167495070, 182481468],[3485367, 3485367, 3485367, 3485367, 3485367, 3790980, 3790980, 4478431, 3084706, 3084706, 4657085, 5118355, 2623251, 2623251, 2623251, 2623251, 5118355, 5118355, 5118355, 5118355, 5901967, 3294941, 3357235, 2278686, 2084215]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 82768741, 155471013, 155471013, 155471013, 155471013, 82768741, 82768741, 82768741, 82768741, 65195766, 117124751, 118296429, 166928096, 183171024],[4181621, 4181621, 4181621, 4181621, 4181621, 3790001, 3790001, 5353982, 3705284, 3705284, 5240224, 4823259, 2478838, 2478838, 2478838, 2478838, 4823259, 4823259, 4823259, 4823259, 6171517, 3347828, 3315036, 2288124, 2075890]⟩,
⟨46746,90993917661,12914067005,0,0,0,0,[108744431, 108744431, 108744431, 108744431, 108744431, 100406547, 100406547, 103895605, 138733145, 138733145, 95338665, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71239257, 120094354, 116695457, 168100284, 182393695],[3625880, 3625880, 3625880, 3625880, 3625880, 3942142, 3942142, 3794712, 2801018, 2801018, 4156285, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5634260, 3264717, 3359843, 2268612, 2085275]⟩,
⟨49416,90993917661,14793248844,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 100406547, 100406547, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 118367010, 116695457, 167300819, 182393695],[3700277, 3700277, 3700277, 3700277, 3700277, 3942142, 3942142, 4748551, 3277117, 3277117, 4843598, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5992833, 3313061, 3359843, 2281920, 2085275]⟩,
⟨48940,92236643094,15016739006,0,0,0,0,[96574877, 96574877, 96574877, 96574877, 96574877, 107374248, 107374248, 76194987, 108500879, 108500879, 77338263, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65493100, 117316963, 116695457, 166985767, 182393695],[4104049, 4104049, 4104049, 4104049, 4104049, 3673501, 3673501, 5254872, 3634345, 3634345, 5175821, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6141004, 3342448, 3359843, 2287164, 2085275]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68507118, 119265379, 116695457, 167570362, 182393695],[3402140, 3402140, 3402140, 3402140, 3402140, 3740797, 3740797, 4383954, 3010473, 3010473, 4584792, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5866747, 3287918, 3359843, 2277433, 2085275]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88292530, 165846779, 165846779, 165846779, 165846779, 88292530, 88292530, 88292530, 88292530, 69041869, 119611069, 120107293, 167674081, 183788439],[3309736, 3309736, 3309736, 3309736, 3309736, 3634075, 3634075, 4253805, 2929895, 2929895, 4498538, 4506747, 2306124, 2306124, 2306124, 2306124, 4506747, 4506747, 4506747, 4506747, 5818229, 3278243, 3264355, 2275707, 2068436]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115591104, 202924354, 216942228, 216942228, 216942228, 115591104, 115591104, 115591104, 115591104, 72407663, 121786890, 129056590, 168326907, 184328750],[2789300, 2789300, 2789300, 2789300, 2789300, 2581987, 2581987, 3598641, 2470582, 2470582, 4001626, 3390750, 1837411, 1722023, 1722023, 1722023, 3390750, 3390750, 3390750, 3390750, 5541289, 3217348, 3013890, 2264840, 2061913]⟩]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 116221520463920936 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 ![5000000000000,1490000000000,0,0] 116221520463920936 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 116221520463920936 ≤ 118763339518117646 := by decide +kernel
end pk1_14_14_12_0_v

namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228687835844,0,0,39953221],
![0,0,0,2896742],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![399529043004,39418120630,6416251542,554055910],
![0,21702688450,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,303540012504,71942010641,561438250],
![7447650968461,216793761192,0,1110616290],
![324884558438,0,0,0],
![43304329247225,805840957110,42119859910,0],
![18005194100537,0,25632285378,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377313739,121992892730,27724211651,382138163]
  | some i => match i.val with
    | 1 => ![440467389573,124543194252,18074326317,406356056]
    | 3 => ![415725016996,124543194252,18074326317,432056320]
    | 4 => ![415725016996,124543194252,18074326317,432056320]
    | 5 => ![1071753388956,102705240120,18044318929,660272875]
    | 7 => ![1233910549676,102705240120,18044318929,660272875]
    | 9 => ![1068516284276,102829820703,18044318929,660272875]
    | 10 => ![1172989219536,103116220754,18070936825,660272875]
    | 12 => ![998335313739,102705240120,19757733531,660270055]
    | 13 => ![1376326933656,102705240120,18044318929,660272875]
    | 15 => ![1108680483476,102705240120,18044318929,660272875]
    | 16 => ![1122453241596,103319961528,18044318929,660272875]
    | 17 => ![1197915389056,102783017966,18044318929,660272875]
    | 18 => ![1133514618316,103627883527,22857549195,566067809]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 113681816, 166063633, 182393695],[5983445, 5983445, 5983445, 5983445, 5983445, 5305243, 5305243, 5762733, 5305243, 5305243, 6216917, 5101118, 3652991, 3652991, 3652991, 3652991, 5101118, 5101118, 5101118, 5101118, 6641769, 3434757, 3454280, 2302514, 2085275]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994463, 113681816, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3443414, 3454280, 2303758, 2085275]⟩,
⟨66736,124542414249,18073250605,128310011,3034785,94698049,4183354,[64841801, 64841801, 64841801, 64841802, 64841801, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 113681816, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3443414, 3454280, 2303758, 2085275]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986221, 87986220, 66542346, 116992937, 113681816, 167189277, 182393695],[3830309, 3830309, 3830309, 3830309, 3830309, 3776869, 3776869, 4059436, 3776869, 3776869, 4813467, 4522211, 2811045, 2811045, 2811045, 2811045, 4522211, 4522211, 4522211, 4522211, 6045009, 3351517, 3454280, 2283777, 2085275]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 90844330, 87986221, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 116992937, 113681816, 167679089, 182393695],[3305275, 3305275, 3305275, 3305275, 3305275, 3776869, 3776869, 3589032, 3776869, 3776869, 4377915, 4522211, 2545500, 2545500, 2545500, 2545500, 4522211, 4522211, 4522211, 4522211, 5815886, 3351517, 3454280, 2275623, 2085275]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 116992937, 113681816, 167179499, 182393695],[3843461, 3843461, 3843461, 3843461, 3843461, 3738113, 3738113, 4069705, 3738113, 3738113, 4822855, 4522211, 2816824, 2816824, 2816824, 2816824, 4522211, 4522211, 4522211, 4522211, 6049583, 3351517, 3454280, 2283939, 2085275]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 116992937, 113681816, 167495070, 182393695],[3485367, 3485367, 3485367, 3485367, 3485367, 3649016, 3649016, 3747991, 3649016, 3649016, 4527965, 4522211, 2630290, 2630290, 2630290, 2630290, 4522211, 4522211, 4522211, 4522211, 5901967, 3351517, 3454280, 2278686, 2085275]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 117256116, 115702707, 166967510, 183203645],[4128605, 4128605, 4128605, 4128605, 4128605, 3967491, 3967491, 4313571, 3967491, 3967491, 5036601, 4522211, 2942131, 2942131, 2942131, 2942131, 4522211, 4522211, 4522211, 4522211, 6150663, 3344151, 3387627, 2287468, 2075496]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 97792142, 87986221, 163050538, 163050538, 163050538, 163050538, 87986221, 87986221, 87986221, 87986221, 71285596, 116992937, 113681816, 168109272, 182393695],[2955237, 2955237, 2955237, 2955237, 2955237, 3776869, 3776869, 3253461, 3776869, 3776869, 4052613, 4522211, 2352670, 2352670, 2352670, 2352670, 4522211, 4522211, 4522211, 4522211, 5630573, 3351517, 3454280, 2268462, 2085275]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986221, 141280034, 141280034, 141280034, 141280034, 87986221, 87986221, 87986221, 87986221, 67117425, 116992937, 113681816, 167300819, 182393695],[3700277, 3700277, 3700277, 3700277, 3700277, 3776869, 3776869, 3942292, 3776869, 3776869, 4706369, 4522211, 2745112, 2745112, 2745112, 2745112, 4522211, 4522211, 4522211, 4522211, 5992833, 3351517, 3454280, 2281920, 2085275]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986221, 142400318, 142400318, 142400318, 142400318, 87986221, 87986221, 87986221, 87986221, 67331914, 116992937, 113681816, 167342421, 182393695],[3654250, 3654250, 3654250, 3654250, 3654250, 3585633, 3585633, 3898601, 3585633, 3585633, 4666424, 4522211, 2720521, 2720521, 2720521, 2720521, 4522211, 4522211, 4522211, 4522211, 5973372, 3351517, 3454280, 2281227, 2085275]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986221, 148538452, 148538452, 148538452, 148538452, 87986221, 87986221, 87986221, 87986221, 68507118, 116992937, 113681816, 167570362, 182393695],[3402140, 3402140, 3402140, 3402140, 3402140, 3752673, 3752673, 3682952, 3752673, 3752673, 4466572, 4522211, 2594237, 2594237, 2594237, 2594237, 4522211, 4522211, 4522211, 4522211, 5866747, 3351517, 3454280, 2277433, 2085275]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 118617027, 119358150, 167375833, 183541593],[3617285, 3617285, 3617285, 3617285, 3617285, 3554363, 3554363, 3863511, 3554363, 3554363, 4634343, 4183354, 2700771, 2700771, 2700771, 2700771, 4183354, 4183354, 4183354, 4183354, 5957743, 3306063, 3285322, 2280671, 2071416]⟩,
⟨72374,121992112727,27723053214,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 121786890, 125057650, 168326907, 184328750],[2789300, 2789300, 2789300, 2789300, 2789300, 2851941, 2851941, 3102074, 2851941, 2851941, 3904088, 3192168, 2255115, 2255115, 2255115, 2255115, 3192168, 3192168, 3192168, 3192168, 5541289, 3217348, 3125809, 2264840, 2061913]⟩]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 117482436405198052 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 ![5000000000000,1490000000000,0,0] 117482436405198052 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 117482436405198052 ≤ 120024255459394762 := by decide +kernel
end pk1_14_14_8_0_v

namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849537946291,0,0,17114580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1253617262070,14416310142,12189897965,0],
![0,79279317958,0,493282250],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1728631744477,484537194699,81518517088,1338388967],
![8992943482884,0,0,0],
![41810948439615,0,0,138745378],
![0,799577861869,28259174649,0],
![18052455836401,0,26055523671,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322088262,124187862337,20597997741,461681067]
  | some i => match i.val with
    | 1 => ![440467374900,131011975903,16614438143,406356056]
    | 3 => ![415725093819,131011975903,16614438143,431393508]
    | 4 => ![415725093819,131011975903,16614438143,431393508]
    | 5 => ![757043947823,112236837597,16584430927,581668377]
    | 7 => ![980922279643,112190095337,16584430927,549145105]
    | 9 => ![777857358963,112272973414,16584430927,565399627]
    | 10 => ![828643949323,112323433471,16584430927,549145105]
    | 12 => ![699715611863,112190095337,16976092027,631337453]
    | 13 => ![1030461104863,112190095337,16584430927,549145105]
    | 15 => ![832988780763,112190095337,16584430927,549145105]
    | 16 => ![699715611863,112190095337,16584430927,631337453]
    | 17 => ![835221780463,112248959245,16584430927,549145105]
    | 18 => ![699715688262,112190095337,17099950027,631337453]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 133850054, 130061845, 166528777, 182896826],[6594058, 6594058, 6594058, 6594058, 6594058, 4373518, 4373518, 3918474, 4373518, 4373518, 3077938, 4130192, 2166176, 2166176, 2166176, 2166176, 4130192, 4130192, 4130192, 4130192, 5968274, 2908205, 2991359, 2294771, 2079200]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 133850054, 130061845, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 3111720, 4168800, 2186373, 2186373, 2186373, 2186373, 4168800, 4168800, 4168800, 4168800, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,131011195900,16613362431,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 133850054, 130061845, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 4457978, 4457978, 3996965, 4457978, 4457978, 3111720, 4168800, 2186373, 2186373, 2186373, 2186373, 4168800, 4168800, 4168800, 4168800, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503336, 193387337, 193387337, 193387337, 193387337, 103503336, 103503336, 103503336, 103503336, 71463753, 133850054, 130061845, 167319285, 182896826],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3250168, 3631375, 3631375, 2783406, 3811287, 1952550, 1952550, 1952550, 1952550, 3811287, 3811287, 3811287, 3811287, 5616397, 2908205, 2991359, 2281613, 2079200]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 150457453, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74950300, 133850054, 130061845, 167995532, 182896826],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 2562293, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5340936, 2908205, 2991359, 2270356, 2079200]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 71787889, 133850054, 130061845, 167382154, 182896826],[4127000, 4127000, 4127000, 4127000, 4127000, 3581079, 3581079, 3237935, 3581079, 3581079, 2761117, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5590605, 2908205, 2991359, 2280566, 2079200]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72578809, 133850054, 130061845, 167535560, 182896826],[3862064, 3862064, 3862064, 3862064, 3862064, 3510846, 3510846, 3237935, 3510846, 3510846, 2706732, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5527671, 2908205, 2991359, 2278012, 2079200]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130523710, 167146119, 183332005],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 2908205, 2981221, 2284495, 2073947]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 152874229, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75721792, 133850055, 130061845, 168145169, 182896826],[3237935, 3237935, 3237935, 3237935, 3237935, 3696434, 3696434, 3237935, 3696434, 3696434, 2522064, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5287591, 2908205, 2991359, 2267865, 2079200]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72646471, 133850054, 130061845, 167548684, 182896826],[3839399, 3839399, 3839399, 3839399, 3839399, 3696434, 3696434, 3237935, 3696434, 3696434, 2702079, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5522287, 2908205, 2991359, 2277794, 2079200]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130061845, 167146119, 182896826],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 2908205, 2991359, 2284495, 2079200]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 133850054, 130061845, 167555429, 182896826],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3237935, 3614504, 3614504, 2699688, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5519520, 2908205, 2991359, 2277682, 2079200]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130669769, 167146119, 183469625],[4608298, 4608298, 4608298, 4608298, 4608298, 3764706, 3764706, 3370622, 3764706, 3764706, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5687438, 2908205, 2978015, 2284495, 2072285]⟩,
⟨63174,124187082334,20596889904,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 202924354, 205914582, 205914582, 205914582, 112462211, 112462211, 112462211, 112462211, 74349163, 138599134, 134760639, 167878936, 184076141],[3369903, 3369903, 3369903, 3369903, 3369903, 3235077, 3235077, 2893412, 3235077, 3235077, 2593640, 3496668, 1837411, 1812797, 1812797, 1812797, 3496668, 3496668, 3496668, 3496668, 5386801, 2803960, 2888217, 2272297, 2064963]⟩]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 115459951551204533 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 ![5000000000000,1490000000000,0,0] 115459951551204533 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 115459951551204533 ≤ 117893930735339143 := by decide +kernel
end pk1_14_2_2_0_v

namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258630296743,0,0,418418387],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,3899053712,0,22797390],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1669505019160,12372917159,13025866069,0],
![0,91193253442,0,446077494],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1068785731253,207107088951,0,1593033599],
![4974723732661,173543875208,78006297480,0],
![0,0,0,0],
![41607336782235,680159702295,19188056416,0],
![16790647291951,201996383086,23822482823,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448377216266,132033508778,25803978622,382135538]
  | some i => match i.val with
    | 1 => ![440467429083,121600944593,18738339375,406356056]
    | 3 => ![415725206352,121600944593,18738339375,432056320]
    | 4 => ![415725206352,121600944593,18738339375,432056320]
    | 5 => ![1106728593226,119728506154,18708332412,507832090]
    | 7 => ![1293550717126,119728506154,18708332412,486892501]
    | 9 => ![1126814003426,119767419941,18708332412,498636376]
    | 10 => ![1172988927986,119856879392,18708332412,486892501]
    | 12 => ![1010305903095,119728506154,20123617335,558956380]
    | 13 => ![1375533091286,119728506154,18708332412,486892501]
    | 15 => ![1108680191926,119728506154,18708332412,506938576]
    | 16 => ![1090948287266,119728506154,18708332412,515056922]
    | 17 => ![1197915428566,119752800714,18708332412,486892501]
    | 18 => ![1010305903095,119728506154,21744421783,558956380]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862185,100334165,3945200,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 133179726, 129410489, 154422962, 169722927],[5983445, 5983445, 5983445, 5983445, 5983445, 3955298, 3955298, 2875194, 3955298, 3955298, 2246930, 3764313, 1959838, 1959838, 1959838, 1959838, 3764313, 3764313, 3764313, 3764313, 5675414, 2922919, 3005657, 2496284, 2241602]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 2267023, 3790257, 1976422, 1976422, 1976422, 1976422, 3790257, 3790257, 3790257, 3790257, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,121600164590,18737263663,128310011,3034785,94698049,4183354,[64841801, 64841801, 64841801, 64841801, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2915968, 4013343, 4013343, 2267023, 3790257, 1976422, 1976422, 1976422, 1976422, 3790257, 3790257, 3790257, 3790257, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726253, 122726253, 170456466, 114150349, 214417546, 170456466, 170456466, 214417546, 114150349, 114150349, 114150349, 114150349, 77070268, 133179726, 129410489, 155654252, 169722927],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2848847, 3191058, 3191058, 2229391, 3437996, 1742805, 2229391, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 5194351, 2922919, 3005657, 2475788, 2241602]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 133179727, 129410489, 156218567, 169722927],[3144779, 3144779, 3144779, 3144779, 3144779, 3191058, 3191058, 2848847, 3191058, 3191058, 1891992, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4993178, 2922919, 3005657, 2466394, 2241602]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841373, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77383068, 133179726, 129410489, 155714922, 169722927],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2848847, 3159849, 3159849, 2229391, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5172723, 2922919, 3005657, 2474778, 2241602]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 192521746, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 133179726, 129410489, 155854398, 169722927],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2848847, 3088102, 3088102, 1963000, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5123001, 2922919, 3005657, 2472456, 2241602]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 133179727, 131079849, 155362997, 170562803],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2622031, 3340880, 3340880, 2229391, 3437996, 1778662, 1778662, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5298181, 2922919, 2969013, 2480636, 2228107]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81256470, 133179726, 129410489, 156466203, 169722927],[2943048, 2943048, 2943048, 2943048, 2943048, 3191058, 3191058, 2848847, 3191058, 3191058, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4913163, 2922919, 3005657, 2462272, 2241602]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 189384429, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3191058, 3191058, 2848847, 3191058, 3191058, 2000877, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 5192250, 2922919, 3005657, 2475690, 2241602]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 133179726, 129410489, 155606586, 169722927],[3759535, 3759535, 3759535, 3759535, 3759535, 3215578, 3215578, 2848847, 3215578, 3215578, 2011320, 3437996, 1742805, 1742805, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5211344, 2922919, 3005657, 2476581, 2241602]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150348, 214417546, 170456466, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2848847, 3171574, 3171574, 2229391, 3437996, 1742805, 2229391, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5096160, 2922919, 3005657, 2471203, 2241602]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 133179726, 132991175, 155362997, 170562803],[4079969, 4079969, 4079969, 4079969, 4079969, 3340880, 3340880, 2424791, 3340880, 3340880, 2058817, 3437996, 1778662, 1778662, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5298181, 2922919, 2927058, 2480636, 2228107]⟩,
⟨72374,132032728775,25802820185,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 188105049, 141694079, 141694079, 205956619, 127366765, 234382566, 234382566, 170456466, 234382566, 127366765, 127366765, 127366765, 127366765, 82390901, 141750674, 137738863, 156686236, 171657981],[2789300, 2789300, 2789300, 2789300, 2789300, 2736024, 2736024, 2016322, 2736024, 2736024, 1812451, 3061184, 1578463, 1578463, 2229391, 1578463, 3061184, 3061184, 3061184, 3061184, 4845721, 2734781, 2822843, 2458609, 2214886]⟩]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 123122752730032942 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 ![5000000000000,1490000000000,0,0] 123122752730032942 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 123122752730032942 ≤ 125664571784229652 := by decide +kernel
end pk1_18_18_0_0_v

namespace pk1_18_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3184155680,0,0],
![1425895431312,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1694279204196,103699245793,9787712159,426702144],
![0,0,3833731662,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![925692556849,205049899775,0,1511367289],
![4974723732660,175601064385,78006297480,0],
![0,0,0,81666310],
![39519862103638,882156085380,13699860589,0],
![16133335159506,0,23134908324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322211839,121003981784,21211537165,461681127]
  | some i => match i.val with
    | 1 => ![440467445062,124239956609,18142761623,406356056]
    | 3 => ![415725217396,124239956609,18142761623,431393508]
    | 4 => ![415725217396,124239956609,18142761623,431393508]
    | 5 => ![757044017985,120310328993,18112754686,581668377]
    | 7 => ![990685640265,120310328993,18112754686,529065241]
    | 9 => ![742028791685,120360829256,18112754686,594489933]
    | 10 => ![828644019485,120431347828,18112754686,529103395]
    | 12 => ![663453411839,120310328993,18589701273,667799455]
    | 13 => ![1054245849665,120310328993,18112754686,529065241]
    | 15 => ![853301699345,120310328993,18112754686,529065241]
    | 16 => ![663453355985,120310328993,18112754686,667799455]
    | 17 => ![835221519565,120327269151,18112754686,529065241]
    | 18 => ![663453411839,120310328993,21010594569,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 133179726, 129410489, 148117535, 162860960],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 2157833, 3614273, 1863927, 1863927, 1863927, 1863927, 3614273, 3614273, 3614273, 3614273, 5675414, 2922919, 3005657, 2601243, 2355825]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2172406, 3640217, 1880511, 1880511, 1880511, 1880511, 3640217, 3640217, 3640217, 3640217, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2172406, 3640217, 1880511, 1880511, 1880511, 1880511, 3640217, 3640217, 3640217, 3640217, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 189151046, 114150349, 214417546, 214417546, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 74797713, 133179726, 129410489, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 2003694, 3437996, 1742805, 1742805, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5351486, 2922919, 3005657, 2588085, 2355825]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78436309, 133179726, 129410489, 149613781, 162860960],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 1866084, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5099897, 2922919, 3005657, 2576337, 2355825]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 170456466, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 74563876, 133179726, 129410489, 148862688, 162860960],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5369717, 2922919, 3005657, 2588840, 2355825]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 133179726, 129410489, 149124318, 162860960],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 2229391, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5274386, 2922919, 3005657, 2584485, 2355825]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129973337, 148625343, 163343103],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 2058817, 3437996, 1778662, 1778662, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5467087, 2922919, 2993302, 2592790, 2347800]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 203650111, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 79426159, 133179726, 129410489, 149805771, 162860960],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 1831437, 3437996, 1742805, 2229391, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5031454, 2922919, 3005657, 2573141, 2355825]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 193846997, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76296772, 133179726, 129410489, 149198799, 162860960],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 1947001, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5247834, 2922919, 3005657, 2583245, 2355825]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 170456466, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179726, 129410489, 148625343, 162860960],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 2229391, 3437996, 1778662, 1778662, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2922919, 3005657, 2592790, 2355825]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 133179726, 129410489, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5267303, 2922919, 3005657, 2584154, 2355825]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 184585201, 114150348, 170456466, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 132828164, 148625343, 163343103],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2513951, 3379374, 3379374, 2058817, 3437996, 2229391, 1778662, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2922919, 2930636, 2592790, 2347800]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 170456466, 170456466, 225543865, 170456466, 122563691, 122563691, 122563691, 122563691, 77683123, 133662885, 133030528, 149467694, 164040275],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2493100, 2960231, 2960231, 2229391, 3195608, 2229391, 2229391, 1651218, 2229391, 3195608, 3195608, 3195608, 3195608, 5151976, 2912314, 2926194, 2578769, 2336195]⟩]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 113227510945763823 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 ![5000000000000,1490000000000,0,0] 113227510945763823 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 113227510945763823 ≤ 115661490129898433 := by decide +kernel
end pk1_18_18_18_0_v

namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54870994443,0,0,520726979],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1425895431312,3184155680,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1694279204196,103699245793,13621443821,0],
![0,0,0,426702144],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![925692556849,380650964159,0,1593033599],
![4974723732660,0,78006297480,0],
![41607336782235,0,0,0],
![0,882156085380,18895532477,0],
![16790647291951,0,24115006761,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942322200797,121003981784,21211537165,461680617]
  | some i => match i.val with
    | 1 => ![440467429085,124239956609,18142761623,406356056]
    | 3 => ![415725206354,124239956609,18142761623,431393508]
    | 4 => ![415725206354,124239956609,18142761623,431393508]
    | 5 => ![757044002008,120310328993,18112754661,581668377]
    | 7 => ![990685624288,120310328993,18112754661,529065241]
    | 9 => ![742028775708,120360829256,18112754661,594489933]
    | 10 => ![828644003508,120431347828,18112754661,529103395]
    | 12 => ![663453400797,120310328993,18589717407,667799455]
    | 13 => ![1054245833688,120310328993,18112754661,529065241]
    | 15 => ![853301683368,120310328993,18112754661,529065241]
    | 16 => ![663453340008,120310328993,18112754661,667799455]
    | 17 => ![835221503588,120327269151,18112754661,529065241]
    | 18 => ![663453400797,120310328993,18546683361,667799455]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862185,100334165,3945200,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 133179726, 129410489, 154422962, 169722927],[6594058, 6594058, 6594058, 6594058, 6594058, 3698183, 3698183, 2944272, 3698183, 3698183, 2157833, 3614273, 1863927, 1863927, 1863927, 1863927, 3614273, 3614273, 3614273, 3614273, 5675414, 2922919, 3005657, 2496284, 2241602]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 170456466, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2172406, 3640217, 1880511, 2229391, 1880511, 1880511, 3640217, 3640217, 3640217, 3640217, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,124239176606,18141685911,128310011,3034785,94698049,4183354,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3745925, 3745925, 2944272, 3745925, 3745925, 2172406, 3640217, 1880511, 1880511, 1880511, 1880511, 3640217, 3640217, 3640217, 3640217, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 133179726, 129410489, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2944272, 3297785, 3297785, 2229391, 3437996, 1742805, 2229391, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 5351486, 2922919, 3005657, 2483125, 2241602]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 133179726, 129410489, 155919208, 169722927],[3202798, 3202798, 3202798, 3202798, 3202798, 3297785, 3297785, 2944272, 3297785, 3297785, 1866084, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5099897, 2922919, 3005657, 2471377, 2241602]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 74563876, 133179727, 129410489, 155168115, 169722927],[4339338, 4339338, 4339338, 4339338, 4339338, 3257283, 3257283, 2944272, 3257283, 3257283, 2012538, 3437996, 1742805, 1742805, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5369717, 2922919, 3005657, 2483880, 2241602]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 192644069, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 133179727, 129410489, 155429745, 169722927],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2944272, 3200727, 3200727, 1961523, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5274386, 2922919, 3005657, 2479525, 2241602]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129973337, 154930770, 170205070],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2867798, 3379374, 3379374, 2058817, 3437996, 1778662, 2229391, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2922919, 2993302, 2487831, 2233576]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 203650111, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79426159, 133179726, 129410489, 156111198, 169722927],[2989342, 2989342, 2989342, 2989342, 2989342, 3297785, 3297785, 2944272, 3297785, 3297785, 1831437, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5031454, 2922919, 3005657, 2468181, 2241602]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 193846997, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76296772, 133179727, 129410489, 155504226, 169722927],[3744000, 3744000, 3744000, 3744000, 3744000, 3297785, 3297785, 2944272, 3297785, 3297785, 1947001, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5247834, 2922919, 3005657, 2478285, 2241602]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129410489, 154930770, 169722927],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2944272, 3379374, 3379374, 2058817, 3437996, 1778662, 1778662, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2922919, 3005657, 2487831, 2241602]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 133179726, 129410489, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 2944272, 3284199, 3284199, 1957649, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5267303, 2922919, 3005657, 2479194, 2241602]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135374322, 115997570, 115997570, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129922198, 154930770, 170205070],[4874444, 4874444, 4874444, 4874444, 4874444, 3379374, 3379374, 2874747, 3379374, 3379374, 2058817, 3437996, 2229391, 2229391, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5467087, 2922919, 2994424, 2487831, 2233576]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 225543865, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 133662885, 133030528, 155773121, 170902242],[3369903, 3369903, 3369903, 3369903, 3369903, 2960231, 2960231, 2493100, 2960231, 2960231, 2229391, 3195608, 1651218, 1651218, 1651218, 1651218, 3195608, 3195608, 3195608, 3195608, 5151976, 2912314, 2926194, 2473809, 2224009]⟩]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 115185231000368169 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 ![5000000000000,1490000000000,0,0] 115185231000368169 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 115185231000368169 ≤ 117619210184502779 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80
