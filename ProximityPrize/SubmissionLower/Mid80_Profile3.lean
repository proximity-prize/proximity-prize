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
  | none => ![1406219038448,100693270676,17549187517,500980835]
  | some i => match i.val with
    | 1 => ![440467756696,128922025342,17320482739,406668675]
    | 3 => ![440467756696,128922025342,17320482739,406668675]
    | 4 => ![440467756696,128922025342,17320482739,406668675]
    | 5 => ![1397627369328,100645775150,17290475777,504765083]
    | 7 => ![1427736945268,101098528738,17691717377,494952203]
    | 9 => ![1371752050788,100842007210,17290475777,512719180]
    | 10 => ![1529516376368,101729345458,18399103425,467144411]
    | 12 => ![1403217085197,100877388564,18912005307,501875234]
    | 13 => ![1821676164248,100609263116,17290475777,504765083]
    | 15 => ![1461173343148,100609263116,17290475777,504765083]
    | 16 => ![1614171885197,102699367148,19004397377,448925683]
    | 17 => ![1577562120988,100609263116,17290475777,504765083]
    | 18 => ![1728555485197,104175699642,22718469547,418272959]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 118397947, 98102844, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 3313531, 4041114, 2336275, 2336275, 2336275, 2336275, 4041114, 4041114, 4041114, 4041114, 5547664, 3395679, 3507332, 2472875, 2242506]⟩,
⟨49888,101001267616,12815727953,0,61995776,0,61995776,[114218916, 114218916, 114218916, 114218916, 114218916, 117300186, 117300186, 129133696, 117300186, 117300186, 119866844, 99546162, 166127827, 166127827, 166127827, 166127827, 99546162, 99546162, 99546162, 99546162, 72824566, 115950855, 112669227, 155980101, 170168751],[3436999, 3436999, 3436999, 3436999, 3436999, 3344267, 3344267, 3012947, 3344267, 3344267, 3272404, 3980102, 2302374, 2302374, 2302374, 2302374, 3980102, 3980102, 3980102, 3980102, 5510338, 3382046, 3490881, 2471360, 2235082]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102845, 98102844, 98102844, 98102844, 71952690, 115463910, 112196064, 155810993, 169722927],[3592723, 3592723, 3592723, 3592723, 3592723, 3461479, 3461479, 3099499, 3461479, 3461479, 3348875, 4041114, 2365410, 2365410, 2365410, 2365410, 4041114, 4041114, 4041114, 4041114, 5579742, 3395679, 3507332, 2474176, 2242506]⟩,
⟨58946,101632594921,18398057069,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 124135705, 124135705, 134102805, 124135705, 124135705, 124832175, 101994967, 173009460, 173009460, 173009460, 173009460, 101994967, 101994967, 101994967, 101994967, 74409618, 116578746, 113472019, 156287536, 170925160],[3202565, 3202565, 3202565, 3202565, 3202565, 3152883, 3152883, 2903828, 3152883, 3152883, 3133383, 3876586, 2199456, 2199456, 2199456, 2199456, 3876586, 3876586, 3876586, 3876586, 5384162, 3364466, 3462968, 2466241, 2224630]⟩,
⟨51784,100779993252,13399252351,0,61995776,0,61995776,[112257331, 112257331, 112257331, 112257331, 112257331, 115642322, 115642322, 128404650, 115642322, 115642322, 118670639, 103936882, 164469963, 164469963, 164469963, 164469963, 103936882, 103936882, 103936882, 103936882, 72442709, 115730785, 114108637, 155906036, 171012249],[3505202, 3505202, 3505202, 3505202, 3505202, 3390684, 3390684, 3033360, 3390684, 3390684, 3305896, 3794498, 2329982, 2329982, 2329982, 2329982, 3794498, 3794498, 3794498, 3794498, 5540735, 3388207, 3440833, 2472594, 2223578]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 139085259, 98102845, 184274262, 184274262, 184274262, 184274262, 98102845, 98102844, 98102845, 98102845, 78959542, 115463910, 112196064, 157170034, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2794416, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 5065761, 3395679, 3507332, 2451545, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 115463910, 112196064, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 3226733, 4041114, 2264727, 2264727, 2264727, 2264727, 4041114, 4041114, 4041114, 4041114, 5468887, 3395679, 3507332, 2469678, 2242506]⟩,
⟨48940,102603443605,12860330290,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 138717698, 128407599, 128407599, 128962109, 104269213, 178733286, 178733286, 178733286, 178733286, 104269213, 104269213, 104269213, 104269213, 75727992, 117544312, 114217586, 156543246, 171539636],[3012947, 3012947, 3012947, 3012947, 3012947, 3033277, 3033277, 2802487, 3033277, 3033277, 3017752, 3782943, 2130325, 2130325, 2130325, 2130325, 3782943, 3782943, 3782943, 3782943, 5289295, 3337431, 3437045, 2461982, 2217208]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3067757, 4041114, 2160221, 2160221, 2160221, 2160221, 4041114, 4041114, 4041114, 4041114, 5328733, 3395679, 3507332, 2463824, 2242506]⟩,
⟨50132,104080913140,12137695271,0,61995776,0,61995776,[138284383, 138284383, 138284383, 138284383, 138284383, 137639492, 137639492, 152829435, 137639492, 137639492, 134542340, 117629196, 186467133, 186467133, 186467133, 186467133, 117629196, 117629196, 117629196, 117629196, 77509334, 119013741, 118597392, 156888753, 171825595],[2812003, 2812003, 2812003, 2812003, 2812003, 2826164, 2826164, 2523827, 2826164, 2826164, 2894176, 3335055, 2036918, 2036918, 2036918, 2036918, 3335055, 3335055, 3335055, 3335055, 5166076, 3296290, 3307947, 2456229, 2213755]⟩,
⟨51867,100595705386,17548133952,0,61995776,0,61995776,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 127918780, 115845291, 115845291, 118817088, 98947444, 164672933, 164672933, 164672933, 164672933, 98947444, 98947444, 98947444, 98947444, 72489459, 115547500, 112472949, 155915104, 169983814],[3496852, 3496852, 3496852, 3496852, 3496852, 3385001, 3385001, 3046963, 3385001, 3385001, 3301796, 4005411, 2326602, 2326602, 2326602, 2326602, 4005411, 4005411, 4005411, 4005411, 5537013, 3393339, 3497705, 2472443, 2238162]⟩]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 107815881504916474 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 ![5000000000000,1490000000000,0,0] 107815881504916474 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 107815881504916474 ≤ 110190745803332784 := by decide +kernel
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
  | none => ![1312513229664,100621424708,17290475801,548111441]
  | some i => match i.val with
    | 1 => ![440467767737,127883484004,17320482739,406653781]
    | 3 => ![440467767737,127883484004,17320482739,406653781]
    | 4 => ![440467767737,127883484004,17320482739,406653781]
    | 5 => ![1397627431424,100621427708,17290475801,518037687]
    | 7 => ![1458312384724,100754442459,17722739501,498256155]
    | 9 => ![1414120178504,100621427708,17290475801,514022040]
    | 10 => ![1529516438464,101343570253,18467333265,478306643]
    | 12 => ![1394478407978,101016116794,18401331553,519133479]
    | 13 => ![1821675895284,100621427708,17290475801,514022040]
    | 15 => ![1461173405244,100621427708,17290475801,514022040]
    | 16 => ![1628534407978,102109171126,18862501301,452907771]
    | 17 => ![1577561852024,100621424708,17290475801,514022040]
    | 18 => ![1739187330384,103768227102,23086871877,425246867]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 103358207, 100432974, 148042798, 162860960],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 88325987, 91816082, 122414205, 122414205, 122414205, 122414205, 91816082, 91816082, 91816082, 91816082, 67638297, 103358207, 100432974, 149455748, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3500250, 3500250, 3134166, 3500250, 3500250, 4506875, 4330601, 3201082, 3201082, 3201082, 3201082, 4330601, 4330601, 4330601, 4330601, 5947973, 3818959, 3942615, 2580008, 2356776]⟩,
⟨49888,100725404448,12875493195,0,61995776,0,61995776,[116664944, 116664944, 116664944, 116664944, 116664944, 116502839, 116502839, 129360134, 116502839, 116502839, 91286510, 93370990, 126517301, 126517301, 126517301, 126517301, 93370990, 93370990, 93370990, 93370990, 68583367, 103882799, 100942720, 149639053, 163341253],[3362052, 3362052, 3362052, 3362052, 3362052, 3366591, 3366591, 3007975, 3366591, 3366591, 4357348, 4252068, 3086202, 3086202, 3086202, 3086202, 4252068, 4252068, 4252068, 4252068, 5862193, 3796784, 3921067, 2576955, 2348778]⟩,
⟨53272,100514461349,15982548374,0,61995776,0,61995776,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 103358207, 100432974, 149505566, 162860960],[3474875, 3474875, 3474875, 3474875, 3474875, 3461479, 3461479, 3099499, 3461479, 3461479, 4466237, 4330601, 3169861, 3169861, 3169861, 3169861, 4330601, 4330601, 4330601, 4330601, 5924660, 3818959, 3942615, 2579178, 2356776]⟩,
⟨58946,101324293182,18466286909,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134600833, 121317173, 121317173, 94760215, 95953637, 131331635, 131331635, 131331635, 131331635, 95953637, 95953637, 95953637, 95953637, 69692256, 104754129, 101789389, 149854132, 164139004],[3202565, 3202565, 3202565, 3202565, 3202565, 3231797, 3231797, 2892892, 3231797, 3231797, 4182414, 4131966, 2964682, 2964682, 2964682, 2964682, 4131966, 4131966, 4131966, 4131966, 5761543, 3766083, 3885277, 2573374, 2335493]⟩,
⟨51784,100907829023,13370729468,0,61995776,0,61995776,[111558220, 111558220, 111558220, 111558220, 111558220, 112186811, 112186811, 124567788, 112186811, 112186811, 88172350, 94698049, 122201273, 122201273, 122201273, 122201273, 94698049, 94698049, 94698049, 94698049, 67589253, 104706732, 101743334, 149446236, 164022515],[3529509, 3529509, 3529509, 3529509, 3529509, 3507654, 3507654, 3140785, 3507654, 3507654, 4514635, 4185042, 3207044, 3207044, 3207044, 3207044, 4185042, 4185042, 4185042, 4185042, 5952424, 3767730, 3887223, 2580166, 2337433]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 113402623, 113402623, 126204921, 113402623, 113402623, 109013300, 91816083, 151085505, 151085505, 151085505, 151085505, 91816083, 91816083, 91816083, 91816083, 74242180, 103358207, 100432974, 150736629, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3465381, 3465381, 3094948, 3465381, 3465381, 3617994, 4330601, 2552868, 2552868, 2552868, 2552868, 4330601, 4330601, 4330601, 4330601, 5397491, 3818959, 3942615, 2558678, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402622, 126204921, 113402622, 113402622, 91426090, 91816083, 126710750, 126710750, 126710750, 126710750, 91816083, 91816083, 91816083, 91816083, 68627924, 103358207, 100432974, 149647695, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3465381, 3465381, 3094948, 3465381, 3465381, 4350299, 4330601, 3080786, 3080786, 3080786, 3080786, 4330601, 4330601, 4330601, 4330601, 5858148, 3818959, 3942615, 2576812, 2356776]⟩,
⟨48940,102090908729,12966943191,0,61995776,0,61995776,[130282698, 130282698, 130282698, 130282698, 130282698, 127446620, 127446620, 137679561, 127446620, 127446620, 99590829, 97470851, 138026559, 138026559, 138026559, 138026559, 97470851, 97470851, 97470851, 97470851, 71234303, 105266005, 102286778, 150153225, 164607655],[2987716, 2987716, 2987716, 2987716, 2987716, 3060183, 3060183, 2825284, 3060183, 3060183, 3978214, 4067830, 2817664, 2817664, 2817664, 2817664, 4067830, 4067830, 4067830, 4067830, 5636928, 3748285, 3864251, 2568393, 2327689]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 126204920, 113402622, 113402622, 97104137, 91816082, 134580161, 134580161, 134580161, 134580161, 91816082, 91816082, 91816082, 91816082, 70440492, 103358206, 100432974, 149999258, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3465381, 3465381, 3094948, 3465381, 3465381, 4083332, 4330601, 2893346, 2893346, 2893346, 2893346, 4330601, 4330601, 4330601, 4330601, 5700118, 3818959, 3942615, 2570957, 2356776]⟩,
⟨50132,103665180204,12228370120,0,61995776,0,61995776,[139134944, 139134944, 139134944, 139134944, 139134944, 135493711, 135493711, 150446845, 135493711, 135493711, 104989066, 104432556, 145508173, 145508173, 145508173, 145508173, 104432556, 104432556, 104432556, 104432556, 72957549, 109977552, 107268758, 150487464, 164884287],[2793325, 2793325, 2793325, 2793325, 2793325, 2873285, 2873285, 2563504, 2873285, 2873285, 3757914, 3777263, 2653372, 2653372, 2653372, 2653372, 3777263, 3777263, 3777263, 3777263, 5499752, 3584468, 3678651, 2562827, 2323082]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 84173668, 91816082, 116659354, 116659354, 116659354, 116659354, 91816082, 91816082, 91816082, 91816082, 66312778, 103358206, 100432974, 149198652, 162860960],[3757498, 3757498, 3757498, 3757498, 3757498, 3700342, 3700342, 3313074, 3700342, 3700342, 4741648, 4330601, 3362209, 3362209, 3362209, 3362209, 4330601, 4330601, 4330601, 4330601, 6068285, 3818959, 3942615, 2584289, 2356776]⟩]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 102928731351359231 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 ![5000000000000,1490000000000,0,0] 102928731351359231 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 102928731351359231 ≤ 105274994640759071 := by decide +kernel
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
  | none => ![1406219038448,100704665901,17549187517,500980835]
  | some i => match i.val with
    | 1 => ![440467756697,127883484004,17320482739,406668675]
    | 3 => ![440467756697,127883484004,17320482739,406668675]
    | 4 => ![440467756697,127883484004,17320482739,406668675]
    | 5 => ![1397627369328,100620780777,17290475776,504863770]
    | 7 => ![1432096343348,102384284067,17579085076,494828538]
    | 9 => ![1371752050788,100620780777,17290475776,512299579]
    | 10 => ![1529516376368,101739573511,18399103425,467243098]
    | 12 => ![1400156285197,101016175731,18443978776,502679579]
    | 13 => ![1821676164248,100620780777,17290475776,504863770]
    | 15 => ![1461173343148,100620780777,17290475776,504863770]
    | 16 => ![1620689969308,103246777155,18940179376,450732911]
    | 17 => ![1577562120988,100620780777,17290475776,504863770]
    | 18 => ![1728555485197,104183220193,21083785389,418272959]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103936882, 103936882, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3794498, 3794498, 2472875, 2242506]⟩,
⟨49888,102278569798,12539002814,0,61995776,0,61995776,[114567680, 114567680, 114567680, 114567680, 114567680, 117594949, 117594949, 128311560, 117594949, 117594949, 92074504, 92854247, 127609411, 127609411, 127609411, 127609411, 92854247, 92854247, 92854247, 92854247, 68834913, 107314424, 104277223, 155993269, 170043604],[3424873, 3424873, 3424873, 3424873, 3424873, 3336014, 3336014, 3035966, 3336014, 3336014, 4317549, 4278167, 3055625, 3055625, 3055625, 3055625, 4278167, 4278167, 4278167, 4278167, 5839361, 3677063, 3782664, 2471141, 2237166]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 103936882, 103936882, 155810993, 169722927],[3592723, 3592723, 3592723, 3592723, 3592723, 3461479, 3461479, 3099499, 3461479, 3461479, 4466237, 4330601, 3169861, 3169861, 3169861, 3169861, 4330601, 4330601, 4330601, 4330601, 5924660, 3794498, 3794498, 2474176, 2242506]⟩,
⟨58946,101632594921,18398057069,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 124135705, 124135705, 134102805, 124135705, 124135705, 96827154, 95708205, 134196281, 134196281, 134196281, 134196281, 95708205, 95708205, 95708205, 95708205, 70352072, 106079609, 105212837, 156287536, 170925160],[3202565, 3202565, 3202565, 3202565, 3202565, 3152883, 3152883, 2903828, 3152883, 3152883, 4095040, 4142341, 2901776, 2901776, 2901776, 2901776, 4142341, 4142341, 4142341, 4142341, 5707156, 3719997, 3750134, 2466241, 2224630]⟩,
⟨51784,100907829023,13370729468,0,61995776,0,61995776,[112012442, 112012442, 112012442, 112012442, 112012442, 115435350, 115435350, 128174837, 115435350, 115435350, 90516281, 94698049, 125449812, 125449812, 125449812, 125449812, 94698049, 94698049, 94698049, 94698049, 68337491, 104694182, 105297145, 155896790, 171004597],[3513717, 3513717, 3513717, 3513717, 3513717, 3396479, 3396479, 3039794, 3396479, 3396479, 4396250, 4185042, 3116090, 3116090, 3116090, 3116090, 4185042, 4185042, 4185042, 4185042, 5884510, 3768167, 3747202, 2472748, 2223671]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 103936882, 103936882, 157170034, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3546129, 4330601, 2505164, 2505164, 2505164, 2505164, 4330601, 4330601, 4330601, 4330601, 5346432, 3794498, 3794498, 2451545, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 103936882, 103936882, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3794498, 3794498, 2469678, 2242506]⟩,
⟨48940,103142691654,12748160755,0,61995776,0,61995776,[129655151, 129655151, 129655151, 129655151, 129655151, 127971475, 127971475, 138246557, 127971475, 127971475, 101275080, 97750270, 140360824, 140360824, 140360824, 140360824, 97750270, 97750270, 97750270, 97750270, 71771956, 108966238, 105882287, 156562935, 171555931],[3001497, 3001497, 3001497, 3001497, 3001497, 3045488, 3045488, 2812833, 3045488, 3045488, 3907017, 4056018, 2766405, 2766405, 2766405, 2766405, 4056018, 4056018, 4056018, 4056018, 5594129, 3619631, 3726857, 2461655, 2217012]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3794498, 3794498, 2463824, 2242506]⟩,
⟨50132,104080913140,12137695271,0,61995776,0,61995776,[138284383, 138284383, 138284383, 138284383, 138284383, 137639492, 137639492, 152829435, 137639492, 137639492, 106537320, 105462278, 147653954, 147653954, 147653954, 147653954, 105462278, 105462278, 105462278, 105462278, 73451788, 110759697, 108410516, 156888753, 171825595],[2812003, 2812003, 2812003, 2812003, 2812003, 2826164, 2826164, 2523827, 2826164, 2826164, 3704082, 3741461, 2610013, 2610013, 2610013, 2610013, 3741461, 3741461, 3741461, 3741461, 5460409, 3557274, 3638953, 2456229, 2213755]⟩,
⟨51867,100595705386,17548133952,0,61995776,0,61995776,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 127918780, 115845291, 115845291, 90812068, 92427486, 125859754, 125859754, 125859754, 125859754, 92427486, 92427486, 92427486, 92427486, 68431913, 104097541, 104213767, 155915104, 169983814],[3496852, 3496852, 3496852, 3496852, 3496852, 3385001, 3385001, 3046963, 3385001, 3385001, 4381311, 4299721, 3104613, 3104613, 3104613, 3104613, 4299721, 4299721, 4299721, 4299721, 5875940, 3788912, 3784870, 2472443, 2238162]⟩]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 105383708852805571 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 ![5000000000000,1490000000000,0,0] 105383708852805571 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 105383708852805571 ≤ 107758573151221881 := by decide +kernel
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
  | none => ![1049733650665,101858777836,17309857633,537226399]
  | some i => match i.val with
    | 1 => ![440467767738,130328854160,16768606487,407869623]
    | 3 => ![440467767738,130328854160,16768606487,407869623]
    | 4 => ![440467767738,130328854160,16768606487,407869623]
    | 5 => ![1071753444445,96623202125,16738599550,524964625]
    | 7 => ![1122591914139,97284853459,17874246989,500771521]
    | 9 => ![1015266663005,96622311245,16824843553,556419414]
    | 10 => ![1172989114139,97459863363,19346350889,477688595]
    | 12 => ![963748761105,97017894211,21156868425,587397443]
    | 13 => ![1377888268105,96623202125,16738599550,515599589]
    | 15 => ![1108680207905,96623202125,16738599550,515599589]
    | 16 => ![1184404554885,96623202125,16738599550,515599589]
    | 17 => ![1197915444545,96623202125,16738599550,515599589]
    | 18 => ![1177697114139,97838236493,21503254377,475584635]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,96513436084,15960503100,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095932, 113095932, 84892811, 91816082, 117656041, 117656041, 117656041, 117656041, 91816082, 91816083, 91816083, 91816083, 66542346, 103358206, 100432974, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3476044, 3476044, 3207734, 3476044, 3476044, 4698878, 4330601, 3334303, 3334303, 3334303, 3334303, 4330601, 4330601, 4330601, 4330601, 6047448, 3818959, 3942615, 2583548, 2356776]⟩,
⟨49888,97265474978,13625080471,0,61995776,0,61995776,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 104736819, 101772570, 149396741, 163981551],[3655262, 3655262, 3655262, 3655262, 3655262, 3247077, 3247077, 2983637, 3247077, 3247077, 4555009, 4134135, 3238063, 3238063, 3238063, 3238063, 4134135, 4134135, 4134135, 4134135, 5975586, 3766684, 3885987, 2580991, 2338115]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 103433451, 100506090, 149072555, 162929850],[4061451, 4061451, 4061451, 4061451, 4061451, 3461479, 3461479, 3195063, 3461479, 3461479, 4862771, 4326758, 3450285, 3450285, 3450285, 3450285, 4326758, 4326758, 4326758, 4326758, 6127294, 3815779, 3939524, 2586389, 2355629]⟩,
⟨58946,97352384955,19345304533,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 89831621, 96297731, 124500917, 124500917, 124500917, 124500917, 96297731, 96297731, 96297731, 96297731, 68118931, 105553127, 103476764, 149548971, 164107544],[3486773, 3486773, 3486773, 3486773, 3486773, 3227621, 3227621, 2820808, 3227621, 3227621, 4430830, 4117420, 3142658, 3142658, 3142658, 3142658, 4117420, 4117420, 4117420, 4117420, 5904348, 3738302, 3813948, 2578456, 2336017]⟩,
⟨51784,96909606440,14262818099,0,61995776,0,61995776,[92668101, 92668101, 92668101, 92668101, 92668101, 110031567, 110031567, 122174691, 110031567, 110031567, 79623779, 94698049, 110353497, 110353497, 110353497, 110353497, 94698049, 94698049, 94698049, 94698049, 64860345, 104706732, 105643608, 148916940, 163584443],[4287568, 4287568, 4287568, 4287568, 4287568, 3582590, 3582590, 3207788, 3582590, 3582590, 5019814, 4185042, 3571397, 3571397, 3571397, 3571397, 4185042, 4185042, 4185042, 4185042, 6208441, 3767730, 3735156, 2588981, 2344728]⟩,
⟨46746,96513436084,11724112718,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095932, 113095931, 99827671, 91816082, 138354808, 138354808, 138354808, 138354808, 91816082, 91816082, 91816082, 91816082, 71309909, 103358206, 100432974, 150167890, 162860960],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 3968202, 4330601, 2810456, 2810456, 2810456, 2810456, 4330601, 4330601, 4330601, 4330601, 5630909, 3818959, 3942615, 2568149, 2356776]⟩,
⟨49416,96513436084,13604349542,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816082, 91816082, 91816082, 67117425, 103358206, 100432974, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3476044, 3476044, 3207734, 3476044, 3476044, 4591737, 4330601, 3264398, 3264398, 3264398, 3264398, 4330601, 4330601, 4330601, 4330601, 5995250, 3818959, 3942615, 2581690, 2356776]⟩,
⟨48940,96513436084,14127118947,0,61995776,0,61995776,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 103358206, 100432974, 149583453, 162860960],[3448609, 3448609, 3448609, 3448609, 3448609, 3476044, 3476044, 3207734, 3476044, 3476044, 4402703, 4330601, 3121048, 3121048, 3121048, 3121048, 4330601, 4330601, 4330601, 4330601, 5888211, 3818959, 3942615, 2577881, 2356776]⟩,
⟨54848,96513436084,16514960907,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103358206, 100432974, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 4369412, 4330601, 3095471, 3095471, 3095471, 3095471, 4330601, 4330601, 4330601, 4330601, 5869114, 3818959, 3942615, 2577202, 2356776]⟩,
⟨50132,97731469999,13522562220,0,61995776,0,61995776,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 106277767, 106052082, 149563192, 164119314],[3471034, 3471034, 3471034, 3471034, 3471034, 3142759, 3142759, 2813046, 3142759, 3142759, 4419230, 4059526, 3133746, 3133746, 3133746, 3133746, 4059526, 4059526, 4059526, 4059526, 5897693, 3713107, 3720954, 2578219, 2335821]⟩,
⟨51867,101857997833,17308804068,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 104022460, 101078428, 149176666, 163469121],[3921356, 3921356, 3921356, 3921356, 3921356, 3385001, 3385001, 3095874, 3385001, 3385001, 4762767, 4231160, 3375988, 3375988, 3375988, 3375988, 4231160, 4231160, 4231160, 4231160, 6078574, 3791522, 3915330, 2584655, 2346648]⟩]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 100845697092016554 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 ![5000000000000,1490000000000,0,0] 100845697092016554 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 100845697092016554 ≤ 103220561390432864 := by decide +kernel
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
  | none => ![781655333468,92025409624,16929914137,562912392]
  | some i => match i.val with
    | 1 => ![440467756696,129481136869,16959921098,407247638]
    | 3 => ![440467756696,129481136869,16959921098,407247638]
    | 4 => ![440467756696,129481136869,16959921098,407247638]
    | 5 => ![757044002008,92059937814,16954272495,581903058]
    | 7 => ![948064200797,93335287826,18004217137,488252530]
    | 9 => ![778447362068,95911276094,16954156376,565206046]
    | 10 => ![828644200797,100363959084,18680036123,529316841]
    | 12 => ![700305400797,92040097096,17446759837,630998789]
    | 13 => ![1032863661468,92122732375,16929914137,525605234]
    | 15 => ![835221503588,92122732375,16929914137,525605234]
    | 16 => ![687308861488,92081505496,16929914137,644072425]
    | 17 => ![835221503588,94544998931,16954685821,525605234]
    | 18 => ![687309000797,92081505496,17417517937,644072425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 4105660, 4501976, 2909421, 2909421, 2909421, 2909421, 4501976, 4501976, 4501976, 4501976, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 4105660, 4501976, 2909421, 2909421, 2909421, 2909421, 4501976, 4501976, 4501976, 4501976, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 4105660, 4501976, 2909421, 2909421, 2909421, 2909421, 4501976, 4501976, 4501976, 4501976, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,92038265867,16953249571,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120569943, 108586317, 108586317, 110550383, 98102844, 153215804, 153215804, 153215804, 153215804, 98102844, 98102844, 98102844, 98102844, 68872021, 115463910, 112196064, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3252719, 3632840, 3632840, 3564551, 4041114, 2517393, 2517393, 2517393, 2517393, 4041114, 4041114, 4041114, 4041114, 5835993, 3395679, 3507332, 2484127, 2242506]⟩,
⟨49888,93238705459,14497472589,0,61995776,0,61995776,[117044887, 117044887, 117044887, 117044887, 117044887, 121501807, 121501807, 131414714, 121501807, 121501807, 119869345, 101967245, 166131293, 166131293, 166131293, 166131293, 101967245, 101967245, 101967245, 101967245, 71846855, 116767677, 113462931, 155790465, 170916597],[3351415, 3351415, 3351415, 3351415, 3351415, 3226628, 3226628, 2962857, 3226628, 3226628, 3272334, 3877758, 2302316, 2302316, 2302316, 2302316, 3877758, 3877758, 3877758, 3877758, 5588166, 3359176, 3463284, 2474518, 2224733]⟩,
⟨53272,95910496091,16953123674,0,61995776,0,61995776,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 111594546, 98102844, 154662948, 154662948, 154662948, 154662948, 98102844, 98102844, 98102844, 98102844, 69205342, 115463910, 112196064, 155278121, 169722927],[4125587, 4125587, 4125587, 4125587, 4125587, 3582524, 3582524, 3207729, 3582524, 3582524, 3528246, 4041114, 2493294, 2493294, 2493294, 2493294, 4041114, 4041114, 4041114, 4041114, 5805739, 3395679, 3507332, 2483050, 2242506]⟩,
⟨58946,100363179081,18678989767,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 114043406, 104302501, 158056912, 158056912, 158056912, 158056912, 104302501, 104302501, 104302501, 104302501, 69987077, 117555542, 114228499, 155429745, 170618047],[3863622, 3863622, 3863622, 3863622, 3863622, 3464519, 3464519, 3102217, 3464519, 3464519, 3443101, 3781785, 2436776, 2436776, 2436776, 2436776, 3781785, 3781785, 3781785, 3781785, 5736211, 3337117, 3436666, 2480525, 2228339]⟩,
⟨51784,91942472332,15371091531,0,61995776,0,61995776,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 107782378, 98421733, 149379526, 149379526, 149379526, 149379526, 98421733, 98421733, 98421733, 98421733, 67988408, 115478498, 112805553, 155042085, 170297200],[4605826, 4605826, 4605826, 4605826, 4605826, 3766225, 3766225, 3371982, 3766225, 3766225, 3660793, 4027634, 2581277, 2581277, 2581277, 2581277, 4027634, 4027634, 4027634, 4027634, 5916195, 3395271, 3486141, 2486981, 2232943]⟩,
⟨46746,92101577153,12675266432,0,61995776,0,61995776,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 124006310, 98102845, 171864864, 171864864, 171864864, 171864864, 98102844, 98102844, 98102844, 98102844, 73167473, 115463910, 112196064, 156046611, 169722927],[3168636, 3168636, 3168636, 3168636, 3168636, 3544685, 3544685, 3168636, 3544685, 3544685, 3156506, 4041114, 2213280, 2213280, 2213280, 2213280, 4041114, 4041114, 4041114, 4041114, 5483041, 3395679, 3507332, 2470253, 2242506]⟩,
⟨49416,92101577153,14554659986,0,61995776,0,61995776,[103113721, 103113721, 103113721, 103113721, 103113721, 111121767, 111121767, 123573084, 111121767, 111121767, 114364298, 98102844, 158501648, 158501648, 158501648, 158501648, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3544685, 3544685, 3168636, 3544685, 3544685, 3431944, 4041114, 2429370, 2429370, 2429370, 2429370, 4041114, 4041114, 4041114, 4041114, 5728057, 3395679, 3507332, 2480194, 2242506]⟩,
⟨48940,91927805175,15080980695,0,61995776,0,61995776,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67786005, 115463910, 112196064, 155002828, 169722927],[4701254, 4701254, 4701254, 4701254, 4701254, 3797270, 3797270, 3399301, 3797270, 3797270, 3682838, 4041114, 2595911, 2595911, 2595911, 2595911, 4041114, 4041114, 4041114, 4041114, 5934566, 3395679, 3507332, 2487634, 2242506]⟩,
⟨54848,94544218928,16953659617,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 114364298, 98102844, 158501648, 158501648, 158501648, 158501648, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3449056, 3449056, 3168636, 3449056, 3449056, 3431944, 4041114, 2429370, 2429370, 2429370, 2429370, 4041114, 4041114, 4041114, 4041114, 5728057, 3395679, 3507332, 2480194, 2242506]⟩,
⟨50132,91927805175,14788390329,0,61995776,0,61995776,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871290, 103871289, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67786005, 115463910, 112771068, 155002828, 170264709],[4701254, 4701254, 4701254, 4701254, 4701254, 3797270, 3797270, 3399301, 3797270, 3797270, 3682838, 4041114, 2595911, 2595911, 2595911, 2595911, 4041114, 4041114, 4041114, 4041114, 5934566, 3395679, 3487340, 2487634, 2233484]⟩,
⟨45067,91989787613,14243612048,0,61995776,0,61995776,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 111751047, 98102844, 154879848, 154879848, 154879848, 154879848, 98102844, 98102844, 98102844, 98102844, 69255301, 115463910, 112196064, 155287811, 169722927],[4108845, 4108845, 4108845, 4108845, 4108845, 3700342, 3700342, 3200986, 3700342, 3700342, 3522805, 4041114, 2489682, 2489682, 2489682, 2489682, 4041114, 4041114, 4041114, 4041114, 5801204, 3395679, 3507332, 2482889, 2242506]⟩]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 101997506790981492 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 ![5000000000000,1490000000000,0,0] 101997506790981492 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 101997506790981492 ≤ 104343770080381332 := by decide +kernel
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
  | none => ![1033467001588,95734414698,16738599524,547651303]
  | some i => match i.val with
    | 1 => ![440467756696,130328854160,16768606487,407869623]
    | 3 => ![440467756696,130328854160,16768606487,407869623]
    | 4 => ![440467756696,130328854160,16768606487,407869623]
    | 5 => ![1118581203348,95512108128,16738599524,518037687]
    | 7 => ![1220809220748,97675666444,17658533624,486616843]
    | 9 => ![1135073950428,96630828128,16824843553,513392810]
    | 10 => ![1172989103097,99809917560,18802650302,500014839]
    | 12 => ![1045070303097,95646219658,17572707824,543614307]
    | 13 => ![1377888252128,95512108128,16738599524,515549274]
    | 15 => ![1108680191928,95512108128,16738599524,521482535]
    | 16 => ![1184404538908,97092723766,16738599524,515549274]
    | 17 => ![1197915428568,95512108128,16763371210,515549274]
    | 18 => ![1198529103097,96286163094,17920531297,492859187]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 103936882, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816083, 91816083, 91816083, 91816083, 67271617, 103936882, 103936882, 155690054, 169722927],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 4564890, 4330601, 3245655, 3245655, 3245655, 3245655, 4330601, 4330601, 4330601, 4330601, 5981255, 3794498, 3794498, 2476190, 2242506]⟩,
⟨49888,97570707889,13558952330,0,61995776,0,61995776,[117385455, 117385455, 117385455, 117385455, 117385455, 119311703, 119311703, 128891475, 119311703, 119311703, 92164539, 95125198, 127734193, 127734193, 127734193, 127734193, 95125198, 95125198, 95125198, 95125198, 68863654, 108080594, 105021710, 155998844, 170745076],[3341879, 3341879, 3341879, 3341879, 3341879, 3287947, 3287947, 3019729, 3287947, 3287947, 4313002, 4166986, 3052131, 3052131, 3052131, 3052131, 4166986, 4166986, 4166986, 4166986, 5836752, 3650424, 3756779, 2471048, 2226805]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 87981922, 92039111, 121937352, 121937352, 121937352, 121937352, 92039111, 92039111, 92039111, 92039111, 67528464, 106079561, 104009997, 155739872, 169791817],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 4524253, 4319337, 3214433, 3214433, 3214433, 3214433, 4319337, 4319337, 4319337, 4319337, 5957942, 3719998, 3791955, 2475361, 2241359]⟩,
⟨58946,99809137557,18801603946,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 89831621, 99144979, 124500917, 124500917, 124500917, 124500917, 99144979, 99144979, 99144979, 99144979, 68118931, 109436783, 106339515, 155854398, 170969511],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 4430830, 3997061, 3142658, 3142658, 3142658, 3142658, 3997061, 3997061, 3997061, 3997061, 5904348, 3603270, 3710960, 2473454, 2224094]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103936882, 104920500, 155468006, 170649714],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 4776298, 4330601, 3384816, 3384816, 3384816, 3384816, 4330601, 4330601, 4330601, 4330601, 6085166, 3794498, 3760298, 2479888, 2227957]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 99827671, 91816082, 138354808, 138354808, 138354808, 138354808, 91816082, 91816082, 91816082, 91816082, 71309909, 103936882, 103936882, 156473317, 169722927],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 3968202, 4330601, 2810456, 2810456, 2810456, 2810456, 4330601, 4330601, 4330601, 4330601, 5630909, 3794498, 3794498, 2463147, 2242506]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816083, 91816083, 91816083, 67117425, 103936882, 103936882, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 4591737, 4330601, 3264398, 3264398, 3264398, 3264398, 4330601, 4330601, 4330601, 4330601, 5995250, 3794498, 3794498, 2476688, 2242506]⟩,
⟨48940,96986666722,14028681761,0,61995776,0,61995776,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 106964169, 103936882, 155888880, 169722927],[3448609, 3448609, 3448609, 3448609, 3448609, 3476044, 3476044, 3207734, 3476044, 3476044, 4402703, 4330601, 3121048, 3121048, 3121048, 3121048, 4330601, 4330601, 4330601, 4330601, 5888211, 3689241, 3794498, 2472879, 2242506]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103936882, 103936882, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 4369412, 4330601, 3095471, 3095471, 3095471, 3095471, 4330601, 4330601, 4330601, 4330601, 5869114, 3794498, 3794498, 2472200, 2242506]⟩,
⟨50132,96178577186,13861261203,0,61995776,0,61995776,[115243120, 115243120, 115243120, 115243120, 115243120, 117805260, 117805260, 130806291, 117805260, 117805260, 91077589, 96068831, 126227750, 126227750, 126227750, 126227750, 96068831, 96068831, 96068831, 96068831, 68516674, 105419464, 105331061, 155931544, 171033361],[3401861, 3401861, 3401861, 3401861, 3401861, 3330125, 3330125, 2976218, 3330125, 3330125, 4367900, 4127096, 3094309, 3094309, 3094309, 3094309, 4127096, 4127096, 4127096, 4127096, 5868246, 3742949, 3746023, 2472169, 2223323]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 83025006, 91816083, 115067381, 115067381, 115067381, 115067381, 91816083, 91816083, 91816083, 91816083, 65946098, 103936882, 103936882, 155432958, 169722927],[3987474, 3987474, 3987474, 3987474, 3987474, 3700342, 3700342, 3313074, 3700342, 3700342, 4809964, 4330601, 3407499, 3407499, 3407499, 3407499, 4330601, 4330601, 4330601, 4330601, 6101567, 3794498, 3794498, 2480472, 2242506]⟩]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 102148933059522806 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 ![5000000000000,1490000000000,0,0] 102148933059522806 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 102148933059522806 ≤ 104495196348922646 := by decide +kernel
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
  | none => ![1049733903097,104938836246,16725880423,541474136]
  | some i => match i.val with
    | 1 => ![440467756696,134573645319,15810633139,407869623]
    | 3 => ![440467756696,134573645319,15810633139,407869623]
    | 4 => ![440467756696,134573645319,15810633139,407869623]
    | 5 => ![1071753428468,101412994168,15780626176,556599110]
    | 7 => ![1106444303097,102598358124,16752825976,522796982]
    | 9 => ![1021083371228,101412994168,15804868417,556599110]
    | 10 => ![1172989103097,103049876578,18106768807,492875578]
    | 12 => ![961308303097,101650983448,16426269976,589021304]
    | 13 => ![1379033388668,101412994168,15780626176,556599110]
    | 15 => ![1108680191928,101412994168,15780626176,556599110]
    | 16 => ![1197802868168,101800023358,16098039076,545563238]
    | 17 => ![1197915428568,101412994168,15780626176,556599110]
    | 18 => ![1139074703097,102531153608,18484719291,505003777]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243611, 151590853, 151590853, 151590853, 151590853, 83243611, 83243611, 83243611, 83243611, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5179716, 5179716, 5627159, 5179716, 5179716, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,134572865316,15809557427,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5179716, 5179716, 5627159, 5179716, 5179716, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,134572865316,15809557427,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 5179716, 5179716, 5627159, 5179716, 5179716, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,101315389719,14895264843,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 105096252, 105096252, 101191711, 105096252, 105096252, 110306180, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 70599892, 115463910, 112196064, 155548606, 169722927],[3831854, 3831854, 3831854, 3831854, 3831854, 3754187, 3754187, 3910542, 3754187, 3754187, 3573042, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5687429, 3395679, 3507332, 2478546, 2242506]⟩,
⟨49888,102501700104,12490662049,0,61995776,0,61995776,[106388808, 106388808, 106388808, 106388808, 106388808, 112458462, 112458462, 103796121, 112458462, 112458462, 111998577, 97770105, 183649250, 183649250, 183649250, 183649250, 97770105, 97770105, 97770105, 97770105, 71140145, 116643765, 113342526, 155653393, 170803149],[3709246, 3709246, 3709246, 3709246, 3709246, 3498209, 3498209, 3800448, 3498209, 3498209, 3514199, 4055180, 2070952, 2070952, 2070952, 2070952, 4055180, 4055180, 4055180, 4055180, 5644423, 3362645, 3467471, 2476801, 2226104]⟩,
⟨53272,101362192456,15803835715,0,61995776,0,61995776,[98181052, 98181052, 98181052, 98181052, 98181052, 105515182, 105515183, 97387662, 105515183, 105515183, 107834235, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 69810788, 115463910, 112196064, 155395552, 169722927],[4037808, 4037808, 4037808, 4037808, 4037808, 3739621, 3739621, 4071347, 3739621, 3739621, 3658990, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5750785, 3395679, 3507332, 2481095, 2242506]⟩,
⟨58946,102953531205,18105722451,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 117801668, 117801668, 108791990, 117801668, 117801668, 115244990, 102544656, 192149976, 192149976, 192149976, 192149976, 102544656, 102544656, 102544656, 102544656, 72176477, 117093137, 114907768, 155854398, 170969511],[3486773, 3486773, 3486773, 3486773, 3486773, 3330226, 3330226, 3625689, 3330226, 3330226, 3401809, 3853350, 1968282, 1968282, 1968282, 1968282, 3853350, 3853350, 3853350, 3853350, 5561928, 3350064, 3413048, 2473454, 2224094]⟩,
⟨51784,101319289063,13278923968,0,61995776,0,61995776,[92433427, 92433427, 92433427, 92433427, 92433427, 100653030, 100653030, 92900027, 100653030, 100653030, 104918082, 96060874, 174931743, 174931743, 174931743, 174931743, 96060874, 96060874, 96060874, 96060874, 68879883, 115467789, 112957437, 155214995, 170440309],[4299421, 4299421, 4299421, 4299421, 4299421, 3933313, 3933313, 4275855, 3933313, 3933313, 3760382, 4127433, 2176239, 2176239, 2176239, 2176239, 4127433, 4127433, 4127433, 4127433, 5835279, 3395571, 3480860, 2484101, 2230560]⟩,
⟨46746,101315389719,10688858393,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096252, 105096252, 115184120, 105096252, 105096252, 125296919, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75385293, 115463910, 112196064, 156476776, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3403513, 3754187, 3754187, 3120371, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5313001, 3395679, 3507332, 2463089, 2242506]⟩,
⟨49416,101315389719,12570013049,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 105096252, 105096252, 103964007, 105096252, 105096252, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3754187, 3754187, 3793554, 3754187, 3754187, 3510405, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5641651, 3395679, 3507332, 2476688, 2242506]⟩,
⟨48940,101725575654,13042936495,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 108767823, 108767823, 110654882, 108767823, 108767823, 116455533, 95414757, 179225016, 179225016, 179225016, 179225016, 95414757, 95414757, 95414757, 95414757, 72562912, 115849121, 112570372, 155929351, 170075608],[3403816, 3403816, 3403816, 3403816, 3403816, 3626529, 3626529, 3560918, 3626529, 3626529, 3367916, 4154745, 2124386, 2124386, 2124386, 2124386, 4154745, 4154745, 4154745, 4154745, 5531166, 3384894, 3494318, 2472205, 2236633]⟩,
⟨54848,101315389719,15445190180,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 110663331, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3560624, 3754187, 3754187, 3367762, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5531027, 3395679, 3507332, 2472200, 2242506]⟩,
⟨50132,102434415134,12496810333,0,61995776,0,61995776,[109526355, 109526355, 109526355, 109526355, 109526355, 115112641, 115112641, 106245856, 115112641, 115112641, 113590463, 104001130, 189391353, 189391353, 189391353, 189391353, 104001130, 104001130, 104001130, 104001130, 71648313, 116576846, 115385245, 155751956, 170884725],[3600156, 3600156, 3600156, 3600156, 3600156, 3405925, 3405925, 3714216, 3405925, 3405925, 3458850, 3792264, 2001600, 2001600, 2001600, 2001600, 3792264, 3792264, 3792264, 3792264, 5603971, 3364519, 3397882, 2475160, 2225118]⟩,
⟨51867,104938056243,16724826858,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 107845611, 107845611, 99538585, 107845611, 107845611, 109231947, 97587160, 182124324, 182124324, 182124324, 182124324, 97587160, 97587160, 97587160, 97587160, 70256971, 116582043, 113282551, 155482093, 170661373],[3921356, 3921356, 3921356, 3921356, 3921356, 3658594, 3658594, 3980423, 3658594, 3658594, 3610392, 4062913, 2089369, 2089369, 2089369, 2089369, 4062913, 4062913, 4062913, 4062913, 5714726, 3364373, 3469556, 2479653, 2227816]⟩]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 103590051924635500 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 ![5000000000000,1490000000000,0,0] 103590051924635500 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 103590051924635500 ≤ 105964916223051810 := by decide +kernel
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
  | none => ![780316195768,99178372715,15383060135,563869883]
  | some i => match i.val with
    | 1 => ![440467756696,136335265118,15413067098,407247638]
    | 3 => ![440467756696,136335265118,15413067098,407247638]
    | 4 => ![440467756696,136335265118,15413067098,407247638]
    | 5 => ![757044002008,99120201667,15407418494,582546299]
    | 7 => ![862941400797,101467880089,16723719730,516035745]
    | 9 => ![728151733688,103248843902,15407302376,606584156]
    | 10 => ![828644200797,107704006632,17055620152,529318099]
    | 12 => ![667831000797,99052860475,15826838435,663665206]
    | 13 => ![961643385788,99185443631,15383060135,562661329]
    | 15 => ![777269781648,99115902743,15383060135,566437377]
    | 16 => ![657279071008,100103126701,15383060135,674279555]
    | 17 => ![835221503588,101488469157,15407831821,562661329]
    | 18 => ![658163001208,99037537795,15805085435,673390425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,136334485115,15411991386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4925399, 4925399, 5350831, 4925399, 4925399, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,136334485115,15411991386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4925399, 4925399, 5350831, 4925399, 4925399, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,136334485115,15411991386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4925399, 4925399, 5350831, 4925399, 4925399, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,99011279782,15406395570,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586637, 96343500, 103936882, 103936882, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 104095281, 103936882, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3936119, 3936119, 4115485, 3794498, 3794498, 5165288, 4524036, 3010357, 3010357, 3010357, 3010357, 4524036, 4524036, 4524036, 4524036, 6213150, 3788990, 3794498, 2484127, 2242506]⟩,
⟨49888,101363453562,12737261042,0,61995776,0,61995776,[106535897, 106535897, 106535897, 106535897, 106535897, 112997616, 112997616, 104293745, 112997616, 112997616, 82686943, 92809921, 137865377, 137865377, 137865377, 137865377, 92809921, 92809921, 92809921, 92809921, 66463656, 108591583, 105518236, 155533343, 170703790],[3704132, 3704132, 3704132, 3704132, 3704132, 3479463, 3479463, 3782090, 3479463, 3479463, 4830069, 4280406, 2821204, 2821204, 2821204, 2821204, 4280406, 4280406, 4280406, 4280406, 6054590, 3632657, 3739515, 2478800, 2227304]⟩,
⟨53272,103248063899,15406269674,0,61995776,0,61995776,[89895233, 89895233, 89895233, 89895233, 89895233, 102033781, 102033781, 94174423, 102033781, 102033781, 76111210, 87986220, 126901543, 126901543, 126901543, 126901543, 87986220, 87986220, 87986220, 87986220, 64364526, 106964169, 103936882, 155126198, 169722927],[4427617, 4427617, 4427617, 4427617, 4427617, 3874946, 3874946, 4211489, 3874946, 3874946, 5262787, 4524036, 3075444, 3075444, 3075444, 3075444, 4524036, 4524036, 4524036, 4524036, 6259342, 3689241, 3794498, 2485580, 2242506]⟩,
⟨58946,107703226629,17054573796,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 110207858, 110207858, 101718874, 110207858, 110207858, 81013741, 93906877, 135075619, 135075619, 135075619, 135075619, 93906877, 93906877, 93906877, 93906877, 65929531, 108382314, 105877852, 155429745, 170618047],[3863622, 3863622, 3863622, 3863622, 3863622, 3576461, 3576461, 3888257, 3576461, 3576461, 4929581, 4225002, 2882466, 2882466, 2882466, 2882466, 4225002, 4225002, 4225002, 4225002, 6103071, 3639933, 3727012, 2480525, 2228339]⟩,
⟨51784,98943763669,13808954288,0,61995776,0,61995776,[82448217, 82448217, 82448217, 82448217, 82448217, 97127255, 97127256, 89645832, 97127255, 97127255, 73168443, 88097870, 121995017, 121995017, 121995017, 121995017, 88097870, 88097870, 88097870, 88097870, 63425125, 103966220, 104460206, 154943993, 170216014],[4844267, 4844267, 4844267, 4844267, 4844267, 4082355, 4082355, 4440214, 4082355, 4082355, 5482964, 4518397, 3212819, 3212819, 3212819, 3212819, 4518397, 4518397, 4518397, 4518397, 6355782, 3793478, 3776302, 2488614, 2234295]⟩,
⟨46746,99076665870,11171505399,0,61995776,0,61995776,[112282179, 112282179, 112282179, 112282179, 112282179, 103936882, 103936882, 111703805, 103936882, 103936882, 87502144, 87986220, 145893846, 145893846, 145893846, 145893846, 87986220, 87986220, 87986220, 87986220, 68000783, 104220269, 103936882, 155831483, 169722927],[3504338, 3504338, 3504338, 3504338, 3504338, 3794498, 3794498, 3524448, 3794498, 3794498, 4548485, 4524036, 2644903, 2644903, 2644903, 2644903, 4524036, 4524036, 4524036, 4524036, 5915072, 3784644, 3794498, 2473835, 2242506]⟩,
⟨49416,99062747331,13055230193,0,61995776,0,61995776,[95959160, 95959160, 95959160, 95959160, 95959160, 103223725, 103223725, 97861946, 103936882, 103936882, 78507434, 87986220, 130896810, 130896810, 130896810, 130896810, 87986220, 87986220, 87986220, 87986220, 65129458, 104087054, 103936882, 155274564, 169722927],[4131732, 4131732, 4131732, 4131732, 4131732, 3824644, 3824644, 4051298, 3794498, 3794498, 5097035, 4524036, 2974230, 2974230, 2974230, 2974230, 4524036, 4524036, 4524036, 4524036, 6180814, 3789276, 3794498, 2483109, 2242506]⟩,
⟨48940,99996056651,13402695502,0,61995776,0,61995776,[81145504, 81145504, 81145504, 81145504, 81145504, 96268953, 96268953, 88853641, 96268953, 96268953, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 105977733, 103936882, 154912120, 169722927],[4921744, 4921744, 4921744, 4921744, 4921744, 4118637, 4118637, 4480225, 4118637, 4118637, 5523942, 4524036, 3236850, 3236850, 3236850, 3236850, 4524036, 4524036, 4524036, 4524036, 6372652, 3723539, 3794498, 2489145, 2242506]⟩,
⟨54848,101487689154,15406805617,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 102212692, 103936882, 103936882, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 106964169, 103936882, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3794498, 3794498, 3867383, 3794498, 3794498, 4910496, 4524036, 2870717, 2870717, 2870717, 2870717, 4524036, 4524036, 4524036, 4524036, 6093773, 3689241, 3794498, 2480194, 2242506]⟩,
⟨50132,98928415685,13261498300,0,61995776,0,61995776,[81254640, 81254640, 81254640, 81254640, 81254640, 96340857, 96340858, 88920008, 96340857, 96340857, 72696788, 87986220, 121208619, 121208619, 121208619, 121208619, 87986220, 87986220, 87986220, 87986220, 63274561, 103936882, 104434554, 154914790, 170191844],[4915254, 4915254, 4915254, 4915254, 4915254, 4115597, 4115597, 4476873, 4115597, 4115597, 5520509, 4524036, 3234837, 3234837, 3234837, 3234837, 4524036, 4524036, 4524036, 4524036, 6371239, 3794498, 3777194, 2489101, 2234697]⟩,
⟨45067,99069542297,12892570579,0,61995776,0,61995776,[96335274, 96335274, 96335274, 96335274, 96335274, 103571885, 103571885, 98090664, 103936882, 103936882, 78656059, 87986220, 131144615, 131144615, 131144615, 131144615, 87986220, 87986220, 87986220, 87986220, 65176902, 104206652, 103936882, 155283766, 169722927],[4115833, 4115833, 4115833, 4115833, 4115833, 3809927, 3809927, 4041629, 3794498, 3794498, 5086754, 4524036, 2968789, 2968789, 2968789, 2968789, 4524036, 4524036, 4524036, 4524036, 6175943, 3785118, 3794498, 2482956, 2242506]⟩]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 98271894079511786 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 ![5000000000000,1490000000000,0,0] 98271894079511786 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 98271894079511786 ≤ 100618157368911626 := by decide +kernel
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
  | none => ![761162388408,90465454968,17609046357,611365155]
  | some i => match i.val with
    | 1 => ![440467756696,126471894021,17639053319,407247638]
    | 3 => ![440467756696,126471894021,17639053319,407247638]
    | 4 => ![440467756696,126471894021,17639053319,407247638]
    | 5 => ![757044002008,90336815524,17609046357,616974503]
    | 7 => ![894585000797,92863955194,19539696544,529131175]
    | 9 => ![729647131708,92689783491,17633288597,634986991]
    | 10 => ![828644200797,96821824019,19463941232,566231075]
    | 12 => ![687904200797,89975289194,19312723698,668345007]
    | 13 => ![1038635030448,91510075496,17609046357,562906695]
    | 15 => ![840442981908,91510075496,17609046357,562906695]
    | 16 => ![664404475388,90917801250,17609046357,688949956]
    | 17 => ![835221503588,91510075496,17633818042,562906695]
    | 18 => ![681565800797,90023128274,20038553186,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,90228769582,17354658001,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 104964984, 103936882, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 4168742, 4168742, 5502460, 3798494, 3798494, 5324960, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6213150, 3758751, 3794498, 2484127, 2242506]⟩,
⟨49888,92850467176,14581583690,0,61995776,0,61995776,[110442502, 110442502, 110442502, 110442502, 110442502, 110243929, 110243929, 83249405, 118546298, 118546298, 81922361, 84831171, 159345038, 159345038, 159345038, 159345038, 84831171, 84831171, 84831171, 84831171, 66956454, 109307591, 106213980, 155628926, 170782899],[3568302, 3568302, 3568302, 3568302, 3568302, 3575206, 3575206, 4796618, 3309377, 3309377, 4875542, 4702544, 2415325, 2415325, 2415325, 2415325, 4702544, 4702544, 4702544, 4702544, 6009861, 3607762, 3715325, 2477208, 2226348]⟩,
⟨53272,92689003488,17632255895,0,61995776,0,61995776,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 106964169, 103936882, 155130715, 169722927],[4418294, 4418294, 4418294, 4418294, 4418294, 4290448, 4290448, 5666190, 3922304, 3922304, 5426653, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6256952, 3689241, 3794498, 2485505, 2242506]⟩,
⟨58946,96821044016,19462894876,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 108382314, 106092869, 155429745, 170618047],[3863622, 3863622, 3863622, 3863622, 3863622, 3825881, 3825881, 5111460, 3531644, 3531644, 5083339, 4724516, 2426881, 2426881, 2426881, 2426881, 4724516, 4724516, 4724516, 4724516, 6103071, 3639933, 3719536, 2480525, 2228339]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 104023342, 105946327, 155004626, 170266197],[4696883, 4696883, 4696883, 4696883, 4696883, 4515840, 4515840, 5939392, 4110947, 4110947, 5588760, 4751101, 2447280, 2447280, 2447280, 2447280, 4751101, 4751101, 4751101, 4751101, 6323689, 3791491, 3724631, 2487605, 2233459]⟩,
⟨46746,91495751294,12805876573,0,61995776,0,61995776,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 106964169, 103936882, 156064044, 169722927],[3038348, 3038348, 3038348, 3038348, 3038348, 3796156, 3796156, 4217067, 3297309, 3297309, 4475364, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5806241, 3689241, 3794498, 2469962, 2242506]⟩,
⟨49416,91495751294,14685154331,0,61995776,0,61995776,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 106964169, 103936882, 155465385, 169722927],[3802046, 3802046, 3802046, 3802046, 3802046, 3796156, 3796156, 5050186, 3487787, 3487787, 5043522, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6086393, 3689241, 3794498, 2479932, 2242506]⟩,
⟨48940,90810878829,15313313680,0,61995776,0,61995776,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 106077716, 103936882, 154933643, 169722927],[4869427, 4869427, 4869427, 4869427, 4869427, 4654664, 4654664, 6099524, 4223399, 4223399, 5680020, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6361260, 3720062, 3794498, 2488787, 2242506]⟩,
⟨54848,91495751294,17632791838,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 106964169, 103936882, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3796156, 3796156, 5077301, 3507195, 3507195, 5061142, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6093773, 3689241, 3794498, 2480194, 2242506]⟩,
⟨50132,89690933115,15276270938,0,61995776,0,61995776,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 103936882, 106802258, 154985480, 170250351],[4743422, 4743422, 4743422, 4743422, 4743422, 4550064, 4550064, 5982584, 4139591, 4139591, 5613376, 4595821, 2458565, 2458565, 2458565, 2458565, 4595821, 4595821, 4595821, 4595821, 6333823, 3794498, 3694871, 2487923, 2233723]⟩,
⟨45067,90357653669,14555074908,0,61995776,0,61995776,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 105211352, 103936882, 155225910, 169722927],[4221783, 4221783, 4221783, 4221783, 4221783, 4130841, 4130841, 5477848, 3782476, 3782476, 5311062, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6206566, 3750185, 3794498, 2483920, 2242506]⟩]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 96692555347177856 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 ![5000000000000,1490000000000,0,0] 96692555347177856 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 96692555347177856 ≤ 99038818636577696 := by decide +kernel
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
  | none => ![1049733914139,104938836246,16725880423,541474136]
  | some i => match i.val with
    | 1 => ![440467767739,134573645319,15810633139,407869623]
    | 3 => ![440467767739,134573645319,15810633139,407869623]
    | 4 => ![440467767739,134573645319,15810633139,407869623]
    | 5 => ![1071753444445,101412994168,15780626203,556599109]
    | 7 => ![1106444314139,102598358124,16752826003,522796981]
    | 9 => ![1021083387205,101412994168,15804868417,556599109]
    | 10 => ![1172989114139,103049876578,18106768807,493471967]
    | 12 => ![961308314139,101665010211,20233040022,589021304]
    | 13 => ![1379033404645,101412994168,15780626203,556599109]
    | 15 => ![1108680207905,101412994168,15780626203,556599109]
    | 16 => ![1211622321725,101640420011,15961190503,550321365]
    | 17 => ![1197915444545,101412994168,15780626203,556599109]
    | 18 => ![1139503114139,102514383564,21286527382,505766871]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2863339,100334165,3946792,[64841801, 64841801, 64841801, 64841801, 64841801, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5179716, 5179716, 5627159, 5179716, 5179716, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,134572865316,15809557427,135946601,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5179716, 5179716, 5627159, 5179716, 5179716, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,134572865316,15809557427,135946601,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 5179716, 5179716, 5627159, 5179716, 5179716, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,101315389719,14895264843,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 105096251, 105096251, 101191711, 105096251, 105096251, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463910, 112196064, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3754187, 3754187, 3910542, 3754187, 3754187, 3573042, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5687429, 3395679, 3507332, 2583548, 2356776]⟩,
⟨49888,102501700104,12490662049,0,61995776,0,61995776,[106388808, 106388808, 106388808, 106388808, 106388808, 112458462, 112458462, 103796121, 112458462, 112458462, 111998577, 97770105, 183649250, 183649250, 183649250, 183649250, 97770105, 97770105, 97770105, 97770105, 71140145, 116643765, 113342526, 149347966, 163941182],[3709246, 3709246, 3709246, 3709246, 3709246, 3498209, 3498209, 3800448, 3498209, 3498209, 3514199, 4055180, 2070952, 2070952, 2070952, 2070952, 4055180, 4055180, 4055180, 4055180, 5644423, 3362645, 3467471, 2581803, 2338787]⟩,
⟨53272,101362192456,15803835715,0,61995776,0,61995776,[98181052, 98181052, 98181052, 98181052, 98181052, 105515182, 105515183, 97387662, 105515183, 105515183, 107834235, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69810788, 115463910, 112196064, 149090125, 162860960],[4037808, 4037808, 4037808, 4037808, 4037808, 3739621, 3739621, 4071347, 3739621, 3739621, 3658990, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5750785, 3395679, 3507332, 2586097, 2356776]⟩,
⟨58946,102953531205,18105722451,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 117801668, 117801668, 108791990, 117801668, 117801668, 115244990, 102544656, 192149976, 192149976, 192149976, 192149976, 102544656, 102544656, 102544656, 102544656, 72176477, 117093137, 114907768, 149548971, 164107544],[3486773, 3486773, 3486773, 3486773, 3486773, 3330226, 3330226, 3625689, 3330226, 3330226, 3401809, 3853350, 1968282, 1968282, 1968282, 1968282, 3853350, 3853350, 3853350, 3853350, 5561928, 3350064, 3413048, 2578456, 2336017]⟩,
⟨51784,101319289063,13278923968,0,61995776,0,61995776,[92433427, 92433427, 92433427, 92433427, 92433427, 100653030, 100653030, 92900027, 100653030, 100653030, 104918082, 96060874, 174931743, 174931743, 174931743, 174931743, 96060874, 96060874, 96060874, 96060874, 68879883, 115467789, 117446963, 148909568, 163578342],[4299421, 4299421, 4299421, 4299421, 4299421, 3933313, 3933313, 4275855, 3933313, 3933313, 3760382, 4127433, 2176239, 2176239, 2176239, 2176239, 4127433, 4127433, 4127433, 4127433, 5835279, 3395571, 3340157, 2589103, 2344830]⟩,
⟨46746,101315389719,10688858393,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096251, 115184120, 105096251, 105096251, 125296919, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75385293, 115463910, 112196064, 150171349, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3403513, 3754187, 3754187, 3120371, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5313001, 3395679, 3507332, 2568091, 2356776]⟩,
⟨49416,101315389719,12570013049,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 105096252, 105096252, 103964007, 105096252, 105096252, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3754187, 3754187, 3793554, 3754187, 3754187, 3510405, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5641651, 3395679, 3507332, 2581690, 2356776]⟩,
⟨48940,101622273787,13064424421,0,61995776,0,61995776,[116502109, 116502109, 116502109, 116502109, 116502109, 107843169, 107843169, 111692392, 107843169, 107843169, 117129727, 94922495, 178300362, 178300362, 178300362, 178300362, 94922495, 94922495, 94922495, 94922495, 72778131, 115683042, 112408994, 149665667, 163061587],[3366611, 3366611, 3366611, 3366611, 3366611, 3658679, 3658679, 3524844, 3658679, 3658679, 3349039, 4175554, 2135554, 2135554, 2135554, 2135554, 4175554, 4175554, 4175554, 4175554, 5514034, 3389544, 3499929, 2576512, 2353435]⟩,
⟨54848,101315389719,15445190180,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 110663331, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3560624, 3754187, 3754187, 3367762, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5531027, 3395679, 3507332, 2577202, 2356776]⟩,
⟨50132,102417664369,12500463816,0,61995776,0,61995776,[109567546, 109567546, 109567546, 109567546, 109567546, 114962705, 114962705, 106278017, 114962705, 114962705, 113611362, 104020265, 189426199, 189426199, 189426199, 189426199, 104020265, 104020265, 104020265, 104020265, 71654984, 116560186, 118689283, 149447823, 164023829],[3598724, 3598724, 3598724, 3598724, 3598724, 3411138, 3411138, 3713098, 3411138, 3411138, 3458123, 3791598, 2001179, 2001179, 2001179, 2001179, 3791598, 3791598, 3791598, 3791598, 5603440, 3364985, 3305374, 2580140, 2337411]⟩,
⟨51867,104938056243,16724826858,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 107845611, 107845611, 99538585, 107845611, 107845611, 109231947, 97587160, 182124324, 182124324, 182124324, 182124324, 97587160, 97587160, 97587160, 97587160, 70256971, 116582043, 113282551, 149176666, 163799406],[3921356, 3921356, 3921356, 3921356, 3921356, 3658594, 3658594, 3980423, 3658594, 3658594, 3610392, 4062913, 2089369, 2089369, 2089369, 2089369, 4062913, 4062913, 4062913, 4062913, 5714726, 3364373, 3469556, 2584655, 2341148]⟩]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 101547396459715133 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 ![5000000000000,1490000000000,0,0] 101547396459715133 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 101547396459715133 ≤ 103922260758131443 := by decide +kernel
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
  | none => ![1049637019480,99800711498,15780626202,570438772]
  | some i => match i.val with
    | 1 => ![440467767738,134573645319,15810633139,406690668]
    | 3 => ![440467767738,134573645319,15810633139,406690668]
    | 4 => ![440467767738,134573645319,15810633139,406690668]
    | 5 => ![1071753482780,99800711498,15780626202,560823016]
    | 7 => ![1152218251754,101065153190,16817688102,525838559]
    | 9 => ![1085462677380,101362972459,15804868417,556599109]
    | 10 => ![1172989051754,103783625524,17923234380,516830124]
    | 12 => ![1015281851754,100048744881,19439145813,588285625]
    | 13 => ![1379033442980,99800714498,15780626202,556599109]
    | 15 => ![1108680246240,99800711498,15780626202,556599109]
    | 16 => ![1211622360060,100028137341,15961190502,550321365]
    | 17 => ![1197915482880,99800711498,15805397862,556599109]
    | 18 => ![1162493851754,100543736702,18565076597,522284529]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2863339,100334165,3946792,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6053900, 6053900, 6053900, 6053900, 6053900, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,134572865316,15809557427,135946600,2863339,100334165,3946792,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6053900, 6053900, 6053900, 6053900, 6053900, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,134572865316,15809557427,135946600,2863339,100334165,3946792,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6053900, 6053900, 6053900, 6053900, 6053900, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,99703107048,15252924519,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 96358436, 104400062, 104400062, 109479449, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70335979, 115463910, 112196064, 149191991, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4114854, 3778393, 3778393, 3601787, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5708437, 3395679, 3507332, 2584400, 2356776]⟩,
⟨49888,100968564129,12822813103,0,61995776,0,61995776,[110790143, 110790143, 110790143, 110790143, 110790143, 110945094, 110945094, 102399323, 110945094, 110945094, 113404935, 98003421, 184087507, 184087507, 184087507, 184087507, 98003421, 98003421, 98003421, 98003421, 71589088, 116722481, 113419014, 149435042, 164013251],[3556215, 3556215, 3556215, 3556215, 3556215, 3550827, 3550827, 3859493, 3550827, 3550827, 3465301, 4045317, 2065659, 2065659, 2065659, 2065659, 4045317, 4045317, 4045317, 4045317, 5608686, 3360441, 3464811, 2580353, 2337587]⟩,
⟨53272,101362192456,15803835715,0,61995776,0,61995776,[104371361, 104371361, 104371361, 104371361, 104371361, 105515182, 105515182, 97387662, 105515182, 105515182, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463910, 112196064, 149233401, 162860960],[3779391, 3779391, 3779391, 3779391, 3779391, 3739621, 3739621, 4071347, 3739621, 3739621, 3578533, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5691442, 3395679, 3507332, 2583711, 2356776]⟩,
⟨58946,103782845521,17922188024,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 112634626, 112634626, 103958716, 112634626, 112634626, 114418259, 101884460, 190771552, 190771552, 190771552, 190771552, 101884460, 101884460, 101884460, 101884460, 71912565, 118031860, 114691336, 149497783, 164065178],[3486773, 3486773, 3486773, 3486773, 3486773, 3492084, 3492084, 3793738, 3492084, 3492084, 3430068, 3881258, 1984930, 1984930, 1984930, 1984930, 3881258, 3881258, 3881258, 3881258, 5582936, 3323781, 3420573, 2579308, 2336722]⟩,
⟨51784,99703107048,13639528604,0,61995776,0,61995776,[97623187, 97623187, 97623187, 97623187, 97623187, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463911, 116510767, 149021412, 163670910],[4061390, 4061390, 4061390, 4061390, 4061390, 3969092, 3969092, 4315311, 3969092, 3969092, 3697576, 4131016, 2139864, 2139864, 2139864, 2139864, 4131016, 4131016, 4131016, 4131016, 5782940, 3395679, 3366369, 2587241, 2343288]⟩,
⟨46746,99703107048,11036450797,0,61995776,0,61995776,[115184121, 115184121, 115184121, 115184121, 115184121, 105096251, 105096251, 115184121, 105096251, 105096251, 124470188, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 75121380, 115463911, 112196064, 150120161, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3403513, 3754187, 3754187, 3143518, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5331256, 3395679, 3507332, 2568944, 2356776]⟩,
⟨49416,99703107048,12917297286,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 105096251, 105096251, 99130733, 105096251, 105096251, 111280941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70911059, 115463910, 112196064, 149303532, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3754187, 3754187, 3997663, 3754187, 3754187, 3539150, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5662659, 3395679, 3507332, 2582543, 2356776]⟩,
⟨48940,100009991116,13399796979,0,61995776,0,61995776,[116502109, 116502109, 116502109, 116502109, 116502109, 107843169, 107843169, 106859117, 107843169, 107843169, 116302996, 94922495, 178300362, 178300362, 178300362, 178300362, 94922495, 94922495, 94922495, 94922495, 72514218, 115683042, 112408994, 149614479, 163061587],[3366611, 3366611, 3366611, 3366611, 3366611, 3658679, 3658679, 3692894, 3658679, 3658679, 3372186, 4175554, 2135554, 2135554, 2135554, 2135554, 4175554, 4175554, 4175554, 4175554, 5535042, 3389544, 3499929, 2577365, 2353435]⟩,
⟨54848,99703107048,15804371658,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 105830057, 105096252, 105096252, 115634293, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72300752, 115463910, 112196064, 149573076, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3728673, 3754187, 3754187, 3390909, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5552035, 3395679, 3507332, 2578054, 2356776]⟩,
⟨50132,100446706686,12930346263,0,61995776,0,61995776,[111778182, 111778182, 111778182, 111778182, 111778182, 111752207, 111752207, 103170765, 111752207, 111752207, 113906233, 104290244, 189917844, 189917844, 189917844, 189917844, 104290244, 104290244, 104290244, 104290244, 71749114, 116203463, 115480025, 149466081, 164038940],[3521862, 3521862, 3521862, 3521862, 3521862, 3522765, 3522765, 3826883, 3522765, 3522765, 3447871, 3782211, 1995241, 1995241, 1995241, 1995241, 3782211, 3782211, 3782211, 3782211, 5595947, 3374973, 3395228, 2579836, 2337159]⟩,
⟨45067,99703107048,12771666354,0,61995776,0,61995776,[100926588, 100926588, 100926588, 100926588, 100926588, 102601107, 102601107, 94698049, 102601107, 102601107, 108400497, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69991552, 115463910, 112196064, 149125186, 162860960],[3921749, 3921749, 3921749, 3921749, 3921749, 3850964, 3850964, 4185042, 3850964, 3850964, 3639301, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5735855, 3395679, 3507332, 2585513, 2356776]⟩]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 100809844148896278 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 ![5000000000000,1490000000000,0,0] 100809844148896278 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 100809844148896278 ≤ 103156107438296118 := by decide +kernel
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
  | none => ![750447978545,91082955362,17609046382,618531167]
  | some i => match i.val with
    | 1 => ![440467767738,126471894021,17639053319,407247638]
    | 3 => ![440467767738,126471894021,17639053319,407247638]
    | 4 => ![440467767738,126471894021,17639053319,407247638]
    | 5 => ![757044017985,91082956354,17609046382,614119583]
    | 7 => ![929371011839,93658937372,18641289682,526918103]
    | 9 => ![729647147685,92689783491,17633288597,634986991]
    | 10 => ![828644211839,96821824019,19463941232,566231075]
    | 12 => ![687904211839,89833768671,19312707210,668345007]
    | 13 => ![1038635046425,91510075496,17609046382,562808007]
    | 15 => ![840442997885,91510075496,17609046382,562808007]
    | 16 => ![664404491365,91137372984,17609046382,688949956]
    | 17 => ![835221519565,91510075496,17633818042,562808007]
    | 18 => ![681565811839,89844838224,20476415066,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411047, 115463910, 112196064, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 115463910, 112196064, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,91040126006,17174671277,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68872021, 115463910, 112196064, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 4149452, 4149452, 5502460, 3798494, 3798494, 3883127, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5835993, 3395679, 3507332, 2589129, 2356776]⟩,
⟨49888,93645933271,14409247442,0,61995776,0,61995776,[114737112, 114737112, 114737112, 114737112, 114737112, 113962803, 113962803, 85860992, 122265171, 122265171, 110247266, 87885073, 165081420, 165081420, 165081420, 165081420, 87885073, 87885073, 87885073, 87885073, 71555742, 116716634, 113413333, 149428574, 164007897],[3418982, 3418982, 3418982, 3418982, 3418982, 3445904, 3445904, 4641297, 3205255, 3205255, 3575090, 4529144, 2319799, 2319799, 2319799, 2319799, 4529144, 4529144, 4529144, 4529144, 5611340, 3360605, 3465009, 2580461, 2337676]⟩,
⟨53272,92689003488,17632255895,0,61995776,0,61995776,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68445357, 115463910, 112196064, 148825288, 162860960],[4418294, 4418294, 4418294, 4418294, 4418294, 4290448, 4290448, 5666190, 3922304, 3922304, 3939626, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5874719, 3395679, 3507332, 2590507, 2356776]⟩,
⟨58946,96821044016,19462894876,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 117682694, 114352051, 149124318, 163756080],[3863622, 3863622, 3863622, 3863622, 3863622, 3825881, 3825881, 5111460, 3531644, 3531644, 3745946, 4384521, 2230248, 2230248, 2230248, 2230248, 4384521, 4384521, 4384521, 4384521, 5736211, 3333557, 3432370, 2585527, 2341870]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 115508895, 114205509, 148699199, 163404230],[4696883, 4696883, 4696883, 4696883, 4696883, 4515840, 4515840, 5939392, 4110947, 4110947, 4025711, 4414517, 2244214, 2244214, 2244214, 2244214, 4414517, 4414517, 4414517, 4414517, 5933725, 3394420, 3437465, 2592607, 2347729]⟩,
⟨46746,91495751294,12805876573,0,61995776,0,61995776,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 115463910, 112196064, 149758617, 162860960],[3038348, 3038348, 3038348, 3038348, 3038348, 3796156, 3796156, 4217067, 3297309, 3297309, 3392493, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5475886, 3395679, 3507332, 2574964, 2356776]⟩,
⟨49416,91495751294,14685154331,0,61995776,0,61995776,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70170826, 115463910, 112196064, 149159958, 162860960],[3802046, 3802046, 3802046, 3802046, 3802046, 3796156, 3796156, 5050186, 3487787, 3487787, 3725933, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5721584, 3395679, 3507332, 2584934, 2356776]⟩,
⟨48940,91040126006,15265627742,0,61995776,0,61995776,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 115463910, 112196064, 148628216, 162860960],[4869427, 4869427, 4869427, 4869427, 4869427, 4654664, 4654664, 6099524, 4223399, 4223399, 4074173, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5966942, 3395679, 3507332, 2593789, 2356776]⟩,
⟨54848,91495751294,17632791838,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70089513, 115463910, 112196064, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3796156, 3796156, 5077301, 3507195, 3507195, 3734789, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5728057, 3395679, 3507332, 2585196, 2356776]⟩,
⟨50132,89690933115,15276270938,0,61995776,0,61995776,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 115463910, 115577806, 148680053, 163388384],[4743422, 4743422, 4743422, 4743422, 4743422, 4550064, 4550064, 5982584, 4139591, 4139591, 4038782, 4428816, 2145423, 2145423, 2145423, 2145423, 4428816, 4428816, 4428816, 4428816, 5942684, 3395679, 3392490, 2592925, 2347993]⟩,
⟨45067,91040126006,14424837567,0,61995776,0,61995776,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68769300, 115463910, 112196064, 148888119, 162860960],[4288591, 4288591, 4288591, 4288591, 4288591, 4179260, 4179260, 5541879, 3828301, 3828301, 3896729, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5845316, 3395679, 3507332, 2589461, 2356776]⟩]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 96784952380748336 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 ![5000000000000,1490000000000,0,0] 96784952380748336 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 96784952380748336 ≤ 99131215670148176 := by decide +kernel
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
  | none => ![780316211744,99088441160,15383060160,563869883]
  | some i => match i.val with
    | 1 => ![440467767737,136335265118,15413067098,407247638]
    | 3 => ![440467767737,136335265118,15413067098,407247638]
    | 4 => ![440467767737,136335265118,15413067098,407247638]
    | 5 => ![757044017984,99044750421,15407418494,582546299]
    | 7 => ![862941411838,100106185753,16723719624,515432843]
    | 9 => ![728151749664,103248843902,15407302376,606584156]
    | 10 => ![828644211838,107704006632,17055620152,529318099]
    | 12 => ![667831011838,99401995708,15883734024,663665206]
    | 13 => ![961643401764,99095490417,15383060160,562711645]
    | 15 => ![777269797624,99081713718,15383060160,566047999]
    | 16 => ![657279086984,100322235796,15383060160,674279555]
    | 17 => ![835221519564,101488469157,15407831821,562711645]
    | 18 => ![658163017184,100245161104,15859559512,673390425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,136334485115,15411991386,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 4925399, 4925399, 5350831, 4925399, 4925399, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,136334485115,15411991386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 4925399, 4925399, 5350831, 4925399, 4925399, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,136334485115,15411991386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 4925399, 4925399, 5350831, 4925399, 4925399, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,99011279782,15406395570,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 96343500, 103936882, 103936882, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103358207, 100432974, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 3936119, 3936119, 4115485, 3794498, 3794498, 5165288, 4524036, 3010357, 3010357, 3010357, 3010357, 4524036, 4524036, 4524036, 4524036, 6213150, 3818959, 3942615, 2589129, 2356776]⟩,
⟨49888,100088926013,13013385062,0,61995776,0,61995776,[106535897, 106535897, 106535897, 106535897, 106535897, 112997616, 112997616, 104293745, 112997616, 112997616, 82686943, 92809921, 137865377, 137865377, 137865377, 137865377, 92809921, 92809921, 92809921, 92809921, 66463656, 104985620, 102014329, 149227916, 163841823],[3704132, 3704132, 3704132, 3704132, 3704132, 3479463, 3479463, 3782090, 3479463, 3479463, 4830069, 4280406, 2821204, 2821204, 2821204, 2821204, 4280406, 4280406, 4280406, 4280406, 6054590, 3758034, 3875768, 2583802, 2340442]⟩,
⟨53272,103248063899,15406269674,0,61995776,0,61995776,[89895233, 89895233, 89895233, 89895233, 89895233, 102033781, 102033781, 94174423, 102033781, 102033781, 76111210, 87986220, 126901543, 126901543, 126901543, 126901543, 87986220, 87986220, 87986220, 87986220, 64364526, 103358207, 100432974, 148820771, 162860960],[4427617, 4427617, 4427617, 4427617, 4427617, 3874946, 3874946, 4211489, 3874946, 3874946, 5262787, 4524036, 3075444, 3075444, 3075444, 3075444, 4524036, 4524036, 4524036, 4524036, 6259342, 3818959, 3942615, 2590582, 2356776]⟩,
⟨58946,107703226629,17054573796,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 110207858, 110207858, 101718874, 110207858, 110207858, 81013741, 93906877, 135075619, 135075619, 135075619, 135075619, 93906877, 93906877, 93906877, 93906877, 65929531, 105355710, 102373944, 149124318, 163756080],[3863622, 3863622, 3863622, 3863622, 3863622, 3576461, 3576461, 3888257, 3576461, 3576461, 4929581, 4225002, 2882466, 2882466, 2882466, 2882466, 4225002, 4225002, 4225002, 4225002, 6103071, 3745166, 3860566, 2585527, 2341870]⟩,
⟨51784,98943763669,13808954288,0,61995776,0,61995776,[82448217, 82448217, 82448217, 82448217, 82448217, 97127255, 97127256, 89645832, 97127255, 97127255, 73168443, 88097870, 121995017, 121995017, 121995017, 121995017, 88097870, 88097870, 88097870, 88097870, 63425125, 103966220, 101023780, 148638566, 163354047],[4844267, 4844267, 4844267, 4844267, 4844267, 4082355, 4082355, 4440214, 4082355, 4082355, 5482964, 4518397, 3212819, 3212819, 3212819, 3212819, 4518397, 4518397, 4518397, 4518397, 6355782, 3793478, 3917640, 2593616, 2348565]⟩,
⟨46746,99076665870,11171505399,0,61995776,0,61995776,[112282179, 112282179, 112282179, 112282179, 112282179, 103936882, 103936882, 111703805, 103936882, 103936882, 87502144, 87986220, 145893846, 145893846, 145893846, 145893846, 87986220, 87986220, 87986220, 87986220, 68000783, 103358207, 100432974, 149526056, 162860960],[3504338, 3504338, 3504338, 3504338, 3504338, 3794498, 3794498, 3524448, 3794498, 3794498, 4548485, 4524036, 2644903, 2644903, 2644903, 2644903, 4524036, 4524036, 4524036, 4524036, 5915072, 3818959, 3942615, 2578837, 2356776]⟩,
⟨49416,99062747331,13055230193,0,61995776,0,61995776,[95959160, 95959160, 95959160, 95959160, 95959160, 103223725, 103223725, 97861946, 103936882, 103936882, 78507434, 87986221, 130896810, 130896810, 130896810, 130896810, 87986221, 87986221, 87986221, 87986221, 65129458, 103358207, 100432974, 148969137, 162860960],[4131732, 4131732, 4131732, 4131732, 4131732, 3824644, 3824644, 4051298, 3794498, 3794498, 5097035, 4524036, 2974230, 2974230, 2974230, 2974230, 4524036, 4524036, 4524036, 4524036, 6180814, 3818959, 3942615, 2588111, 2356776]⟩,
⟨48940,98940526225,13622257459,0,61995776,0,61995776,[81145504, 81145504, 81145504, 81145504, 81145504, 96268953, 96268953, 88853641, 96268953, 96268953, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 103358206, 100432974, 148606693, 162860960],[4921744, 4921744, 4921744, 4921744, 4921744, 4118637, 4118637, 4480225, 4118637, 4118637, 5523942, 4524036, 3236850, 3236850, 3236850, 3236850, 4524036, 4524036, 4524036, 4524036, 6372652, 3818959, 3942615, 2594147, 2356776]⟩,
⟨54848,101487689154,15406805617,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 102212692, 103936882, 103936882, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103358207, 100432974, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3794498, 3794498, 3867383, 3794498, 3794498, 4910496, 4524036, 2870717, 2870717, 2870717, 2870717, 4524036, 4524036, 4524036, 4524036, 6093773, 3818959, 3942615, 2585196, 2356776]⟩,
⟨50132,98928415685,13261498300,0,61995776,0,61995776,[81254640, 81254640, 81254640, 81254640, 81254640, 96340857, 96340858, 88920008, 96340857, 96340857, 72696788, 87986220, 121208619, 121208619, 121208619, 121208619, 87986220, 87986220, 87986220, 87986220, 63274561, 103936882, 100995272, 148609363, 163329877],[4915254, 4915254, 4915254, 4915254, 4915254, 4115597, 4115597, 4476873, 4115597, 4115597, 5520509, 4524036, 3234837, 3234837, 3234837, 3234837, 4524036, 4524036, 4524036, 4524036, 6371239, 3794498, 3918845, 2594103, 2348967]⟩,
⟨45067,99069542297,12892570579,0,61995776,0,61995776,[96335274, 96335274, 96335274, 96335274, 96335274, 103571885, 103571885, 98090664, 103936882, 103936882, 78656059, 87986220, 131144615, 131144615, 131144615, 131144615, 87986220, 87986220, 87986220, 87986220, 65176902, 103358207, 100432974, 148978339, 162860960],[4115833, 4115833, 4115833, 4115833, 4115833, 3809927, 3809927, 4041629, 3794498, 3794498, 5086754, 4524036, 2968789, 2968789, 2968789, 2968789, 4524036, 4524036, 4524036, 4524036, 6175943, 3818959, 3942615, 2587958, 2356776]⟩]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 96225873351312066 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 ![5000000000000,1490000000000,0,0] 96225873351312066 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 96225873351312066 ≤ 98572136640711906 := by decide +kernel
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
  | none => ![749432617524,100161276492,17631702860,613125911]
  | some i => match i.val with
    | 1 => ![440467767737,126477461313,17637796881,407247638]
    | 3 => ![440467767737,126477461313,17637796881,407247638]
    | 4 => ![440467767737,126477461313,17637796881,407247638]
    | 5 => ![757044017984,91611160195,17607789944,608035155]
    | 7 => ![887256611838,92904378813,19550723367,528620817]
    | 9 => ![720549949944,92695743459,17632032159,634986991]
    | 10 => ![828644211838,98623087374,19065306081,560402243]
    | 12 => ![678807011838,91610454327,19116140035,668345007]
    | 13 => ![1032167127204,91611160195,17607789944,562711645]
    | 15 => ![835311898944,91611160195,17607789944,562711645]
    | 16 => ![655307293624,92503704352,17607789944,688890959]
    | 17 => ![835221519564,91611157195,17632561604,562711645]
    | 18 => ![672468611838,91610454327,19887866675,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126476681310,17636721169,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6106709, 6106709, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,126476681310,17636721169,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 65889449, 65889449, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6106709, 6106709, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,126476681310,17636721169,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 65889449, 65889449, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6106709, 6106709, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,91501391156,17072346823,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 96512506, 96512506, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 103358207, 100432974, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 4108341, 4108341, 5502460, 3798494, 3798494, 5324960, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6213150, 3818959, 3942615, 2589129, 2356776]⟩,
⟨49888,92890912259,14572821338,0,61995776,0,61995776,[109537769, 109537769, 109537769, 109537769, 109537769, 110433014, 110433014, 82699230, 117762854, 117762854, 81564847, 84875357, 159428035, 159428035, 159428035, 159428035, 84875357, 84875357, 84875357, 84875357, 66842327, 105716535, 102724558, 149301363, 163902611],[3599759, 3599759, 3599759, 3599759, 3599759, 3568632, 3568632, 4829339, 3331313, 3331313, 4896805, 4699916, 2413943, 2413943, 2413943, 2413943, 4699916, 4699916, 4699916, 4699916, 6020220, 3732620, 3845745, 2582579, 2339430]⟩,
⟨53272,92694963456,17630999457,0,61995776,0,61995776,[88956738, 88956738, 88956738, 88956738, 88956738, 92611081, 92611081, 70183738, 99940922, 99940922, 73432036, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64246140, 103358207, 100432974, 148797809, 162860960],[4475018, 4475018, 4475018, 4475018, 4475018, 4290448, 4290448, 5720556, 3963415, 3963415, 5461981, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6271496, 3818959, 3942615, 2590964, 2356776]⟩,
⟨58946,98622307371,19064259725,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 104166983, 104166983, 78298896, 111496824, 111496824, 78705424, 83032320, 155966114, 155966114, 155966114, 155966114, 83032320, 83032320, 83032320, 83032320, 65929531, 105094734, 102120355, 149124318, 163756080],[3863622, 3863622, 3863622, 3863622, 3863622, 3786497, 3786497, 5111460, 3531644, 3531644, 5083339, 4809529, 2471593, 2471593, 2471593, 2471593, 4809529, 4809529, 4809529, 4809529, 6103071, 3754240, 3871286, 2585527, 2341870]⟩,
⟨51784,91501391156,15469506137,0,61995776,0,61995776,[83803278, 83803278, 83803278, 83803278, 83803278, 88148495, 88148496, 67049877, 95478336, 95478336, 71395592, 83312175, 156453586, 156453586, 156453586, 156453586, 83312175, 83312175, 83312175, 83312175, 63596058, 103949432, 102212100, 148671720, 163381487],[4763677, 4763677, 4763677, 4763677, 4763677, 4515840, 4515840, 6001381, 4152058, 4152058, 5624088, 4792885, 2463476, 2463476, 2463476, 2463476, 4792885, 4792885, 4792885, 4792885, 6338234, 3794061, 3867408, 2593064, 2348108]⟩,
⟨46746,91501391156,12804660674,0,61995776,0,61995776,[127427973, 127427973, 127427973, 127427973, 127427973, 103936882, 103936882, 93578407, 118968840, 118968840, 88634349, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69099080, 103358207, 100432974, 149739080, 162860960],[3060705, 3060705, 3060705, 3060705, 3060705, 3794498, 3794498, 4241592, 3297547, 3297547, 4491301, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5815383, 3818959, 3942615, 2575290, 2356776]⟩,
⟨49416,91501391156,14683939510,0,61995776,0,61995776,[103124881, 103124881, 103124881, 103124881, 103124881, 103936882, 103936882, 78799500, 112209679, 112209679, 79030727, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66033375, 103358207, 100432974, 149144459, 162860960],[3828823, 3828823, 3828823, 3828823, 3828823, 3794498, 3794498, 5076832, 3506859, 3506859, 5060837, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6093645, 3818959, 3942615, 2585192, 2356776]⟩,
⟨48940,92427107941,14977120219,0,61995776,0,61995776,[80902094, 80902094, 80902094, 80902094, 80902094, 85636245, 85636245, 65285644, 92966086, 92966086, 70249159, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63230089, 103358207, 100432974, 148600737, 162860960],[4936221, 4936221, 4936221, 4936221, 4936221, 4654664, 4654664, 6164779, 4272518, 4272518, 5715348, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6375804, 3818959, 3942615, 2594246, 2356776]⟩,
⟨54848,91501391156,17631535400,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 78792714, 112200015, 112200015, 79026316, 77885203, 146297880, 146297880, 146297880, 146297880, 77885202, 77885203, 77885203, 77885203, 66031967, 103358206, 100432974, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3794498, 3794498, 5077301, 3507195, 3507195, 5061142, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6093773, 3818959, 3942615, 2585196, 2356776]⟩,
⟨50132,91501391156,14881394813,0,61995776,0,61995776,[83020754, 83020754, 83020754, 83020754, 83020754, 87470877, 87470877, 66574018, 94800718, 94800718, 71086370, 86088172, 155775968, 155775968, 155775968, 155775968, 86088172, 86088172, 86088172, 86088172, 63497347, 103949432, 103122155, 148652574, 163365641],[4810216, 4810216, 4810216, 4810216, 4810216, 4550064, 4550064, 6044573, 4180702, 4180702, 5648704, 4627786, 2474760, 2474760, 2474760, 2474760, 4627786, 4627786, 4627786, 4627786, 6348367, 3794061, 3828938, 2593383, 2348372]⟩,
⟨51867,100160496489,17630649295,0,61995776,0,61995776,[92522487, 92522487, 92522487, 92522487, 92522487, 95698805, 95698805, 72352099, 103028646, 103028646, 74841080, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64695940, 103358207, 100432974, 148885052, 162860960],[4294923, 4294923, 4294923, 4294923, 4294923, 4142738, 4142738, 5547947, 3832891, 3832891, 5350645, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6225319, 3818959, 3942615, 2589512, 2356776]⟩]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 95834653483319802 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 ![5000000000000,1490000000000,0,0] 95834653483319802 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 95834653483319802 ≤ 98209517781736112 := by decide +kernel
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
  | none => ![761162404384,90373245776,17609046383,611365155]
  | some i => match i.val with
    | 1 => ![440467767737,126471894021,17639053319,407247638]
    | 3 => ![440467767737,126471894021,17639053319,407247638]
    | 4 => ![440467767737,126471894021,17639053319,407247638]
    | 5 => ![757044017984,90263865484,17609046383,616974503]
    | 7 => ![932904083164,93739678058,18550008983,523180721]
    | 9 => ![729647147684,92689783491,17633288597,634986991]
    | 10 => ![828644211838,96821824019,19463941232,566231075]
    | 12 => ![687904211838,89989315955,19312706986,668345007]
    | 13 => ![1038635046424,91510075496,17609046383,562957009]
    | 15 => ![840442997884,91510075496,17609046383,562957009]
    | 16 => ![664404491364,90663606871,17609046383,688949956]
    | 17 => ![835221519564,91510075496,17633818042,562957009]
    | 18 => ![681565811838,90037155035,20038537322,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,90228769582,17354658001,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 103358207, 100432974, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 4168742, 4168742, 5502460, 3798494, 3798494, 5324960, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6213150, 3818959, 3942615, 2589129, 2356776]⟩,
⟨49888,93726725779,14391743896,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 83791786, 81269961, 152655738, 152655738, 152655738, 152655738, 81269961, 81269961, 81269961, 81269961, 67553218, 104500152, 101542600, 149439246, 163906474],[3403816, 3403816, 3403816, 3403816, 3403816, 3432771, 3432771, 4625522, 3194680, 3194680, 4764360, 4914343, 2526720, 2526720, 2526720, 2526720, 4914343, 4914343, 4914343, 4914343, 5955695, 3774913, 3895709, 2580283, 2339365]⟩,
⟨53272,92689003488,17632255895,0,61995776,0,61995776,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 103358207, 100432974, 148825288, 162860960],[4418294, 4418294, 4418294, 4418294, 4418294, 4290448, 4290448, 5666190, 3922304, 3922304, 5426653, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6256952, 3818959, 3942615, 2590507, 2356776]⟩,
⟨58946,96821044016,19462894876,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 105576990, 102588962, 149124318, 163756080],[3863622, 3863622, 3863622, 3863622, 3863622, 3825881, 3825881, 5111460, 3531644, 3531644, 5083339, 4724516, 2426881, 2426881, 2426881, 2426881, 4724516, 4724516, 4724516, 4724516, 6103071, 3737472, 3851477, 2585527, 2341870]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 104023342, 102442419, 148699199, 163404230],[4696883, 4696883, 4696883, 4696883, 4696883, 4515840, 4515840, 5939392, 4110947, 4110947, 5588760, 4751101, 2447280, 2447280, 2447280, 2447280, 4751101, 4751101, 4751101, 4751101, 6323689, 3791491, 3857672, 2592607, 2347729]⟩,
⟨46746,91495751294,12805876573,0,61995776,0,61995776,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 103358207, 100432974, 149758617, 162860960],[3038348, 3038348, 3038348, 3038348, 3038348, 3796156, 3796156, 4217067, 3297309, 3297309, 4475364, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5806241, 3818959, 3942615, 2574964, 2356776]⟩,
⟨49416,91495751294,14685154331,0,61995776,0,61995776,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 103358207, 100432974, 149159958, 162860960],[3802046, 3802046, 3802046, 3802046, 3802046, 3796156, 3796156, 5050186, 3487787, 3487787, 5043522, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6086393, 3818959, 3942615, 2584934, 2356776]⟩,
⟨48940,90616649900,15353715437,0,61995776,0,61995776,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 103358207, 100432974, 148628216, 162860960],[4869427, 4869427, 4869427, 4869427, 4869427, 4654664, 4654664, 6099524, 4223399, 4223399, 5680020, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6361260, 3818959, 3942615, 2593789, 2356776]⟩,
⟨54848,91495751294,17632791838,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 103358207, 100432974, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3796156, 3796156, 5077301, 3507195, 3507195, 5061142, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6093773, 3818959, 3942615, 2585196, 2356776]⟩,
⟨50132,89690933115,15276270938,0,61995776,0,61995776,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 103936882, 103298351, 148680053, 163388384],[4743422, 4743422, 4743422, 4743422, 4743422, 4550064, 4550064, 5982584, 4139591, 4139591, 5613376, 4595821, 2458565, 2458565, 2458565, 2458565, 4595821, 4595821, 4595821, 4595821, 6333823, 3794498, 3821490, 2592925, 2347993]⟩,
⟨45067,90357653669,14555074908,0,61995776,0,61995776,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 103358206, 100432974, 148920483, 162860960],[4221783, 4221783, 4221783, 4221783, 4221783, 4130841, 4130841, 5477848, 3782476, 3782476, 5311062, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6206566, 3818959, 3942615, 2588922, 2356776]⟩]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 94605096075389932 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 ![5000000000000,1490000000000,0,0] 94605096075389932 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 94605096075389932 ≤ 96951359364789772 := by decide +kernel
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
  | none => ![750447962568,91082955361,17609046357,618531167]
  | some i => match i.val with
    | 1 => ![440467756696,126471894021,17639053319,407247638]
    | 3 => ![440467756696,126471894021,17639053319,407247638]
    | 4 => ![440467756696,126471894021,17639053319,407247638]
    | 5 => ![757044002008,91082955361,17609046357,614119583]
    | 7 => ![932904067188,93739678058,18550008957,530091319]
    | 9 => ![729647131708,92689783491,17633288597,634986991]
    | 10 => ![828644200797,96821824019,19463941232,566231075]
    | 12 => ![687904200797,89975289192,19312723344,668345007]
    | 13 => ![1038635030448,91510075496,17609046357,562808007]
    | 15 => ![840442981908,91510075496,17609046357,562808007]
    | 16 => ![664404475388,91137372983,17609046357,688949956]
    | 17 => ![835221503588,91510075496,17633818042,562808007]
    | 18 => ![681565800797,90023128272,20476431200,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411047, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,91040126006,17174671277,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68872021, 115463910, 112196064, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 4149452, 4149452, 5502460, 3798494, 3798494, 3883127, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5835993, 3395679, 3507332, 2484127, 2242506]⟩,
⟨49888,93726725779,14391743896,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 110419630, 87556723, 164464656, 164464656, 164464656, 164464656, 87556723, 87556723, 87556723, 87556723, 71610764, 116605856, 113305690, 155744673, 170768441],[3403816, 3403816, 3403816, 3403816, 3403816, 3432771, 3432771, 4625522, 3194680, 3194680, 3569097, 4545728, 2330070, 2330070, 2330070, 2330070, 4545728, 4545728, 4545728, 4545728, 5606960, 3363707, 3468751, 2475281, 2226523]⟩,
⟨53272,92689003488,17632255895,0,61995776,0,61995776,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68445357, 115463910, 112196064, 155130715, 169722927],[4418294, 4418294, 4418294, 4418294, 4418294, 4290448, 4290448, 5666190, 3922304, 3922304, 3939626, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5874719, 3395679, 3507332, 2485505, 2242506]⟩,
⟨58946,96821044016,19462894876,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 117682694, 114352051, 155429745, 170618047],[3863622, 3863622, 3863622, 3863622, 3863622, 3825881, 3825881, 5111460, 3531644, 3531644, 3745946, 4384521, 2230248, 2230248, 2230248, 2230248, 4384521, 4384521, 4384521, 4384521, 5736211, 3333557, 3432370, 2480525, 2228339]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 115508895, 114205509, 155004626, 170266197],[4696883, 4696883, 4696883, 4696883, 4696883, 4515840, 4515840, 5939392, 4110947, 4110947, 4025711, 4414517, 2244214, 2244214, 2244214, 2244214, 4414517, 4414517, 4414517, 4414517, 5933725, 3394420, 3437465, 2487605, 2233459]⟩,
⟨46746,91495751294,12805876573,0,61995776,0,61995776,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 115463910, 112196064, 156064044, 169722927],[3038348, 3038348, 3038348, 3038348, 3038348, 3796156, 3796156, 4217067, 3297309, 3297309, 3392493, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5475886, 3395679, 3507332, 2469962, 2242506]⟩,
⟨49416,91495751294,14685154331,0,61995776,0,61995776,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70170826, 115463910, 112196064, 155465385, 169722927],[3802046, 3802046, 3802046, 3802046, 3802046, 3796156, 3796156, 5050186, 3487787, 3487787, 3725933, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5721584, 3395679, 3507332, 2479932, 2242506]⟩,
⟨48940,91040126006,15265627742,0,61995776,0,61995776,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 115463910, 112196064, 154933643, 169722927],[4869427, 4869427, 4869427, 4869427, 4869427, 4654664, 4654664, 6099524, 4223399, 4223399, 4074173, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5966942, 3395679, 3507332, 2488787, 2242506]⟩,
⟨54848,91495751294,17632791838,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 115463910, 112196064, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3796156, 3796156, 5077301, 3507195, 3507195, 3734789, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5728057, 3395679, 3507332, 2480194, 2242506]⟩,
⟨50132,89690933115,15276270938,0,61995776,0,61995776,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 115463910, 115577806, 154985480, 170250351],[4743422, 4743422, 4743422, 4743422, 4743422, 4550064, 4550064, 5982584, 4139591, 4139591, 4038782, 4428816, 2145423, 2145423, 2145423, 2145423, 4428816, 4428816, 4428816, 4428816, 5942684, 3395679, 3392490, 2487923, 2233723]⟩,
⟨45067,91040126006,14424837567,0,61995776,0,61995776,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68769300, 115463910, 112196064, 155193546, 169722927],[4288591, 4288591, 4288591, 4288591, 4288591, 4179260, 4179260, 5541879, 3828301, 3828301, 3896729, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5845316, 3395679, 3507332, 2484459, 2242506]⟩]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 98834579647493958 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 ![5000000000000,1490000000000,0,0] 98834579647493958 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 98834579647493958 ≤ 101180842936893798 := by decide +kernel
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
  | none => ![1049733769022,101858777836,17309857633,537226399]
  | some i => match i.val with
    | 1 => ![440467522995,130328854160,16768606487,407869623]
    | 3 => ![440467522995,130328854160,16768606487,407869623]
    | 4 => ![440467522995,130328854160,16768606487,407869623]
    | 5 => ![1071753231742,96614664498,16738598999,524964625]
    | 7 => ![1122748069396,97590289214,17870216609,500699870]
    | 9 => ![1015266781362,96812062082,16824843553,556419414]
    | 10 => ![1172989269396,99484474213,18874673728,477688528]
    | 12 => ![1012486208422,96833213482,19791065953,557967788]
    | 13 => ![1377888055402,96614664498,16738598999,515334365]
    | 15 => ![1108680326262,96614664498,16738598999,515334365]
    | 16 => ![1134474204042,97040765116,17233032899,501491613]
    | 17 => ![1197915231842,96614661498,16738598999,515334365]
    | 18 => ![1177697066582,97831119470,18938533393,475940937]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 146945236, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2621815, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,96513436084,15960503100,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095932, 122176627, 113095932, 113095932, 139630090, 103503337, 193518430, 193518430, 170456466, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 127199363, 123599381, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3476044, 3476044, 3207734, 3476044, 3476044, 2782452, 3812824, 1951754, 1951754, 2230291, 1951754, 3812824, 3812824, 3812824, 3812824, 5481119, 3067106, 3167899, 2391214, 2170225]⟩,
⟨49888,97490362040,13576359108,0,61995776,0,61995776,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 128573071, 124934210, 160946973, 176550692],[3654739, 3654739, 3654739, 3654739, 3654739, 3247841, 3247841, 2984285, 3247841, 3247841, 2727821, 3668001, 1910111, 1910111, 1910111, 1910111, 3668001, 3668001, 3668001, 3668001, 5417901, 3028644, 3130526, 2388649, 2156686]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 127214072, 123672496, 160622315, 175498601],[4061451, 4061451, 4061451, 4061451, 4061451, 3461479, 3461479, 3195063, 3461479, 3461479, 2842966, 3808484, 1997882, 1997882, 1997882, 1997882, 3808484, 3808484, 3808484, 3808484, 5551145, 3066694, 3165852, 2394055, 2169393]⟩,
⟨58946,99483694210,18873627372,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 129759383, 126086947, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 3151671, 3151671, 2827600, 3151671, 3151671, 2673998, 3603495, 1869084, 1869084, 1869084, 1869084, 3603495, 3603495, 3603495, 3603495, 5355686, 2999208, 3098251, 2386122, 2155169]⟩,
⟨51784,96513436084,14351212144,0,61995776,0,61995776,[97354388, 97354388, 97354388, 97354388, 97354388, 113095932, 113095932, 125833654, 113095932, 113095932, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 127199363, 127199363, 160613916, 176275037],[4072753, 4072753, 4072753, 4072753, 4072753, 3476044, 3476044, 3105343, 3476044, 3476044, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5554592, 3067106, 3067106, 2394195, 2160016]⟩,
⟨46746,96513436084,11724112718,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 127199363, 123599381, 161717649, 175429710],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 2494926, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5134958, 3067106, 3167899, 2375815, 2170225]⟩,
⟨49416,96513436084,13604349542,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095932, 122176627, 113095932, 113095932, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 127199363, 123599381, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3476044, 3476044, 3207734, 3476044, 3476044, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3067106, 3167899, 2389356, 2170225]⟩,
⟨48940,96940160995,14038355464,0,61995776,0,61995776,[109084021, 109084021, 109084021, 109084021, 109084021, 116436700, 116436700, 125785632, 116436700, 116436700, 142689947, 105281875, 197759197, 197759197, 197759197, 197759197, 105281875, 105281875, 105281875, 105281875, 74168403, 127799403, 124182439, 160982393, 175979081],[3615535, 3615535, 3615535, 3615535, 3615535, 3368443, 3368443, 3106688, 3368443, 3368443, 2715259, 3747733, 1900536, 1900536, 1900536, 1900536, 3747733, 3747733, 3747733, 3747733, 5403364, 3050305, 3151575, 2388059, 2163590]⟩,
⟨54848,96513436084,16514960907,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75156396, 127199362, 123599381, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3067106, 3167899, 2384868, 2170225]⟩,
⟨50132,97731469999,13522562220,0,61995776,0,61995776,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 128912106, 126194018, 161112952, 176688064],[3471034, 3471034, 3471034, 3471034, 3471034, 3142759, 3142759, 2813046, 3142759, 3142759, 2668954, 3597450, 1865239, 1865239, 1865239, 1865239, 3597450, 3597450, 3597450, 3597450, 5350614, 3019152, 3095254, 2385885, 2155027]⟩,
⟨51867,101857997833,17308804068,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 127863616, 124244835, 160726426, 176037871],[3921356, 3921356, 3921356, 3921356, 3921356, 3385001, 3385001, 3095874, 3385001, 3385001, 2806041, 3761748, 1969736, 1969736, 1969736, 1969736, 3761748, 3761748, 3761748, 3761748, 5508416, 3048508, 3149828, 2392322, 2162880]⟩]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 109057929505948461 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 ![5000000000000,1490000000000,0,0] 109057929505948461 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 109057929505948461 ≤ 111432793804364771 := by decide +kernel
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
  | none => ![1033467135920,95722742178,16738598999,547770847]
  | some i => match i.val with
    | 1 => ![440467522993,130328854160,16768606487,407869623]
    | 3 => ![440467522993,130328854160,16768606487,407869623]
    | 4 => ![440467522993,130328854160,16768606487,407869623]
    | 5 => ![1118581337680,95504211431,16738598999,518437399]
    | 7 => ![1207202469394,96600139685,18009755457,490429175]
    | 9 => ![1135074084760,96524676977,16824843553,513598509]
    | 10 => ![1172989269394,99809917560,18802650302,500014839]
    | 12 => ![1045070126800,95634547138,19755268481,543772095]
    | 13 => ![1377888055400,95504211431,16738598999,515334365]
    | 15 => ![1108680326260,95504211431,16738598999,521849571]
    | 16 => ![1156495984180,95742384669,17014964699,507597213]
    | 17 => ![1197915231840,95504211431,16763371210,515334365]
    | 18 => ![1206824869394,95954839983,18733337745,491354239]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841801, 64841801, 64841801, 64841801, 64841801, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 146945236, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2621815, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 170456466, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 127199362, 123599381, 160934387, 175429710],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 2732285, 3812824, 1940884, 1940884, 2230291, 1940884, 3812824, 3812824, 3812824, 3812824, 5423066, 3067106, 3167899, 2388858, 2170225]⟩,
⟨49888,96500342102,13790845084,0,61995776,0,61995776,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 146238012, 108076986, 202676590, 202676590, 202676590, 202676590, 108076986, 108076986, 108076986, 108076986, 75301030, 128742414, 125098761, 161202076, 176761828],[3378510, 3378510, 3378510, 3378510, 3378510, 3313706, 3313706, 2961919, 3313706, 3313706, 2637345, 3650549, 1841145, 1841145, 1841145, 1841145, 3650549, 3650549, 3650549, 3650549, 5318829, 3023903, 3125919, 2384401, 2154136]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 127274607, 123672496, 160984205, 175498601],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 2714616, 3803397, 1935825, 1935825, 1935825, 1935825, 3803397, 3803397, 3803397, 3803397, 5402620, 3064999, 3165852, 2388029, 2169393]⟩,
⟨58946,99809137557,18801603946,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 129671976, 126002014, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 2673998, 3603495, 1869084, 1869084, 1869084, 1869084, 3603495, 3603495, 3603495, 3603495, 5355686, 3001127, 3100629, 2386122, 2155169]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 127199362, 127157149, 160712339, 176356497],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 2811038, 3767736, 1973544, 1973544, 1973544, 1973544, 3767736, 3767736, 3767736, 3767736, 5514198, 3067106, 3068288, 2392556, 2159032]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77959187, 127199362, 123599381, 161717649, 175429710],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 2494926, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5134958, 3067106, 3167899, 2375815, 2170225]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 127199362, 123599381, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3067106, 3167899, 2389356, 2170225]⟩,
⟨48940,95641505447,14308490125,0,61995776,0,61995776,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 127534758, 123925283, 161048912, 175736783],[3541913, 3541913, 3541913, 3541913, 3541913, 3411119, 3411119, 3151254, 3411119, 3411119, 2691667, 3775007, 1918331, 1918331, 1918331, 1918331, 3775007, 3775007, 3775007, 3775007, 5376064, 3057715, 3158775, 2386951, 2166516]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 127199362, 123599381, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3067106, 3167899, 2384868, 2170225]⟩,
⟨50132,95854193842,13932011939,0,61995776,0,61995776,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 127833830, 125952042, 161200935, 176760884],[3379527, 3379527, 3379527, 3379527, 3379527, 3314421, 3314421, 2962541, 3314421, 3314421, 2637750, 3560051, 1841453, 1841453, 1841453, 1841453, 3560051, 3560051, 3560051, 3560051, 5319236, 3049342, 3102029, 2384420, 2154148]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503336, 190929770, 190929770, 190929770, 190929770, 103503336, 103503336, 103503336, 103503336, 72595376, 127199362, 123599381, 160677291, 175429710],[3987474, 3987474, 3987474, 3987474, 3987474, 3700342, 3700342, 3313074, 3700342, 3700342, 2823468, 3812824, 1983020, 1983020, 1983020, 1983020, 3812824, 3812824, 3812824, 3812824, 5528582, 3067106, 3167899, 2393140, 2170225]⟩]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 108268069396139473 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 ![5000000000000,1490000000000,0,0] 108268069396139473 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 108268069396139473 ≤ 110614332685539313 := by decide +kernel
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
  | none => ![781655136742,92029030589,16929913611,562912392]
  | some i => match i.val with
    | 1 => ![440467522995,129481136869,16959921098,407247638]
    | 3 => ![440467522995,129481136869,16959921098,407247638]
    | 4 => ![440467522995,129481136869,16959921098,407247638]
    | 5 => ![757044136342,92059937275,16954272495,581903058]
    | 7 => ![934804367096,93250277981,18346479485,485818727]
    | 9 => ![778447165342,95911276094,16954156376,565206046]
    | 10 => ![828644137842,100363959084,18680036123,529316841]
    | 12 => ![700305567096,92043635593,18559868197,630998789]
    | 13 => ![1032863464742,92122732375,16929913611,525489015]
    | 15 => ![835221637922,92122732375,16929913611,525489015]
    | 16 => ![687308664762,92075565458,16929913611,644072425]
    | 17 => ![835221637922,94544998931,16954685821,525489015]
    | 18 => ![687308767096,92075565458,17417517411,644072425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199362, 123599381, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 3096029, 4151115, 2177124, 2177124, 2177124, 2177124, 4151115, 4151115, 4151115, 4151115, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199362, 123599381, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 3096029, 4151115, 2177124, 2177124, 2177124, 2177124, 4151115, 4151115, 4151115, 4151115, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199363, 123599381, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 3096029, 4151115, 2177124, 2177124, 2177124, 2177124, 4151115, 4151115, 4151115, 4151115, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,92038265867,16953249571,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586317, 120569943, 108586317, 108586317, 140140775, 103503337, 194226208, 194226208, 194226208, 194226208, 103503337, 103503337, 103503337, 103503337, 71463753, 127199363, 123599381, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3252719, 3632840, 3632840, 2771237, 3812824, 1943206, 1943206, 1943206, 1943206, 3812824, 3812824, 3812824, 3812824, 5618663, 3067106, 3167899, 2396795, 2170225]⟩,
⟨49888,93150658009,14516547905,0,61995776,0,61995776,[115407864, 115407864, 115407864, 115407864, 115407864, 120605262, 120605262, 133915303, 120605262, 120605262, 148812851, 108600042, 203991969, 203991969, 202924354, 203991969, 108600042, 108600042, 108600042, 108600042, 74232086, 128918882, 125270234, 160994745, 176590231],[3397249, 3397249, 3397249, 3397249, 3397249, 3251730, 3251730, 2907946, 3251730, 3251730, 2590714, 3632363, 1829360, 1829360, 1838152, 1829360, 3632363, 3632363, 3632363, 3632363, 5398294, 3018962, 3121118, 2387853, 2156209]⟩,
⟨53272,95910496091,16953123674,0,61995776,0,61995776,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 141184939, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 71797074, 127199363, 123599381, 160522453, 175429710],[4125587, 4125587, 4125587, 4125587, 4125587, 3582524, 3582524, 3207729, 3582524, 3582524, 2748308, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5592129, 3067106, 3167899, 2395718, 2170225]⟩,
⟨58946,100363179081,18678989767,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 143633798, 108722511, 199067315, 199067315, 199067315, 199067315, 108722511, 108722511, 108722511, 108722511, 72578809, 129290994, 125631815, 160674078, 176324830],[3863622, 3863622, 3863622, 3863622, 3863622, 3464519, 3464519, 3102217, 3464519, 3464519, 2694532, 3628105, 1884736, 1884736, 1884736, 1884736, 3628105, 3628105, 3628105, 3628105, 5529901, 3009493, 3110994, 2393193, 2159414]⟩,
⟨51784,91942472332,15371091531,0,61995776,0,61995776,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 137372771, 103983274, 190389930, 190389930, 190389930, 190389930, 103983274, 103983274, 103983274, 103983274, 70580140, 127219987, 125521872, 160286418, 176003984],[4605826, 4605826, 4605826, 4605826, 4605826, 3766225, 3766225, 3371982, 3766225, 3766225, 2832021, 3792885, 1989540, 1989540, 1989540, 1989540, 3792885, 3792885, 3792885, 3792885, 5689001, 3066528, 3114073, 2399649, 2163289]⟩,
⟨46746,92101577153,12675266432,0,61995776,0,61995776,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 146945236, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75759205, 127199363, 123599381, 161290943, 175429710],[3168636, 3168636, 3168636, 3168636, 3168636, 3544685, 3544685, 3168636, 3544685, 3544685, 2621815, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5287136, 3067106, 3167899, 2382921, 2170225]⟩,
⟨49416,92101577153,14554659986,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 111121767, 111121767, 123573084, 111121767, 111121767, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 127199362, 123599381, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3544685, 3544685, 3168636, 3544685, 3544685, 2687486, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5521746, 3067106, 3167899, 2392862, 2170225]⟩,
⟨48940,91927805175,15080980695,0,61995776,0,61995776,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 127199362, 123599381, 160247160, 175429710],[4701254, 4701254, 4701254, 4701254, 4701254, 3797270, 3797270, 3399301, 3797270, 3797270, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5705113, 3067106, 3167899, 2400303, 2170225]⟩,
⟨54848,94544218928,16953659617,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 72681245, 127199362, 123599381, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3449056, 3449056, 3168636, 3449056, 3449056, 2687486, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5521746, 3067106, 3167899, 2392862, 2170225]⟩,
⟨50132,91927805175,14788390329,0,61995776,0,61995776,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 127199362, 124174385, 160247160, 175971492],[4701254, 4701254, 4701254, 4701254, 4701254, 3797270, 3797270, 3399301, 3797270, 3797270, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5705113, 3067106, 3151800, 2400303, 2163682]⟩,
⟨45067,91989787613,14243612048,0,61995776,0,61995776,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 141341439, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71847033, 127199362, 123599381, 160532143, 175429710],[4108845, 4108845, 4108845, 4108845, 4108845, 3700342, 3700342, 3200986, 3700342, 3700342, 2744871, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5588152, 3067106, 3167899, 2395557, 2170225]⟩]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 105862789324344359 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 ![5000000000000,1490000000000,0,0] 105862789324344359 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 105862789324344359 ≤ 108209052613744199 := by decide +kernel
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
  | none => ![1452973783401,119573284664,18399307206,474423397]
  | some i => match i.val with
    | 1 => ![440467563418,127883484004,17320482739,406659964]
    | 3 => ![415724972652,128922025342,17320482739,431059782]
    | 4 => ![415724972652,128922025342,17320482739,431059782]
    | 5 => ![1397627503661,104845143401,17290475251,504721589]
    | 7 => ![1405530236921,104845143401,17290475251,504721589]
    | 9 => ![1295880185381,105056161795,17596282651,521390295]
    | 10 => ![1529516179641,105184356921,17617437609,496311973]
    | 12 => ![1354160451495,105652352815,19613788173,499334901]
    | 13 => ![1821675967521,104845143401,17290475251,504721589]
    | 15 => ![1461173477481,104845143401,17290475251,504721589]
    | 16 => ![1603319716501,106500800236,19111869853,453716085]
    | 17 => ![1577561924261,104845143401,17290475251,504721589]
    | 18 => ![1681619651495,108828609377,23720268029,411914435]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 119449474, 116068829, 159667295, 175429710],[5498091, 5498091, 5498091, 5498091, 5498091, 4544801, 4544801, 4077593, 4544801, 4544801, 4184210, 4590111, 2965975, 2965975, 2965975, 2965975, 4590111, 4590111, 4590111, 4590111, 6215008, 3284090, 3378743, 2409959, 2170225]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449475, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,104736788818,14136281002,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 118397947, 98102845, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 119449474, 116068829, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 3313531, 4041114, 2336275, 2336275, 2336275, 2336275, 4041114, 4041114, 4041114, 4041114, 5547664, 3284090, 3378743, 2385543, 2170225]⟩,
⟨49888,104736788818,12006434241,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 118783487, 98102844, 164626363, 164626363, 164626363, 164626363, 98102844, 98102844, 98102844, 98102844, 72478733, 119449474, 116068829, 161157356, 175429710],[3498768, 3498768, 3498768, 3498768, 3498768, 3403816, 3403816, 3094948, 3403816, 3403816, 3302737, 4041114, 2327377, 2327377, 2327377, 2327377, 4041114, 4041114, 4041114, 4041114, 5537867, 3284090, 3378743, 2385145, 2170225]⟩,
⟨53272,104736788818,15092427246,0,61995776,0,61995776,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 113434172, 98102844, 157212552, 157212552, 157212552, 157212552, 98102845, 98102845, 98102845, 98102845, 70771104, 119449474, 116429451, 160826147, 175769496],[3805764, 3805764, 3805764, 3805764, 3805764, 3461479, 3461479, 3099499, 3461479, 3461479, 3464284, 4041114, 2450837, 2450837, 2450837, 2450837, 4041114, 4041114, 4041114, 4041114, 5673800, 3284090, 3368646, 2390661, 2166121]⟩,
⟨58946,105164611572,17616391253,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 124832175, 99183220, 173009460, 173009460, 173009460, 173009460, 99183220, 99183220, 99183220, 99183220, 74409618, 119813970, 116423009, 161531868, 175763426],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3033568, 3308044, 3308044, 3133383, 3995445, 2199456, 2199456, 2199456, 2199456, 3995445, 3995445, 3995445, 3995445, 5384162, 3273885, 3368826, 2378909, 2166195]⟩,
⟨51784,105545082237,12336059490,0,61995776,0,61995776,[108332791, 108332791, 108332791, 108332791, 108332791, 117455386, 117455386, 130417805, 117455386, 117455386, 116277393, 106461229, 161153076, 161153076, 161153076, 161153076, 106461229, 106461229, 106461229, 106461229, 71678728, 120586060, 118808960, 161002188, 176596391],[3641655, 3641655, 3641655, 3641655, 3641655, 3339921, 3339921, 2984749, 3339921, 3339921, 3372903, 3706728, 2385217, 2385217, 2385217, 2385217, 3706728, 3706728, 3706728, 3706728, 5601550, 3252267, 3302023, 2387729, 2156134]⟩,
⟨46746,104736788818,9951238149,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 139085259, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102845, 98102845, 78959542, 119449474, 116068829, 162414366, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2794416, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 5065761, 3284090, 3378743, 2364213, 2170225]⟩,
⟨49416,104736788818,11833046761,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 119449474, 116068829, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 3226733, 4041114, 2264727, 2264727, 2264727, 2264727, 4041114, 4041114, 4041114, 4041114, 5468887, 3284090, 3378743, 2382346, 2170225]⟩,
⟨48940,106482828373,12053375520,0,61995776,0,61995776,[128265533, 128265533, 128265533, 128265533, 128265533, 129133696, 129133696, 139502095, 129133696, 129133696, 128432689, 104655768, 177999545, 177999545, 177999545, 177999545, 104655768, 104655768, 104655768, 104655768, 75558988, 121660291, 118217075, 161754799, 177219289],[3037255, 3037255, 3037255, 3037255, 3037255, 3012947, 3012947, 2785262, 3012947, 3012947, 3032575, 3769502, 2139187, 2139187, 2139187, 2139187, 3769502, 3769502, 3769502, 3769502, 5300986, 3222191, 3318595, 2375196, 2148611]⟩,
⟨54848,104736788818,14682976947,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 119449474, 116068829, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3067757, 4041114, 2160221, 2160221, 2160221, 2160221, 4041114, 4041114, 4041114, 4041114, 5328733, 3284090, 3378743, 2376492, 2170225]⟩,
⟨50132,108725411882,11124691033,0,61995776,0,61995776,[134529518, 134529518, 134529518, 134529518, 134529518, 139595961, 139595961, 155001821, 139595961, 139595961, 132252566, 118776815, 183293650, 183293650, 183293650, 183293650, 118776815, 118776815, 118776815, 118776815, 76778384, 125058093, 123651507, 161991311, 177415039],[2894458, 2894458, 2894458, 2894458, 2894458, 2783201, 2783201, 2487651, 2783201, 2783201, 2944459, 3302923, 2075247, 2075247, 2075247, 2075247, 3302923, 3302923, 3302923, 3302923, 5216637, 3127058, 3166440, 2371258, 2146247]⟩,
⟨57995,119572504661,18398219937,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 121098024, 101995378, 167834165, 167834165, 167834165, 167834165, 101995378, 101995378, 101995378, 101995378, 73217589, 120762732, 117344919, 161300664, 176632070],[3374010, 3374010, 3374010, 3374010, 3374010, 3152862, 3152862, 2903810, 3152862, 3152862, 3237933, 3876569, 2273959, 2273959, 2273959, 2273959, 3876569, 3876569, 3876569, 3876569, 5479052, 3247321, 3343014, 2382759, 2155703]⟩]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 111757257959313663 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 ![5000000000000,1490000000000,0,0] 111757257959313663 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 111757257959313663 ≤ 114203952988571337 := by decide +kernel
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
  | none => ![1452973783401,119573284664,18399307206,474421812]
  | some i => match i.val with
    | 1 => ![440467563418,127883484004,17320482739,406659964]
    | 3 => ![415724972652,127883484004,17320482739,431059782]
    | 4 => ![415724972652,127883484004,17320482739,431059782]
    | 5 => ![1397627503661,104848131755,17290475251,504719844]
    | 7 => ![1405530236921,104848131755,17290475251,504719844]
    | 9 => ![1295880185381,104848131755,17596282651,529455124]
    | 10 => ![1529516179641,105184356921,17617437609,496310228]
    | 12 => ![1364029251495,105243805901,18362692951,505581372]
    | 13 => ![1821675967521,104848131755,17290475251,504719844]
    | 15 => ![1461173477481,104848131755,17290475251,504719844]
    | 16 => ![1677108024601,105884146833,18381499351,474173188]
    | 17 => ![1577561924261,104848131755,17290475251,504719844]
    | 18 => ![1681619651495,108750712999,21372565170,411914435]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 116233832, 159667295, 175429710],[5498091, 5498091, 5498091, 5498091, 5498091, 4544801, 4544801, 4077593, 4544801, 4544801, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3665523, 3374123, 2409959, 2170225]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116233832, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3374123, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116233832, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3374123, 2411203, 2170225]⟩,
⟨53888,104736788818,14136281002,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 113581567, 116233832, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3459159, 3374123, 2385543, 2170225]⟩,
⟨49888,104736788818,12006434241,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 113678200, 116233832, 161157356, 175429710],[3498768, 3498768, 3498768, 3498768, 3498768, 3403816, 3403816, 3094948, 3403816, 3403816, 4383008, 4330601, 3105916, 3105916, 3105916, 3105916, 4330601, 4330601, 4330601, 4330601, 5876913, 3455799, 3374123, 2385145, 2170225]⟩,
⟨53272,104736788818,15092427246,0,61995776,0,61995776,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816083, 91816083, 91816083, 91816083, 66713558, 112337437, 116233832, 160826147, 175769496],[3805764, 3805764, 3805764, 3805764, 3805764, 3461479, 3461479, 3099499, 3461479, 3461479, 4666980, 4330601, 3313491, 3313491, 3313491, 3313491, 4330601, 4330601, 4330601, 4330601, 6031908, 3502417, 3374123, 2390661, 2166121]⟩,
⟨58946,105164611572,17616391253,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 96827154, 92896458, 134196281, 134196281, 134196281, 134196281, 92896458, 92896458, 92896458, 92896458, 70352072, 115194255, 116588011, 161531868, 175763426],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3033568, 3308044, 3308044, 4095040, 4276035, 2901776, 2901776, 2901776, 2901776, 4276035, 4276035, 4276035, 4276035, 5707156, 3403229, 3364206, 2378909, 2166195]⟩,
⟨51784,105132959173,12428012925,0,61995776,0,61995776,[109122277, 109122277, 109122277, 109122277, 109122277, 118122633, 118122633, 131158689, 118122633, 118122633, 88753813, 94698049, 123007144, 123007144, 123007144, 123007144, 94698049, 94698049, 94698049, 94698049, 67774869, 113170737, 116790908, 161031997, 176621063],[3614205, 3614205, 3614205, 3614205, 3614205, 3321239, 3321239, 2968480, 3321239, 3321239, 4485267, 4185042, 3184481, 3184481, 3184481, 3184481, 4185042, 4185042, 4185042, 4185042, 5935577, 3473444, 3358526, 2387233, 2155836]⟩,
⟨46746,104736788818,9951238149,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 116233832, 116233832, 162414366, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3546129, 4330601, 2505164, 2505164, 2505164, 2505164, 4330601, 4330601, 4330601, 4330601, 5346432, 3374123, 3374123, 2364213, 2170225]⟩,
⟨49416,104736788818,11833046761,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 114358583, 116233832, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3432143, 3374123, 2382346, 2170225]⟩,
⟨48940,105865342413,12181819402,0,61995776,0,61995776,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 116998951, 117520416, 161977684, 176641959],[2902383, 2902383, 2902383, 2902383, 2902383, 3151178, 3151178, 2902383, 3151178, 3151178, 3791349, 4140970, 2682638, 2682638, 2682638, 2682638, 4140970, 4140970, 4140970, 4140970, 5524187, 3352701, 3338101, 2371485, 2155584]⟩,
⟨54848,104736788818,14682976947,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 115781740, 116233832, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3386781, 3374123, 2376492, 2170225]⟩,
⟨50132,108725411882,11124691033,0,61995776,0,61995776,[134529518, 134529518, 134529518, 134529518, 134529518, 139595961, 139595961, 155001821, 139595961, 139595961, 104247545, 106501004, 144480471, 144480471, 144480471, 144480471, 106501004, 106501004, 106501004, 106501004, 72720838, 117054116, 121047992, 161991311, 177415039],[2894458, 2894458, 2894458, 2894458, 2894458, 2783201, 2783201, 2487651, 2783201, 2783201, 3783696, 3705345, 2675940, 2675940, 2675940, 2675940, 3705345, 3705345, 3705345, 3705345, 5518595, 3351156, 3239334, 2371258, 2146247]⟩,
⟨57995,119572504661,18398219937,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 114258320, 117509921, 161300664, 176632070],[3374010, 3374010, 3374010, 3374010, 3374010, 3152862, 3152862, 2903810, 3152862, 3152862, 4266108, 4142323, 3016103, 3016103, 3016103, 3016103, 4142323, 4142323, 4142323, 4142323, 5809850, 3435629, 3338394, 2382759, 2155703]⟩]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 109319132618770153 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 ![5000000000000,1490000000000,0,0] 109319132618770153 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 109319132618770153 ≤ 111765827648027827 := by decide +kernel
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
  | none => ![1312513348021,100620013252,17290475251,547736338]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406653781]
    | 3 => ![440467522995,127883484004,17320482739,406653781]
    | 4 => ![440467522995,127883484004,17320482739,406653781]
    | 5 => ![1397627549781,100620013252,17290475251,518403168]
    | 7 => ![1458091355001,100997499528,17728448551,499271077]
    | 9 => ![1414119965801,100620013252,17290475251,512719180]
    | 10 => ![1529516225761,101420442242,18469799459,479259973]
    | 12 => ![1386661849401,101333126450,19491269133,522182300]
    | 13 => ![1821676013641,100620013252,17290475251,511534005]
    | 15 => ![1461173523601,100620013252,17290475251,511534005]
    | 16 => ![1624330563235,102133154252,18903809029,466354261]
    | 17 => ![1577561970381,100620013252,17290475251,511534005]
    | 18 => ![1739395363235,103761336064,23084614861,425201135]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 116331008, 98102845, 161227384, 161227384, 161227384, 161227384, 98102845, 98102845, 98102845, 98102845, 71695843, 119449474, 116068829, 161005508, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3500250, 3500250, 3134166, 3500250, 3500250, 3371402, 4041114, 2383979, 2383979, 2383979, 2383979, 4041114, 4041114, 4041114, 4041114, 5600188, 3284090, 3378743, 2387674, 2170225]⟩,
⟨49888,100889655076,12839908602,0,61995776,0,61995776,[116647266, 116647266, 116647266, 116647266, 116647266, 116487898, 116487898, 129343544, 116487898, 116487898, 119280750, 99678289, 165315539, 165315539, 165315539, 165315539, 99678289, 99678289, 99678289, 99678289, 72637471, 119980996, 116585307, 161188145, 175916347],[3362547, 3362547, 3362547, 3362547, 3362547, 3367009, 3367009, 3008339, 3367009, 3367009, 3288814, 3974517, 2315901, 2315901, 2315901, 2315901, 3974517, 3974517, 3974517, 3974517, 5525231, 3269208, 3364282, 2384633, 2164348]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102845, 98102845, 98102845, 98102845, 71952690, 119449474, 116068829, 161055325, 175429710],[3474875, 3474875, 3474875, 3474875, 3474875, 3461479, 3461479, 3099499, 3461479, 3461479, 3348875, 4041114, 2365410, 2365410, 2365410, 2365410, 4041114, 4041114, 4041114, 4041114, 5579742, 3284090, 3378743, 2386844, 2170225]⟩,
⟨58946,101313149496,18468753103,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 122765236, 102249270, 170144814, 170144814, 170144814, 170144814, 102249270, 102249270, 102249270, 102249270, 73749802, 120576494, 117428152, 161403891, 176710495],[3202565, 3202565, 3202565, 3202565, 3202565, 3231797, 3231797, 2892496, 3231797, 3231797, 3191254, 3865836, 2235481, 2235481, 2235481, 2235481, 3865836, 3865836, 3865836, 3865836, 5436686, 3252535, 3340684, 2381040, 2154756]⟩,
⟨51784,101225683144,13299809442,0,61995776,0,61995776,[110932903, 110932903, 110932903, 110932903, 110932903, 111658315, 111658315, 123980966, 111658315, 111658315, 115796043, 106020515, 160485956, 160485956, 160485956, 160485956, 106020515, 106020515, 106020515, 106020515, 71525070, 120453503, 118664480, 160972385, 176571724],[3551251, 3551251, 3551251, 3551251, 3551251, 3526029, 3526029, 3157216, 3526029, 3526029, 3386380, 3722051, 2396326, 2396326, 2396326, 2396326, 3722051, 3722051, 3722051, 3722051, 5613782, 3255979, 3306069, 2388226, 2156432]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 137018320, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 78299726, 119449474, 116068829, 162286389, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3449864, 3449864, 3094948, 3449864, 3449864, 2839805, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 5111402, 3284090, 3378743, 2366344, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 119431111, 98102844, 165523929, 165523929, 165523929, 165523929, 98102844, 98102844, 98102844, 98102844, 72685470, 119449474, 116068829, 161197455, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3449864, 3449864, 3094948, 3449864, 3449864, 3284604, 4041114, 2312430, 2312430, 2312430, 2312430, 4041114, 4041114, 4041114, 4041114, 5521410, 3284090, 3378743, 2384478, 2170225]⟩,
⟨48940,102114942152,12961943974,0,61995776,0,61995776,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 127390776, 103907347, 176555519, 176555519, 176555519, 176555519, 103907347, 103907347, 103907347, 103907347, 75226385, 121407790, 117971720, 161690287, 177165896],[2995101, 2995101, 2995101, 2995101, 2995101, 3052308, 3052308, 2818612, 3052308, 3052308, 3061746, 3795746, 2156628, 2156628, 2156628, 2156628, 3795746, 3795746, 3795746, 3795746, 5323993, 3229260, 3325465, 2376271, 2149256]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 125109157, 98102844, 173393340, 173393340, 173393340, 173393340, 98102844, 98102844, 98102844, 98102844, 74498038, 119449474, 116068829, 161549018, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3449864, 3449864, 3094948, 3449864, 3449864, 3125628, 4041114, 2194820, 2194820, 2194820, 2194820, 4041114, 4041114, 4041114, 4041114, 5377124, 3284090, 3378743, 2378623, 2170225]⟩,
⟨50132,103657049943,12230143399,0,61995776,0,61995776,[139151578, 139151578, 139151578, 139151578, 139151578, 135507769, 135507769, 150462455, 135507769, 135507769, 133004231, 116469278, 184335410, 184335410, 184335410, 184335410, 116469278, 116469278, 116469278, 116469278, 77018333, 123872379, 122901916, 162037852, 177453558],[2792960, 2792960, 2792960, 2792960, 2792960, 2872976, 2872976, 2563244, 2872976, 2872976, 2927952, 3367531, 2062664, 2062664, 2062664, 2062664, 3367531, 3367531, 3367531, 3367531, 5200039, 3160256, 3187427, 2370483, 2145782]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 112178689, 98102844, 155472533, 155472533, 155472533, 155472533, 98102844, 98102844, 98102844, 98102844, 70370324, 119449474, 116068829, 160748412, 175429710],[3757498, 3757498, 3757498, 3757498, 3757498, 3700342, 3700342, 3313074, 3700342, 3700342, 3507936, 4041114, 2479813, 2479813, 2479813, 2479813, 4041114, 4041114, 4041114, 4041114, 5705703, 3284090, 3378743, 2391955, 2170225]⟩]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 109305254723102458 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 ![5000000000000,1490000000000,0,0] 109305254723102458 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 109305254723102458 ≤ 111651518012502298 := by decide +kernel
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
  | none => ![1406219172782,100622418149,17565122724,501930877]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406668675]
    | 3 => ![440467522995,127883484004,17320482739,406668675]
    | 4 => ![440467522995,127883484004,17320482739,406668675]
    | 5 => ![1397627503662,100622418149,17290475251,504940125]
    | 7 => ![1436968687702,100791535702,17453208751,497374061]
    | 9 => ![1371751854062,100622418149,17290475251,514004949]
    | 10 => ![1529516179642,101560918277,18437614117,470557757]
    | 12 => ![1396951479142,101018095295,18436767451,505177437]
    | 13 => ![1821675967522,100622418149,17290475251,501930365]
    | 15 => ![1461173477482,100622418149,17290475251,501930365]
    | 16 => ![1677108024602,102022401500,18381499351,471383709]
    | 17 => ![1577561924262,100622418149,17290475251,501930365]
    | 18 => ![1730123651496,104045186327,21041576507,417928415]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343771, 116820062, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3357709, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116820062, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3357709, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116820062, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3357709, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204921, 115264388, 115264388, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 113581567, 116820062, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3401266, 3401266, 3094948, 3401266, 3401266, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3459159, 3357709, 2385543, 2170225]⟩,
⟨49888,100771691158,12865465265,0,61995776,0,61995776,[114957453, 114957453, 114957453, 114957453, 114957453, 117924372, 117924372, 127392752, 117924372, 117924372, 92312194, 92401453, 127938834, 127938834, 127938834, 127938834, 92401453, 92401453, 92401453, 92401453, 68910790, 114062616, 117011964, 161252319, 175610525],[3411321, 3411321, 3411321, 3411321, 3411321, 3326790, 3326790, 3061691, 3326790, 3326790, 4305544, 4301036, 3046402, 3046402, 3046402, 3046402, 4301036, 4301036, 4301036, 4301036, 5832474, 3442434, 3352336, 2383564, 2168041]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 113265171, 116820062, 161055325, 175429710],[3592723, 3592723, 3592723, 3592723, 3592723, 3461479, 3461479, 3099499, 3461479, 3461479, 4466237, 4330601, 3169861, 3169861, 3169861, 3169861, 4330601, 4330601, 4330601, 4330601, 5924660, 3470160, 3357709, 2386844, 2170225]⟩,
⟨58946,101458581418,18436567761,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 96827154, 95846733, 134196281, 134196281, 134196281, 134196281, 95846733, 95846733, 95846733, 95846733, 70352072, 115194255, 118141431, 161531868, 176674733],[3202565, 3202565, 3202565, 3202565, 3202565, 3173023, 3173023, 2897655, 3173023, 3173023, 4095040, 4136485, 2901776, 2901776, 2901776, 2901776, 4136485, 4136485, 4136485, 4136485, 5707156, 3403229, 3320713, 2378909, 2155188]⟩,
⟨51784,100907829023,13370729468,0,61995776,0,61995776,[111756067, 111756067, 111756067, 111756067, 111756067, 115218671, 115218671, 127934245, 115218671, 115218671, 90359940, 94698049, 125233133, 125233133, 125233133, 125233133, 94698049, 94698049, 94698049, 94698049, 68287583, 113573299, 117377139, 161131443, 176703368],[3522631, 3522631, 3522631, 3522631, 3522631, 3402546, 3402546, 3046530, 3402546, 3402546, 4404146, 4185042, 3122157, 3122157, 3122157, 3122157, 4185042, 4185042, 4185042, 4185042, 5889040, 3459447, 3342112, 2385577, 2154842]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 115845291, 115845291, 126204920, 115845291, 115845291, 111080238, 91816082, 153950150, 153950150, 153950150, 153950150, 91816082, 91816082, 91816082, 91816082, 74901996, 116820062, 116820062, 162414366, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3385001, 3385001, 3094948, 3385001, 3385001, 3546129, 4330601, 2505164, 2505164, 2505164, 2505164, 4330601, 4330601, 4330601, 4330601, 5346432, 3357709, 3357709, 2364213, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204921, 115845292, 115845292, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 114358583, 116820062, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3385001, 3385001, 3094948, 3385001, 3385001, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3432143, 3357709, 2382346, 2170225]⟩,
⟨48940,102007769215,12984237125,0,61995776,0,61995776,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 116998951, 118106647, 161977684, 176641959],[2902383, 2902383, 2902383, 2902383, 2902383, 3151178, 3151178, 2902383, 3151178, 3151178, 3791349, 4140970, 2682638, 2682638, 2682638, 2682638, 4140970, 4140970, 4140970, 4140970, 5524187, 3352701, 3321687, 2371485, 2155584]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 115781740, 116820062, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3385001, 3385001, 3094948, 3385001, 3385001, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3386781, 3357709, 2376492, 2170225]⟩,
⟨50132,104019593952,12151069501,0,61995776,0,61995776,[138409838, 138409838, 138409838, 138409838, 138409838, 137745522, 137745522, 152947167, 137745522, 137745522, 106613824, 105310397, 147759984, 147759984, 147759984, 147759984, 105310397, 105310397, 105310397, 105310397, 73476210, 117647205, 121243906, 162137822, 177536299],[2809248, 2809248, 2809248, 2809248, 2809248, 2823836, 2823836, 2521867, 2823836, 2823836, 3701422, 3746742, 2608247, 2608247, 2608247, 2608247, 3746742, 3746742, 3746742, 3746742, 5458465, 3334551, 3233849, 2368818, 2144782]⟩,
⟨51867,100511658668,17564069159,0,61995776,0,61995776,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845292, 128035096, 115845292, 115845292, 90812068, 91816082, 125859754, 125859754, 125859754, 125859754, 91816083, 91816083, 91816083, 91816083, 68431913, 113686622, 116820062, 161159437, 175708303],[3496852, 3496852, 3496852, 3496852, 3496852, 3385001, 3385001, 3043706, 3385001, 3385001, 4381311, 4330601, 3104613, 3104613, 3104613, 3104613, 4330601, 4330601, 4330601, 4330601, 5875940, 3455507, 3357709, 2385111, 2166860]⟩]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 107301725972046468 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 ![5000000000000,1490000000000,0,0] 107301725972046468 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 107301725972046468 ≤ 109676590270462778 := by decide +kernel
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
  | none => ![1312513348021,100541224273,17290475251,548601578]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406784463]
    | 3 => ![440467522995,127883484004,17320482739,406784463]
    | 4 => ![440467522995,127883484004,17320482739,406784463]
    | 5 => ![1397627549781,100541223281,17290475251,518784314]
    | 7 => ![1471701893721,100844185917,17376807751,509113346]
    | 9 => ![1414119965801,100541224273,17290475251,513006426]
    | 10 => ![1529516225761,101423100523,18469799459,479256962]
    | 12 => ![1394272963235,101018266897,18335413051,519959338]
    | 13 => ![1821676013641,100622674533,17290475251,511530994]
    | 15 => ![1461173523601,100541223281,17290475251,511530994]
    | 16 => ![1677108070721,102022401500,18381499351,480983490]
    | 17 => ![1577561970381,100541224273,17290475251,511530994]
    | 18 => ![1739395363235,103682854731,20791938209,425201135]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116373664, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3370208, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 116373664, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3370208, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 116373664, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3370208, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 88325987, 91816082, 122414205, 122414205, 122414205, 122414205, 91816082, 91816082, 91816082, 91816082, 67638297, 113063506, 116373664, 161005508, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3500250, 3500250, 3134166, 3500250, 3500250, 4506875, 4330601, 3201082, 3201082, 3201082, 3201082, 4330601, 4330601, 4330601, 4330601, 5947973, 3477172, 3370208, 2387674, 2170225]⟩,
⟨49888,100824244751,12854079627,0,61995776,0,61995776,[117736112, 117736112, 117736112, 117736112, 117736112, 117408153, 117408153, 126835085, 117408153, 117408153, 91939725, 92126631, 127422615, 127422615, 127422615, 127422615, 92126631, 92126631, 92126631, 92126631, 68791888, 113969260, 116475471, 161229257, 175525635],[3332061, 3332061, 3332061, 3332061, 3332061, 3341244, 3341244, 3077305, 3341244, 3341244, 4324356, 4314916, 3060855, 3060855, 3060855, 3060855, 4314916, 4314916, 4314916, 4314916, 5843266, 3445679, 3367357, 2383948, 2169067]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816083, 91816083, 91816083, 91816083, 67895144, 113265171, 116373664, 161055325, 175429710],[3474875, 3474875, 3474875, 3474875, 3474875, 3461479, 3461479, 3099499, 3461479, 3461479, 4466237, 4330601, 3169861, 3169861, 3169861, 3169861, 4330601, 4330601, 4330601, 4330601, 5924660, 3470160, 3370208, 2386844, 2170225]⟩,
⟨58946,101313149496,18468753103,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 94760215, 95962508, 131331635, 131331635, 131331635, 131331635, 95962508, 95962508, 95962508, 95962508, 69692256, 114676193, 117732987, 161403891, 176710495],[3202565, 3202565, 3202565, 3202565, 3202565, 3231797, 3231797, 2892496, 3231797, 3231797, 4182414, 4131591, 2964682, 2964682, 2964682, 2964682, 4131591, 4131591, 4131591, 4131591, 5761543, 3421100, 3332149, 2381040, 2154756]⟩,
⟨51784,100907829023,13370729468,0,61995776,0,61995776,[111541802, 111541802, 111541802, 111541802, 111541802, 112172935, 112172935, 124552381, 112172935, 112172935, 88162338, 94698049, 122187398, 122187398, 122187398, 122187398, 94698049, 94698049, 94698049, 94698049, 67586057, 113022488, 117163044, 160995375, 176590752],[3530080, 3530080, 3530080, 3530080, 3530080, 3508136, 3508136, 3141217, 3508136, 3508136, 4515140, 4185042, 3207433, 3207433, 3207433, 3207433, 4185042, 4185042, 4185042, 4185042, 5952715, 3478598, 3348106, 2387843, 2156202]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 113848898, 113848898, 126204921, 113848898, 113848898, 109013300, 91816083, 151085505, 151085505, 151085505, 151085505, 91816083, 91816083, 91816083, 91816083, 74242180, 116605968, 116373664, 162286389, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3449864, 3449864, 3094948, 3449864, 3449864, 3617994, 4330601, 2552868, 2552868, 2552868, 2552868, 4330601, 4330601, 4330601, 4330601, 5397491, 3363704, 3370208, 2366344, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 91426090, 91816082, 126710750, 126710750, 126710750, 126710750, 91816082, 91816082, 91816082, 91816082, 68627924, 113840521, 116373664, 161197455, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3449864, 3449864, 3094948, 3449864, 3449864, 4350299, 4330601, 3080786, 3080786, 3080786, 3080786, 4330601, 4330601, 4330601, 4330601, 5858148, 3450156, 3370208, 2384478, 2170225]⟩,
⟨48940,102007769215,12984237125,0,61995776,0,61995776,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 101960512, 95740629, 141310789, 141310789, 141310789, 141310789, 95740629, 95740629, 95740629, 95740629, 71990762, 116480889, 117660249, 161849707, 176641959],[2902383, 2902383, 2902383, 2902383, 2902383, 3151178, 3151178, 2902383, 3151178, 3151178, 3878043, 4140970, 2745544, 2745544, 2745544, 2745544, 4140970, 4140970, 4140970, 4140970, 5576711, 3367206, 3334185, 2373616, 2155584]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 97104137, 91816082, 134580161, 134580161, 134580161, 134580161, 91816082, 91816083, 91816082, 91816082, 70440492, 115263678, 116373664, 161549018, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3449864, 3449864, 3094948, 3449864, 3449864, 4083332, 4330601, 2893346, 2893346, 2893346, 2893346, 4330601, 4330601, 4330601, 4330601, 5700118, 3401286, 3370208, 2378623, 2170225]⟩,
⟨50132,103657049943,12230143399,0,61995776,0,61995776,[139151578, 139151578, 139151578, 139151578, 139151578, 135507769, 135507769, 150462455, 135507769, 135507769, 104999210, 104412418, 145522231, 145522231, 145522231, 145522231, 104412418, 104412418, 104412418, 104412418, 72960787, 117242515, 120503123, 162037852, 177453558],[2792960, 2792960, 2792960, 2792960, 2792960, 2872976, 2872976, 2563244, 2872976, 2872976, 3757561, 3777964, 2653063, 2653063, 2653063, 2653063, 3777964, 3777964, 3777964, 3777964, 5499494, 3345881, 3254590, 2370483, 2145782]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 84173668, 91816082, 116659354, 116659354, 116659354, 116659354, 91816082, 91816083, 91816083, 91816083, 66312778, 112022760, 116373664, 160748412, 175429710],[3757498, 3757498, 3757498, 3757498, 3757498, 3700342, 3700342, 3313074, 3700342, 3700342, 4741648, 4330601, 3362209, 3362209, 3362209, 3362209, 4330601, 4330601, 4330601, 4330601, 6068285, 3513358, 3370208, 2391955, 2170225]⟩]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 106928926844792198 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 ![5000000000000,1490000000000,0,0] 106928926844792198 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 106928926844792198 ≤ 109275190134192038 := by decide +kernel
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
  | none => ![1459688815924,100619531954,18192530684,461138836]
  | some i => match i.val with
    | 1 => ![440467644162,125635434018,17861023201,406668675]
    | 3 => ![440467644162,125635434018,17861023201,406668675]
    | 4 => ![440467644162,125635434018,17861023201,406668675]
    | 5 => ![1397627646204,100619531954,17831015984,482343377]
    | 7 => ![1467947107624,100635482384,18445628684,458025964]
    | 9 => ![1417713056404,100619534954,17847627284,474689324]
    | 10 => ![1529516322184,100715328854,18625948773,452206004]
    | 12 => ![1390765772663,100619531954,20895689958,484958159]
    | 13 => ![1577562066804,100619534954,17831015984,469077812]
    | 15 => ![1461173288964,100619531954,17831015984,469077812]
    | 16 => ![1604757652624,102163151624,19384524884,434962772]
    | 17 => ![1577562066804,100619534954,17831015984,469077812]
    | 18 => ![1749596972663,103363091834,22871339158,403233347]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815983, 139745719, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 188310127, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 143815982, 139745719, 167994968, 182896826],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 2014659, 3439383, 1744471, 1744471, 1744471, 1744471, 3439383, 3439383, 3439383, 3439383, 5112673, 2690532, 2779913, 2271281, 2080039]⟩,
⟨49888,100527658717,12918334439,0,61995776,0,61995776,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 170456466, 116361187, 218204570, 218204570, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 143835503, 140470498, 168207375, 183579729],[3340471, 3340471, 3340471, 3340471, 3340471, 3083038, 3083038, 2814958, 3083038, 3083038, 2230291, 3370557, 1712322, 1712322, 1712322, 1712322, 3370557, 3370557, 3370557, 3370557, 5036921, 2690103, 2763997, 2267744, 2071791]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 170456466, 114210102, 170456466, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 143815983, 139765308, 168055638, 182915283],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 2230291, 3437306, 2230291, 1742583, 1742583, 1742583, 3437306, 3437306, 3437306, 3437306, 5091036, 2690532, 2779482, 2270271, 2079816]⟩,
⟨58946,100607576903,18624902417,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 170456466, 219608864, 170456466, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 143933007, 140651751, 168393351, 183750509],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 1936948, 3355077, 2230291, 1700758, 2230291, 2230291, 3355077, 3355077, 3355077, 3355077, 4970596, 2687962, 2760017, 2264647, 2069729]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 170456466, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 143815982, 143360076, 167974240, 184155020],[3539836, 3539836, 3539836, 3539836, 3539836, 3203012, 3203012, 2470435, 3203012, 3203012, 2230291, 3373757, 1747609, 1747609, 2230291, 1747609, 3373757, 3373757, 3373757, 3373757, 5120065, 2690532, 2700543, 2271626, 2064843]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150348, 114150348, 81083546, 143815983, 139745719, 168538478, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4925429, 2690532, 2779913, 2262230, 2080039]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 143815982, 139745719, 168186914, 182896826],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 1977217, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5044218, 2690532, 2779913, 2268085, 2080039]⟩,
⟨48940,102056948831,12974007224,0,61995776,0,61995776,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 170456466, 119738509, 224914226, 170456466, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 145701309, 141577687, 168620625, 184622947],[3034034, 3034034, 3034034, 3034034, 3034034, 2901127, 2901127, 2664464, 2901127, 2901127, 2230291, 3275997, 1657069, 2230291, 1657069, 1657069, 3275997, 3275997, 3275997, 3275997, 4900241, 2649131, 2739683, 2260862, 2059192]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 143815983, 139745719, 168538478, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2690532, 2779913, 2262230, 2080039]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 170456466, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 147080120, 145689851, 169058126, 185052098],[2775038, 2775038, 2775038, 2775038, 2775038, 2724545, 2724545, 2230291, 2724545, 2724545, 2230291, 3070653, 1583556, 1583556, 1583556, 1583556, 3070653, 3070653, 3070653, 3070653, 4766089, 2619568, 2649382, 2253577, 2054009]⟩,
⟨51867,100511658668,17564069159,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171801, 191337800, 115450762, 216860215, 170456466, 170456466, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 143815982, 140172034, 168182430, 183298509],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 1978091, 3396047, 1723393, 2230291, 2230291, 1723393, 3396047, 3396047, 3396047, 3396047, 5045818, 2690532, 2770551, 2268159, 2075188]⟩]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 119077680993542168 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 ![5000000000000,1490000000000,0,0] 119077680993542168 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 119077680993542168 ≤ 121452545291958478 := by decide +kernel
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
  | none => ![1890849062152,111476029485,19927630687,430678146]
  | some i => match i.val with
    | 1 => ![440467644162,119895345307,19158185395,406637967]
    | 3 => ![440467644162,119895345307,19158185395,406637967]
    | 4 => ![440467644162,119895345307,19158185395,406637967]
    | 5 => ![1843888863272,110409278656,19128178179,447647474]
    | 7 => ![1866722733592,110409278656,19128178179,447647474]
    | 9 => ![1699532573971,110409182326,21258969625,477243963]
    | 10 => ![2017716220052,110409278656,19128178179,447647474]
    | 12 => ![1927040210292,111603094726,22289310825,422066495]
    | 13 => ![2259939248592,110409278656,19128178179,447647474]
    | 15 => ![1948521369452,110409278656,19128178179,447647474]
    | 16 => ![2219272173971,114252179413,22599191225,373854607]
    | 17 => ![2102101427692,110409278656,19128178179,447647474]
    | 18 => ![2448792173971,117390624136,26717917049,342449303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 156591633, 107168382, 170456466, 170456466, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 133850054, 130061845, 168453964, 182896826],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 2461177, 3682141, 2230291, 2230291, 2136715, 2136715, 3682141, 3682141, 3682141, 3682141, 5179597, 2909379, 2992566, 2263638, 2080039]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985281, 123985281, 123985280, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 157705592, 107168382, 170456466, 179471976, 179471976, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 133850054, 130061845, 168522936, 182896826],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 2442626, 3682141, 2230291, 2121404, 2121404, 2121404, 3682141, 3682141, 3682141, 3682141, 5154999, 2909379, 2992566, 2262489, 2080039]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 149549167, 107168382, 170189808, 170189808, 170189808, 170189808, 107168382, 107168382, 107168382, 107168382, 75065733, 133850055, 132574926, 168017921, 184191172],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 2578452, 3682141, 2234731, 2234731, 2234731, 2234731, 3682141, 3682141, 3682141, 3682141, 5335106, 2909378, 2937380, 2270899, 2064407]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 170456466, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 133850054, 130061845, 168979027, 182896826],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2319959, 3682141, 2230291, 2230291, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 4992342, 2909379, 2992566, 2254894, 2080039]⟩,
⟨51784,111487797850,11010113042,0,61995776,0,61995776,[127991470, 127991470, 127991470, 127991470, 127991470, 136472263, 136472263, 162694964, 136472263, 136472263, 160648181, 118540445, 182820698, 182820698, 170456466, 182820698, 118540445, 118540445, 118540445, 118540445, 78608803, 135308208, 133789951, 168705131, 184759941],[3044928, 3044928, 3044928, 3044928, 3044928, 2851796, 2851796, 2359540, 2851796, 2851796, 2393624, 3309541, 2080959, 2080959, 2230291, 2080959, 3309541, 3309541, 3309541, 3309541, 5090023, 2877358, 2910698, 2259455, 2057537]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 176888747, 107168382, 201302772, 170456466, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 133850054, 130061845, 169710686, 182896826],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2152603, 3682141, 1857737, 2230291, 1857737, 1857737, 3682141, 3682141, 3682141, 3682141, 4764278, 2909379, 2992566, 2242710, 2080039]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 161696154, 107168382, 170456466, 184013311, 184013311, 170456466, 107168382, 107168382, 107168382, 107168382, 78943341, 133850054, 130061845, 168770017, 182896826],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 2376173, 3682141, 2230291, 2066555, 2066555, 2230291, 3682141, 3682141, 3682141, 3682141, 5066882, 2909379, 2992566, 2258375, 2080039]⟩,
⟨48940,114233819716,10441083929,0,61995776,0,61995776,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 174904794, 119655124, 170456466, 170456466, 199044996, 199044996, 119655124, 119655124, 119655124, 119655124, 83159853, 138062814, 134155376, 169587847, 185490521],[2614223, 2614223, 2614223, 2614223, 2614223, 2526040, 2526040, 2321873, 2526040, 2526040, 2176565, 3278332, 2230291, 2230291, 1885006, 1885006, 3278332, 3278332, 3278332, 3278332, 4801944, 2816868, 2902674, 2244755, 2048713]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168382, 192539842, 192539842, 170456466, 192539842, 107168383, 107168382, 107168383, 107168383, 81335104, 133850054, 130061845, 169233921, 182896826],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2251404, 3682141, 1963574, 1963574, 2230291, 1963574, 3682141, 3682141, 3682141, 3682141, 4910468, 2909379, 2992566, 2250649, 2080039]⟩,
⟨50132,117281519311,9258532044,0,61995776,0,61995776,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 170456466, 134470684, 211787616, 170456466, 211787616, 211787616, 134470684, 134470684, 134470684, 134470684, 86734264, 142376818, 139012364, 170281135, 186064321],[2360363, 2360363, 2360363, 2360363, 2360363, 2313842, 2313842, 1933612, 2313842, 2313842, 2230291, 2895750, 1765165, 2230291, 1765165, 1765165, 2895750, 2895750, 2895750, 2895750, 4589360, 2722135, 2796017, 2233210, 2041783]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 158882589, 109948041, 180811421, 180811421, 180811421, 180811421, 109948041, 109948041, 109948041, 109948041, 78045184, 134787852, 130973101, 168595812, 183755431],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 2423026, 3585494, 2105226, 2105226, 2105226, 2105226, 3585494, 3585494, 3585494, 3585494, 5129010, 2888785, 2972555, 2261275, 2069669]⟩]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 121540298526848542 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 ![5000000000000,1490000000000,0,0] 121540298526848542 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 121540298526848542 ≤ 123986993556106216 := by decide +kernel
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
  | none => ![1740232635144,110400584703,19080628083,496314543]
  | some i => match i.val with
    | 1 => ![440467644162,119951296980,19110635299,406620225]
    | 3 => ![440467644162,119951296980,19110635299,406620225]
    | 4 => ![440467644162,119951296980,19110635299,406620225]
    | 5 => ![1843888845384,110400584703,19080628083,472467895]
    | 7 => ![1866722715704,110400584703,19080628083,467444586]
    | 9 => ![1863974586644,110400584703,19262157183,467847039]
    | 10 => ![2017716202164,110472568950,19080628083,467444586]
    | 12 => ![1930870720443,111564718113,22206414393,452457259]
    | 13 => ![2434017862024,110400584703,19080628083,467444586]
    | 15 => ![1948521351564,110400584703,19080628083,467444586]
    | 16 => ![2292452320443,113198952339,21849316129,406638746]
    | 17 => ![2102101409804,110409264813,19128177783,466399850]
    | 18 => ![2427497966384,118222369653,26952198985,367863715]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[4776999, 4776999, 4776999, 4776999, 4776999, 4411260, 4411260, 3655585, 4411260, 4411260, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,110283941767,12905731940,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139271728, 122726252, 122726252, 152855847, 107168382, 173952873, 170456466, 173952873, 173952873, 107168382, 107168382, 107168383, 107168383, 76121304, 133850054, 130061845, 168222658, 182896826],[3199557, 3199557, 3199557, 3199557, 3199557, 3192346, 3192346, 2790321, 3192346, 3192346, 2523387, 3682141, 2188062, 2230291, 2188062, 2188062, 3682141, 3682141, 3682141, 3682141, 5262089, 2909379, 2992566, 2267489, 2080039]⟩,
⟨49888,110283941767,10804653884,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 123993959, 123993959, 139271728, 123993959, 123993959, 153969806, 107168382, 175220580, 175220580, 175220580, 175220580, 107168382, 107168382, 107168382, 107168382, 76476907, 133850054, 130061845, 168291630, 182896826],[3157095, 3157095, 3157095, 3157095, 3157095, 3156852, 3156852, 2790321, 3156852, 3156852, 2504837, 3682141, 2172751, 2172751, 2172751, 2172751, 3682141, 3682141, 3682141, 3682141, 5237491, 2909379, 2992566, 2266341, 2080039]⟩,
⟨53272,110283941767,13923015806,0,61995776,0,61995776,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140596761, 123841372, 123841372, 153835725, 107168383, 175067993, 175067993, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 76434105, 133850054, 130275913, 168283329, 183098525],[3162206, 3162206, 3162206, 3162206, 3162206, 3161124, 3161124, 2761224, 3161124, 3161124, 2507070, 3682141, 2174594, 2174594, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5240452, 2909379, 2987865, 2266479, 2077603]⟩,
⟨58946,110450630011,16446549679,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 161336058, 107168382, 170456466, 183603515, 183603515, 183603515, 107168382, 107168382, 107168382, 107168382, 78828390, 133850054, 130061845, 168747721, 182896826],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 2382170, 3682141, 2230291, 2071504, 2071504, 2071504, 3682141, 3682141, 3682141, 3682141, 5074833, 2909379, 2992566, 2258746, 2080039]⟩,
⟨51784,111449337927,11018694270,0,61995776,0,61995776,[128245895, 128245895, 128245895, 128245895, 128245895, 127555352, 127555352, 152598764, 127555352, 127555352, 157099273, 118413299, 178781972, 170456466, 170456466, 178781972, 118413299, 118413299, 118413299, 118413299, 77475907, 135271892, 133748269, 168485395, 184578077],[3037804, 3037804, 3037804, 3037804, 3037804, 3057139, 3057139, 2527668, 3057139, 3057139, 2452723, 3313101, 2129737, 2230291, 2230291, 2129737, 3313101, 3313101, 3313101, 3313101, 5168388, 2878156, 2911614, 2263114, 2059734]⟩,
⟨46746,110283941767,8755326128,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 124143804, 124143804, 139271728, 124143804, 124143804, 170456466, 107168382, 201302772, 201302772, 201302772, 170456466, 107168382, 107168382, 107168383, 107168382, 85311626, 133850054, 130061845, 170005202, 182896826],[2790321, 2790321, 2790321, 2790321, 2790321, 3152656, 3152656, 2790321, 3152656, 3152656, 2230291, 3682141, 1857737, 1857737, 1857737, 2230291, 3682141, 3682141, 3682141, 3682141, 4673970, 2909379, 2992566, 2237805, 2080039]⟩,
⟨49416,110283941767,10638195006,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 124143804, 124143804, 139271728, 124143804, 124143804, 157960367, 107168383, 170456466, 179761915, 170456466, 179761915, 107168383, 107168383, 107168383, 107168383, 77750789, 133850054, 130061845, 168538711, 182896826],[3006699, 3006699, 3006699, 3006699, 3006699, 3152656, 3152656, 2790321, 3152656, 3152656, 2438384, 3682141, 2230291, 2117902, 2230291, 2117902, 3682141, 3682141, 3682141, 3682141, 5149374, 2909379, 2992566, 2262226, 2080039]⟩,
⟨48940,113179986189,10660292912,0,61995776,0,61995776,[152261674, 152261674, 152261674, 152261674, 152261674, 147629834, 147629834, 159483324, 147629834, 147629834, 174739119, 117128774, 198856454, 198856454, 170456466, 198856454, 117128774, 117128774, 117128774, 117128774, 83106966, 137210478, 133327162, 169577589, 185482031],[2533282, 2533282, 2533282, 2533282, 2533282, 2610414, 2610414, 2413022, 2610414, 2610414, 2178566, 3349066, 1887283, 1887283, 2230291, 1887283, 3349066, 3349066, 3349066, 3349066, 4805089, 2835585, 2920861, 2244926, 2048816]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 124392940, 124392940, 139618808, 124392940, 124392940, 165452799, 107339426, 188288445, 188288445, 188288445, 188288445, 107339426, 107339426, 107339426, 107339426, 80142552, 133860662, 130117919, 169002615, 182949659],[2782699, 2782699, 2782699, 2782699, 2782699, 3145681, 3145681, 2782699, 3145681, 3145681, 2313615, 3676194, 2014921, 2014921, 2014921, 2014921, 3676194, 3676194, 3676194, 3676194, 4983929, 2909146, 2991334, 2254501, 2079401]⟩,
⟨50132,118114168703,9076924208,0,61995776,0,61995776,[161231230, 161231230, 161231230, 161231230, 161231230, 155127371, 155127371, 185584100, 155127371, 155127371, 181327354, 135484467, 206353992, 206353992, 206353992, 170456466, 135484467, 135484467, 135484467, 135484467, 85210088, 143403297, 139344713, 169985508, 185819645],[2383915, 2383915, 2383915, 2383915, 2383915, 2485561, 2485561, 2047583, 2485561, 2485561, 2098995, 2873488, 1809910, 1809910, 1809910, 2230291, 2873488, 2873488, 2873488, 2873488, 4680009, 2699594, 2788718, 2238133, 2044738]⟩,
⟨45067,110283941767,10752507906,0,61995776,0,61995776,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139271728, 116971401, 116971401, 147798945, 107168382, 168198022, 168198022, 168198022, 168198022, 107168382, 107168382, 107168382, 107168382, 74507021, 133850054, 130061845, 167909554, 182896826],[3392318, 3392318, 3392318, 3392318, 3392318, 3353472, 3353472, 2790321, 3353472, 3353472, 2607598, 3682141, 2267900, 2267900, 2267900, 2267900, 3682141, 3682141, 3682141, 3682141, 5376409, 2909379, 2992566, 2272703, 2080039]⟩]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 120266759384011884 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 ![5000000000000,1490000000000,0,0] 120266759384011884 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 120266759384011884 ≤ 122613022673411724 := by decide +kernel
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
  | none => ![1890849076826,111476029485,19927630687,461088810]
  | some i => match i.val with
    | 1 => ![440467567340,119740601946,19158185395,407106784]
    | 3 => ![440467567340,119740601946,19158185395,407106784]
    | 4 => ![440467567340,119740601946,19158185395,407106784]
    | 5 => ![1843888877946,110320990758,19128178007,471996098]
    | 7 => ![1866722748266,110320989766,19128178007,466692834]
    | 9 => ![1699532497149,110415218691,21258969189,505524658]
    | 10 => ![2017716234726,110320990758,19128178007,447693842]
    | 12 => ![1923346497149,111668988434,22333982181,453540970]
    | 13 => ![2433960952266,110320989766,19128178007,447693842]
    | 15 => ![1948521384126,110320989766,19128178007,447693866]
    | 16 => ![2312832097149,113073205166,21673013507,389682467]
    | 17 => ![2102101111306,110320989766,19128178007,447693842]
    | 18 => ![2448792109206,117304724822,26717917461,342449303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 124969068, 165988896, 182393695],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3129550, 2304688, 2086116]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 124969068, 165988896, 182393695],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3129550, 2304688, 2086116]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 124969068, 165988896, 182393695],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 4777915, 4151940, 4168165, 4168165, 4168165, 4168165, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3129550, 2304688, 2086116]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481129, 95481128, 95481128, 95481128, 70664578, 120660071, 124969068, 167988820, 182393695],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 3384468, 4151940, 2953171, 2953171, 2953171, 2953171, 4151940, 4151940, 4151940, 4151940, 5682280, 3250195, 3129550, 2271384, 2086116]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618809, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 120889951, 124969068, 168057792, 182393695],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 3353279, 4151940, 2925332, 2925332, 2925332, 2925332, 4151940, 4151940, 4151940, 4151940, 5653972, 3243759, 3129550, 2270235, 2086116]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 119206769, 127482148, 167552777, 183688041],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5877343, 3290885, 3059188, 2278645, 2070483]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920450, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481129, 95481129, 95481128, 73371664, 122410070, 124969068, 168513883, 182393695],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 3147036, 4151940, 2741247, 2741247, 2741247, 2741247, 4151940, 4151940, 4151940, 4151940, 5466787, 3201198, 3129550, 2262640, 2086116]⟩,
⟨51784,111642053040,10975695423,0,61995776,0,61995776,[127746136, 127746136, 127746136, 127746136, 127746136, 136267191, 136267191, 163021031, 136267191, 136267191, 119740689, 100356340, 136267191, 136267191, 136267191, 136267191, 100356340, 100356340, 100356340, 100356340, 71902001, 121460005, 128749852, 168228829, 184247576],[3051797, 3051797, 3051797, 3051797, 3051797, 2856299, 2856299, 2354110, 2856299, 2856299, 3275936, 3945854, 2856299, 2856299, 2856299, 2856299, 3945854, 3945854, 3945854, 3945854, 5583777, 3227798, 3023694, 2267387, 2063725]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 126600594, 124969068, 169771192, 182393695],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2672192, 4151940, 2327554, 2327554, 2327554, 2327554, 4151940, 4151940, 4151940, 4151940, 5003888, 3083870, 3129550, 2241702, 2086116]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 121713454, 124969068, 168304873, 182393695],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 3241550, 4151940, 2825607, 2825607, 2825607, 2825607, 4151940, 4151940, 4151940, 4151940, 5552567, 3220702, 3129550, 2266120, 2086116]⟩,
⟨48940,113057949435,10685677902,0,61995776,0,61995776,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 138741853, 104635214, 157890879, 157890879, 157890879, 157890879, 104635214, 104635214, 104635214, 104635214, 77967625, 125381135, 127970054, 169405310, 185221290],[2510741, 2510741, 2510741, 2510741, 2510741, 2632985, 2632985, 2434489, 2632985, 2632985, 2801957, 3770217, 2439541, 2439541, 2439541, 2439541, 3770217, 3770217, 3770217, 3770217, 5134375, 3118013, 3045528, 2247795, 2051965]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 123259612, 124969068, 168768776, 182393695],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 3031774, 4151940, 2638368, 2638368, 2638368, 2638368, 4151940, 4151940, 4151940, 4151940, 5362175, 3177412, 3129550, 2258395, 2086116]⟩,
⟨50132,117281519311,9258532044,0,61995776,0,61995776,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 126749906, 133919587, 169815991, 185561190],[2360363, 2360363, 2360363, 2360363, 2360363, 2313842, 2313842, 1933612, 2313842, 2313842, 2656303, 3397772, 2313842, 2313842, 2313842, 2313842, 3397772, 3397772, 3397772, 3397772, 4987911, 3079690, 2907852, 2240956, 2047860]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 121132839, 125880324, 168130668, 183252301],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 3320325, 4034438, 2895919, 2895919, 2895919, 2895919, 4034438, 4034438, 4034438, 4034438, 5624063, 3236958, 3104037, 2269021, 2075746]⟩]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 116976468286480630 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 ![5000000000000,1490000000000,0,0] 116976468286480630 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 116976468286480630 ≤ 119423163315738304 := by decide +kernel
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
  | none => ![1829373868632,110313382946,19080628084,458190335]
  | some i => match i.val with
    | 1 => ![440467644162,119951296980,19110635299,406637967]
    | 3 => ![440467644162,119951296980,19110635299,406637967]
    | 4 => ![440467644162,119951296980,19110635299,406637967]
    | 5 => ![1843888863272,110313382946,19080628084,458190335]
    | 7 => ![1866722733592,110313382946,19080628084,449598047]
    | 9 => ![1787398440172,110491980968,20178484084,467847039]
    | 10 => ![2017716220052,110313382946,19080628084,448182550]
    | 12 => ![1902885773971,112521830613,22544857001,442279003]
    | 13 => ![2434017879912,110313385946,19080628084,448182550]
    | 15 => ![1948521369452,110313382946,19080628084,448182550]
    | 16 => ![2301248973971,112892816689,21762208713,387792507]
    | 17 => ![2102101427692,110326085996,19128177784,446833558]
    | 18 => ![2471208573971,116433175493,26471291985,351404783]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100167, 122531294, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,110189275972,12926732065,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 126100166, 122531294, 168453964, 182896826],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 3012415, 3886185, 2621165, 2621165, 2621165, 2621165, 3886185, 3886185, 3886185, 3886185, 5359286, 3097881, 3197804, 2263638, 2080039]⟩,
⟨49888,110261635739,10809486443,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 126100166, 122531294, 168522936, 182896826],[3157095, 3157095, 3157095, 3157095, 3157095, 3037820, 3037820, 2790321, 3037820, 3037820, 2987953, 3886185, 2600055, 2600055, 2600055, 2600055, 3886185, 3886185, 3886185, 3886185, 5334276, 3097881, 3197804, 2262489, 2080039]⟩,
⟨53272,110189275972,13942972578,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767890, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 126100166, 123825935, 168283329, 184116666],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 3089429, 3886185, 2689830, 2689830, 2689830, 2689830, 3886185, 3886185, 3886185, 3886185, 5429317, 3097881, 3161556, 2266479, 2065306]⟩,
⟨58946,110285194207,16483162052,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920451, 128920451, 137638170, 101767891, 156634866, 156634866, 156634866, 156634866, 101767891, 101767891, 101767891, 101767891, 77429210, 126100166, 122531294, 168979027, 182896826],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 2826193, 3886185, 2460457, 2460457, 2460457, 2460457, 3886185, 3886185, 3886185, 3886185, 5171618, 3097881, 3197804, 2254894, 2080039]⟩,
⟨51784,112490788085,10786324554,0,61995776,0,61995776,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 130304693, 126616824, 168632170, 184699555],[3089846, 3089846, 3089846, 3089846, 3089846, 2988367, 2988367, 2473924, 2988367, 2988367, 2949211, 3436606, 2566621, 2566621, 2566621, 2566621, 3436606, 3436606, 3436606, 3436606, 5295319, 2987233, 3083416, 2260670, 2058266]⟩,
⟨46746,110275708249,8757101194,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 157947545, 101767891, 179747323, 179747323, 179747323, 179747323, 101767891, 101767891, 101767891, 101767891, 83912446, 126100167, 122531294, 170236508, 182896826],[2790321, 2790321, 2790321, 2790321, 2790321, 3026529, 3026529, 2790321, 3026529, 3026529, 2438597, 3886185, 2118078, 2118078, 2118078, 2118078, 3886185, 3886185, 3886185, 3886185, 4757184, 3097881, 3197804, 2233954, 2080039]⟩,
⟨49416,110275708249,10639968499,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 126100166, 122531294, 168770017, 182896826],[3006699, 3006699, 3006699, 3006699, 3006699, 3026529, 3026529, 2790321, 3026529, 3026529, 2900322, 3886185, 2524430, 2524430, 2524430, 2524430, 3886185, 3886185, 3886185, 3886185, 5246158, 3097881, 3197804, 2258375, 2080039]⟩,
⟨48940,112873781688,10723986822,0,61995776,0,61995776,[152845925, 152845925, 152845925, 152845925, 152845925, 147041271, 147041271, 158847504, 147041271, 147041271, 151470370, 111414946, 172376174, 172376174, 172376174, 172376174, 111414946, 111414946, 111414946, 111414946, 81844777, 129354877, 125693890, 169835465, 185695463],[2523553, 2523553, 2523553, 2523553, 2523553, 2620215, 2620215, 2423611, 2620215, 2620215, 2546459, 3534491, 2207105, 2207105, 2207105, 2207105, 3534491, 3534491, 3534491, 3534491, 4880156, 3008090, 3109256, 2240632, 2046238]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 126157873, 122587367, 169233921, 182949659],[2782699, 2782699, 2782699, 2782699, 2782699, 3012947, 3012947, 2782699, 3012947, 3012947, 2735792, 3878955, 2382440, 2382440, 2382440, 2382440, 3878955, 3878955, 3878955, 3878955, 5080714, 3096266, 3196234, 2250649, 2079401]⟩,
⟨50132,116404999806,9449708319,0,61995776,0,61995776,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 159761895, 125332671, 181812087, 181812087, 170456466, 181812087, 125332671, 125332671, 125332671, 125332671, 84491630, 135069784, 131247054, 170348846, 186120362],[2335569, 2335569, 2335569, 2335569, 2335569, 2374352, 2374352, 1955354, 2374352, 2374352, 2408383, 3119370, 2093141, 2093141, 2230291, 2093141, 3119370, 3119370, 3119370, 3119370, 4722738, 2882594, 2966539, 2232083, 2041106]⟩,
⟨51867,110189275972,15729198776,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171802, 126171801, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767891, 101767891, 101767891, 101767891, 74496078, 126100166, 122531294, 168410120, 182896826],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 3032094, 3886185, 2638654, 2638654, 2638654, 2638654, 3886185, 3886185, 3886185, 3886185, 5377280, 3097881, 3197804, 2264368, 2080039]⟩]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 118483328785224972 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 ![5000000000000,1490000000000,0,0] 118483328785224972 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 118483328785224972 ≤ 120858193083641282 := by decide +kernel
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
  | none => ![1829373883304,110202112924,19080627909,476142869]
  | some i => match i.val with
    | 1 => ![440467567339,120123738787,19110635299,407106784]
    | 3 => ![440467567339,120123738787,19110635299,407106784]
    | 4 => ![440467567339,120123739779,19110635299,407106784]
    | 5 => ![1843888877944,110202112924,19080627909,472771061]
    | 7 => ![1866722748264,110202112924,19080627909,467467797]
    | 9 => ![1787398454844,110202112924,20178483909,485891613]
    | 10 => ![2017716234724,110291616053,19080627909,447861521]
    | 12 => ![1943922629664,110792844460,21721689232,449537557]
    | 13 => ![2434017894584,110285118704,19080627909,447861521]
    | 15 => ![1948521384124,110285118704,19080627909,448468829]
    | 16 => ![2314670497147,113102410752,21629599809,390635735]
    | 17 => ![2102101111304,110314514013,19128177609,446459045]
    | 18 => ![2471504897147,116417052816,26468032576,351364231]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 124997654, 165988896, 182393695],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3128750, 2304688, 2086116]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 124997654, 165988896, 182393695],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3128750, 2304688, 2086116]⟩,
⟨66736,119950516977,19109559587,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 90219103, 90219103, 107932151, 90219103, 90219103, 79277319, 95481129, 90219103, 90219103, 90219103, 90219103, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 124997654, 165988896, 182393695],[5098020, 5098020, 5098020, 5098020, 5098020, 4411260, 4411260, 3655585, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3128750, 2304688, 2086116]⟩,
⟨53888,110173758880,12930174289,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 120660071, 124997654, 167988820, 182393695],[3199557, 3199557, 3199557, 3199557, 3199557, 3095876, 3095876, 2790321, 3095876, 3095876, 3528829, 4151940, 3073313, 3073313, 3073313, 3073313, 4151940, 4151940, 4151940, 4151940, 5682280, 3250195, 3128750, 2271384, 2086116]⟩,
⟨49888,110173758880,10828524801,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 126171801, 126171801, 139271728, 126171801, 126171801, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 120889951, 124997654, 168057792, 182393695],[3157095, 3157095, 3157095, 3157095, 3157095, 3095876, 3095876, 2790321, 3095876, 3095876, 3490098, 4151940, 3037820, 3037820, 3037820, 3037820, 4151940, 4151940, 4151940, 4151940, 5653972, 3243759, 3128750, 2270235, 2086116]⟩,
⟨53272,110173758880,13946243781,0,61995776,0,61995776,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 120091355, 126292296, 167818185, 183613535],[3304608, 3304608, 3304608, 3304608, 3304608, 3161124, 3161124, 2616152, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5753141, 3266118, 3092502, 2274225, 2071383]⟩,
⟨58946,110269677115,16486596119,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 122410070, 124997654, 168513883, 182393695],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2790321, 3018918, 3018918, 3267052, 4151940, 2848370, 2848370, 2848370, 2848370, 4151940, 4151940, 4151940, 4151940, 5466787, 3201198, 3128750, 2262640, 2086116]⟩,
⟨51784,110765108363,11171360461,0,61995776,0,61995776,[129112783, 129112783, 129112783, 129112783, 129112783, 132531369, 132531369, 158551741, 132531369, 132531369, 116457948, 97617572, 132531369, 132531369, 132531369, 132531369, 97617572, 97617572, 97617572, 97617572, 72222443, 121667155, 128112468, 168290982, 184299016],[3013533, 3013533, 3013533, 3013533, 3013533, 2938336, 2938336, 2428536, 2938336, 2938336, 3367848, 4061628, 2938336, 2938336, 2938336, 2938336, 4061628, 4061628, 4061628, 4061628, 5558268, 3221999, 3041540, 2266352, 2063104]⟩,
⟨46746,110263148168,8759809025,0,61995776,0,61995776,[139271728, 139271728, 139271728, 139271728, 139271728, 128733356, 128733356, 139271728, 128733356, 128733356, 140367370, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 126601166, 124997654, 169771364, 182393695],[2790321, 2790321, 2790321, 2790321, 2790321, 3024156, 3024156, 2790321, 3024156, 3024156, 2766261, 4151940, 2408736, 2408736, 2408736, 2408736, 4151940, 4151940, 4151940, 4151940, 5003827, 3083854, 3128750, 2241699, 2086116]⟩,
⟨49416,110263148168,10642673929,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128733356, 128733356, 139271728, 128733356, 128733356, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 121713454, 124997654, 168304873, 182393695],[3006699, 3006699, 3006699, 3006699, 3006699, 3024156, 3024156, 2790321, 3024156, 3024156, 3361566, 4151940, 2932729, 2932729, 2932729, 2932729, 4151940, 4151940, 4151940, 4151940, 5552567, 3220702, 3128750, 2266120, 2086116]⟩,
⟨48940,113087178043,10679598029,0,61995776,0,61995776,[153737383, 153737383, 153737383, 153737383, 153737383, 146143235, 146143235, 157877364, 146143235, 146143235, 134544980, 104650093, 153114757, 153114757, 153114757, 153114757, 104650093, 104650093, 104650093, 104650093, 77996255, 125399642, 128003518, 169410863, 185225886],[2508707, 2508707, 2508707, 2508707, 2508707, 2639426, 2639426, 2439766, 2639426, 2639426, 2894118, 3769700, 2519076, 2519076, 2519076, 2519076, 3769700, 3769700, 3769700, 3769700, 5132394, 3117495, 3044591, 2247703, 2051910]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 129241735, 129241735, 139618808, 129241735, 129241735, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 123259612, 125053728, 168768776, 182446528],[2782699, 2782699, 2782699, 2782699, 2782699, 3010575, 3010575, 2782699, 3010575, 3010575, 3151790, 4144709, 2745491, 2745491, 2745491, 2745491, 4144709, 4144709, 4144709, 4144709, 5362175, 3177412, 3127180, 2258395, 2085478]⟩,
⟨50132,116393416327,9452234774,0,61995776,0,61995776,[164154103, 164154103, 164154103, 164154103, 164154103, 161821959, 161821959, 193196585, 161821959, 161821959, 142196171, 113545146, 161821959, 161821959, 161821959, 161821959, 113545146, 113545146, 113545146, 113545146, 80438697, 126978562, 133709571, 169884597, 185617972],[2335242, 2335242, 2335242, 2335242, 2335242, 2374078, 2374078, 1955642, 2374078, 2374078, 2726102, 3460426, 2374078, 2374078, 2374078, 2374078, 3460426, 3460426, 3460426, 3460426, 4963781, 3073288, 2912463, 2239814, 2047174]⟩,
⟨51867,110173758880,15732140808,0,61995776,0,61995776,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 120513943, 124997654, 167944976, 182393695],[3226549, 3226549, 3226549, 3226549, 3226549, 3095876, 3095876, 2790321, 3095876, 3095876, 3553450, 4151940, 3095876, 3095876, 3095876, 3095876, 4151940, 4151940, 4151940, 4151940, 5700274, 3254287, 3128750, 2272114, 2086116]⟩]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 115856036894408845 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 ![5000000000000,1490000000000,0,0] 115856036894408845 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 115856036894408845 ≤ 118230901192825155 := by decide +kernel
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
  | none => ![1448377390562,129525494510,26283627660,382491648]
  | some i => match i.val with
    | 1 => ![440467374900,125499998305,17858392777,406520032]
    | 3 => ![415725093819,126538540636,17858392777,432399505]
    | 4 => ![415725093819,126538539644,17858392777,432399505]
    | 5 => ![1106728539043,123775181397,18328924162,580140899]
    | 7 => ![1284456113683,123775181397,18328924162,580140899]
    | 9 => ![1126814280303,123789744597,18328924162,580140899]
    | 10 => ![1172989204863,123878739207,18708331762,569518003]
    | 12 => ![1008439804583,123775181397,20146215743,579485506]
    | 13 => ![1375986589303,123775181397,18328924162,580140899]
    | 15 => ![1108680468803,123775181397,18328924162,580140899]
    | 16 => ![1108949620583,123908229087,18328924162,580140899]
    | 17 => ![1197915374383,123775181397,18328924162,580140899]
    | 18 => ![975823111263,123792498447,21389701116,579364037]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125499218302,17857317065,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 130131271, 100095183, 100095183, 98064565, 89785933, 111599348, 111599348, 111599348, 111599348, 89785933, 89785933, 89785933, 89785933, 64796372, 126100166, 122531294, 166528777, 182896826],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2991041, 3956894, 3956894, 4042733, 4433138, 3528080, 3528080, 3528080, 3528080, 4433138, 4433138, 4433138, 4433138, 6215008, 3097881, 3197804, 2295697, 2080039]⟩,
⟨66736,125499218302,17857317065,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 126100166, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2991041, 4014962, 4014962, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,125499218302,17857317065,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2991041, 4014962, 4014962, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,123651074423,9940442772,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133784840, 122726252, 122726252, 117950936, 101767890, 134230418, 134230418, 134230418, 134230418, 101767890, 101767890, 101767890, 101767890, 71144576, 126100166, 123121552, 167760067, 183452980],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192346, 2910811, 3192346, 3192346, 3326047, 3886185, 2901026, 2901026, 2901026, 2901026, 3886185, 3886185, 3886185, 3886185, 5644070, 3097881, 3181278, 2275193, 2073322]⟩,
⟨49888,123651074423,7908689486,0,61995776,0,61995776,[123505358, 123505358, 123505358, 123505358, 123505358, 123422442, 123422442, 133784840, 123422442, 123422442, 126621422, 101767890, 144097596, 144097596, 144097596, 144097596, 101767890, 101767890, 101767890, 101767890, 73912401, 126100166, 123121552, 168296911, 183452980],[3170532, 3170532, 3170532, 3170532, 3170532, 3172853, 3172853, 2910811, 3172853, 3172853, 3083287, 3886185, 2684347, 2684347, 2684347, 2684347, 3886185, 3886185, 3886185, 3886185, 5423742, 3097881, 3181278, 2266253, 2073322]⟩,
⟨53272,123665693650,11101969790,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 133784840, 123841372, 123841372, 118930814, 101767890, 135345538, 135345538, 135345538, 135345538, 101767890, 101767890, 101767890, 101767890, 71457376, 126166605, 123121552, 167820738, 183452980],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2910811, 3161124, 3161124, 3298612, 3886185, 2876538, 2876538, 2876538, 2876538, 3886185, 3886185, 3886185, 3886185, 5619170, 3096021, 3181278, 2274183, 2073322]⟩,
⟨58946,123755153101,13502143712,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 121183470, 103132666, 137909103, 137909103, 137909103, 137909103, 103132666, 103132666, 103132666, 103132666, 72176477, 126573161, 123568967, 167960214, 183874544],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 3235541, 3828493, 2820244, 2820244, 2820244, 2820244, 3828493, 3828493, 3828493, 3828493, 5561928, 3084638, 3168751, 2271860, 2068231]⟩,
⟨51784,123651074423,8296226929,0,61995776,0,61995776,[96965310, 96965310, 96965310, 96965310, 96965310, 117269396, 117269396, 147051938, 117269396, 117269396, 113155888, 101767890, 128773562, 128773562, 128773562, 128773562, 101767891, 101767891, 101767891, 101767891, 69613882, 126100166, 125264939, 167463176, 183732037],[4089200, 4089200, 4089200, 4089200, 4089200, 3345129, 3345129, 2620038, 3345129, 3345129, 3473960, 3886185, 3023031, 3023031, 3023031, 3023031, 3886185, 3886185, 3886185, 3886185, 5768657, 3097881, 3121266, 2280137, 2069952]⟩,
⟨46746,123651074423,5873502825,0,61995776,0,61995776,[132306361, 132306361, 132306361, 132306361, 132306361, 123422441, 123422441, 133784840, 123422441, 123422441, 131086756, 101767890, 149179232, 149179232, 149179232, 149179232, 101767890, 101767890, 101767890, 101767890, 75337842, 126100166, 123121552, 168573388, 183452980],[2943277, 2943277, 2943277, 2943277, 2943277, 3172853, 3172853, 2910811, 3172853, 3172853, 2970059, 3886185, 2584613, 2584613, 2584613, 2584613, 3886185, 3886185, 3886185, 3886185, 5316283, 3097881, 3181278, 2261649, 2073322]⟩,
⟨49416,123651074423,7758926658,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133784840, 122834610, 122834610, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767890, 101767890, 101767890, 101767890, 71174971, 126100166, 123121552, 167765963, 183452980],[3701770, 3701770, 3701770, 3701770, 3701770, 3189312, 3189312, 2910811, 3189312, 3189312, 3323381, 3886185, 2898646, 2898646, 2898646, 2898646, 3886185, 3886185, 3886185, 3886185, 5641651, 3097881, 3181278, 2275095, 2073322]⟩,
⟨48940,123784739086,8454387479,0,61995776,0,61995776,[106629731, 106629731, 106629731, 106629731, 106629731, 122849564, 122849564, 133784840, 122849564, 122849564, 118059292, 101767890, 134353729, 134353729, 134353729, 134353729, 101767890, 101767890, 101767890, 101767890, 71179166, 126707617, 123121552, 167766776, 183452980],[3700869, 3700869, 3700869, 3700869, 3700869, 3188893, 3188893, 2910811, 3188893, 3188893, 3323013, 3886185, 2898318, 2898318, 2898318, 2898318, 3886185, 3886185, 3886185, 3886185, 5641317, 3080874, 3181278, 2275081, 2073322]⟩,
⟨54848,123651074423,10469285896,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767890, 101767890, 101767891, 72564664, 126100166, 123121552, 168035506, 183452980],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2910811, 3172853, 3172853, 3201494, 3886185, 2789855, 2789855, 2789855, 2789855, 3886185, 3886185, 3886185, 3886185, 5531027, 3097881, 3181278, 2270606, 2073322]⟩,
⟨50132,123668482055,7865481753,0,61995776,0,61995776,[93829092, 93829092, 93829092, 93829092, 93829092, 115458567, 115458567, 156129107, 115458567, 115458567, 111564676, 102146361, 126962732, 126962732, 126962732, 126962732, 102146361, 102146361, 102146361, 102146361, 69105929, 126179277, 126179277, 167364654, 183650495],[4228930, 4228930, 4228930, 4228930, 4228930, 3395829, 3395829, 2468879, 3395829, 3395829, 3529285, 3870187, 3073731, 3073731, 3073731, 3073731, 3870187, 3870187, 3870187, 3870187, 5814762, 3095666, 3095666, 2281778, 2070937]⟩,
⟨72374,129524714507,26282469223,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 134618342, 123253832, 153198245, 153198245, 153198245, 153198245, 123253832, 123253832, 123253832, 123253832, 76465209, 133892594, 132462964, 168792051, 184831881],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 1974851, 2737128, 2737128, 2892507, 3177574, 2517686, 2517686, 2517686, 2517686, 3177574, 3177574, 3177574, 3177574, 5238300, 2908444, 2939838, 2258008, 2056668]⟩]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 123438156552615617 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 ![5000000000000,1490000000000,0,0] 123438156552615617 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 123438156552615617 ≤ 125979996645801129 := by decide +kernel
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
  | none => ![942322088264,113810552337,22603553516,462724425]
  | some i => match i.val with
    | 1 => ![440467374902,124239956609,18142761623,406520032]
    | 3 => ![415725093821,124239956609,18142761623,431777519]
    | 4 => ![415725093821,124239956609,18142761623,431777519]
    | 5 => ![757043947825,111603434278,18112754407,587647545]
    | 7 => ![990685570105,111603434278,18112754407,587647545]
    | 9 => ![742028721525,111603434278,18112754407,594729820]
    | 10 => ![828643949325,111623621197,18112754407,587647545]
    | 12 => ![663453288264,111603434278,18589748732,668068934]
    | 13 => ![1054245779505,111603434278,18112754407,587647545]
    | 15 => ![853301629185,111603434278,18112754407,587647545]
    | 16 => ![663453285825,111603434278,18112754407,668068934]
    | 17 => ![835221780465,111603434278,18112754407,587647545]
    | 18 => ![663453288264,111603434278,21010642028,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 126100166, 122531294, 166528777, 182896826],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 3836224, 4207230, 3348225, 3348225, 3348225, 3348225, 4207230, 4207230, 4207230, 4207230, 6215008, 3097881, 3197804, 2295697, 2080039]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098202, 58098202, 58098202, 58098202, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 126100166, 122531294, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 3887250, 4263049, 3386685, 3386685, 3386685, 3386685, 4263049, 4263049, 4263049, 4263049, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 126100166, 122531294, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 3887250, 4263049, 3386685, 3386685, 3386685, 3386685, 4263049, 4263049, 4263049, 4263049, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,111479327304,12640554368,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767890, 101767890, 101767890, 101767890, 68872021, 126100166, 122531294, 167319285, 182896826],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 3388589, 3886185, 2956849, 2956849, 2956849, 2956849, 3886185, 3886185, 3886185, 3886185, 5835993, 3097881, 3197804, 2282533, 2080039]⟩,
⟨49888,111479327304,10545675833,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 127115414, 101767891, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767891, 101767891, 72510617, 126100166, 122531294, 168025023, 182896826],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 3069456, 3886185, 2672002, 2672002, 2672002, 2672002, 3886185, 3886185, 3886185, 3886185, 5535329, 3097881, 3197804, 2270781, 2080039]⟩,
⟨53272,111529827567,13660366999,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359972, 120359972, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 126100166, 122531294, 167273930, 182896826],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 3410376, 3886185, 2975155, 2975155, 2975155, 2975155, 3886185, 3886185, 3886185, 3886185, 5857217, 3097881, 3197804, 2283288, 2080039]⟩,
⟨58946,111600346139,16192107561,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 126100167, 122531294, 167535560, 182896826],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 3290790, 3886185, 2869557, 2869557, 2869557, 2869557, 3886185, 3886185, 3886185, 3886185, 5736211, 3097881, 3197804, 2278931, 2080039]⟩,
⟨51784,111479327304,11012003001,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767890, 101767890, 101767890, 67414494, 126100166, 123094142, 167036585, 183378969],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3097881, 3182045, 2287241, 2074216]⟩,
⟨46746,111479327304,8497612676,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 130216219, 101767890, 148188544, 148188544, 148188544, 148188544, 101767890, 101767890, 101767891, 101767891, 73500467, 126100166, 122531294, 168217013, 182896826],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 2989176, 3886185, 2601110, 2601110, 2601110, 2601110, 3886185, 3886185, 3886185, 3886185, 5456534, 3097881, 3197804, 2267583, 2080039]⟩,
⟨49416,111479327304,10380710037,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767891, 101767891, 101767891, 70371080, 126100166, 122531294, 167610041, 182896826],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 3257110, 3886185, 2839495, 2839495, 2839495, 2839495, 3886185, 3886185, 3886185, 3886185, 5705643, 3097881, 3197804, 2277691, 2080039]⟩,
⟨48940,111479327304,11014048696,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 126100166, 122531294, 167036585, 182896826],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3097881, 3197804, 2287241, 2080039]⟩,
⟨54848,111496267462,13177112266,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 126100166, 122531294, 167555429, 182896826],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 3281805, 3886185, 2861538, 2861538, 2861538, 2861538, 3886185, 3886185, 3886185, 3886185, 5728057, 3097881, 3197804, 2278601, 2080039]⟩,
⟨50132,111479327304,10524038919,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767891, 101767891, 67414494, 126100166, 125948969, 167036585, 183378969],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2514965, 3380738, 3380738, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5968287, 3097881, 3102115, 2287241, 2074216]⟩,
⟨63174,113779519627,22602445679,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 164774907, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 130849246, 127792861, 167878936, 184076141],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2324904, 2961425, 2961425, 3135516, 3436820, 2730965, 2730965, 2730965, 2730965, 3436820, 3436820, 3436820, 3436820, 5595285, 2975275, 3050489, 2273213, 2065796]⟩]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 115459573378983301 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 ![5000000000000,1490000000000,0,0] 115459573378983301 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 115459573378983301 ≤ 117893573602106713 := by decide +kernel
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
  | none => ![1448377313740,131088656751,25988705936,383207715]
  | some i => match i.val with
    | 1 => ![440467389574,122797792400,18468232258,406520032]
    | 3 => ![415725016997,122970234208,18468232258,432399505]
    | 4 => ![415725016997,122970234208,18468232258,432399505]
    | 5 => ![1139398216637,120544948872,18438224869,647669574]
    | 7 => ![1311578218857,120409537493,18438224869,647669574]
    | 9 => ![1159483626837,120583628427,18438224869,647669574]
    | 10 => ![1205658551397,120678187957,18708331969,636251558]
    | 12 => ![1041109313740,120409536501,20251163379,647669574]
    | 13 => ![1375855835277,120409536501,18438224869,647669574]
    | 15 => ![1108680483477,120409536501,18438224869,647669574]
    | 16 => ![1103763911417,120476295895,18438224869,647669574]
    | 17 => ![1197915389057,120569087366,18438224869,647669574]
    | 18 => ![1007095713740,120409536501,20131597923,647669574]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481129, 98281421, 98281421, 98281421, 98281421, 95481129, 95481129, 95481129, 95481129, 60738826, 114243557, 116175691, 166063633, 182393695],[5985859, 5985859, 5985859, 5985859, 5985859, 4033566, 4033566, 2930213, 4033566, 4033566, 4611510, 4151940, 4033566, 4033566, 4033566, 4033566, 4151940, 4151940, 4151940, 4151940, 6644448, 3436142, 3375751, 2303443, 2086116]⟩,
⟨66736,122797012397,18467156546,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481129, 96907750, 96907750, 96907750, 96907750, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 116175691, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 4091633, 4091633, 2971004, 4091633, 4091633, 4683299, 4151940, 4091633, 4091633, 4091633, 4091633, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3375751, 2304688, 2086116]⟩,
⟨66736,122797012397,18467156546,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481129, 96907750, 96907750, 96907750, 96907750, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 116175691, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 4091633, 4091633, 2971004, 4091633, 4091633, 4683299, 4151940, 4091633, 4091633, 4091633, 4091633, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3375751, 2304688, 2086116]⟩,
⟨53888,120521742216,10634636145,0,61995776,0,61995776,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 118676259, 116175691, 167393605, 182393695],[3599074, 3599074, 3599074, 3599074, 3599074, 3192346, 3192345, 2893291, 3192345, 3192345, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5951830, 3305739, 3375751, 2281295, 2086116]⟩,
⟨49888,120381182456,8617105491,0,61995776,0,61995776,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481129, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 119559449, 116175691, 167913692, 182393695],[3097515, 3097515, 3097515, 3097515, 3097515, 3305120, 3305120, 2893291, 3305120, 3305120, 3373898, 4151940, 2943736, 2943736, 2943736, 2943736, 4151940, 4151940, 4151940, 4151940, 5713113, 3281011, 3375751, 2272635, 2086116]⟩,
⟨53272,120560656003,11756551803,0,61995776,0,61995776,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841373, 134582654, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 118878469, 116175691, 167454275, 182393695],[3531924, 3531924, 3531924, 3531924, 3531924, 3161124, 3161124, 2893291, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5923438, 3300077, 3375751, 2280285, 2086116]⟩,
⟨58946,120650115454,14189315384,0,61995776,0,61995776,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 119343333, 116494214, 167593751, 182693814],[3382667, 3382667, 3382667, 3382667, 3382667, 3089348, 3089348, 2849996, 3089348, 3089348, 3546327, 4110868, 3089348, 3089348, 3089348, 3089348, 4110868, 4110868, 4110868, 4110868, 5858168, 3287062, 3366832, 2277962, 2082491]⟩,
⟨51784,120381182456,9025809484,0,61995776,0,61995776,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 147817977, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 117686740, 118313945, 167096713, 183310580],[3956411, 3956411, 3956411, 3956411, 3956411, 3345129, 3345129, 2607281, 3345129, 3345129, 3832117, 4151940, 3345129, 3345129, 3345129, 3345129, 4151940, 4151940, 4151940, 4151940, 6090765, 3333444, 3315883, 2286239, 2075042]⟩,
⟨46746,120381182456,6578459610,0,61995776,0,61995776,[132293795, 132293795, 132293795, 132293795, 132293795, 118698348, 118698348, 134582654, 118698348, 118698348, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481128, 95481128, 95481128, 71278261, 119559449, 116175691, 168107849, 182393695],[2943553, 2943553, 2943553, 2943553, 2943553, 3305120, 3305120, 2893291, 3305120, 3305120, 3286101, 4151940, 2865372, 2865372, 2865372, 2865372, 4151940, 4151940, 4151940, 4151940, 5633428, 3281011, 3375751, 2269401, 2086116]⟩,
⟨49416,120381182456,8463258446,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 118698348, 118698348, 134582654, 118698348, 118698348, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481128, 95481128, 95481128, 67117425, 118367010, 116175691, 167300819, 182393695],[3701770, 3701770, 3701770, 3701770, 3701770, 3305120, 3305120, 2893291, 3305120, 3305120, 3710824, 4151940, 3240094, 3240094, 3240094, 3240094, 4151940, 4151940, 4151940, 4151940, 5995250, 3314397, 3375751, 2282841, 2086116]⟩,
⟨48940,120452704256,9147487432,0,61995776,0,61995776,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481128, 120747889, 120747889, 120747889, 120747889, 95481128, 95481128, 95481128, 95481128, 67040858, 118317513, 116175691, 167285968, 182393695],[3718207, 3718207, 3718207, 3718207, 3718207, 3247736, 3247736, 2893291, 3247736, 3247736, 3719163, 4151940, 3247736, 3247736, 3247736, 3247736, 4151940, 4151940, 4151940, 4151940, 6002200, 3315783, 3375751, 2283088, 2086116]⟩,
⟨54848,120546036776,11161020684,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 119265379, 116175691, 167570362, 182393695],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2893291, 3172853, 3172853, 3559461, 4151940, 3101385, 3101385, 3101385, 3101385, 4151940, 4151940, 4151940, 4151940, 5869114, 3289244, 3375751, 2278352, 2086116]⟩,
⟨50132,120381182456,8582469443,0,61995776,0,61995776,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 146945236, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 117344309, 118172948, 166993971, 183225546],[4094664, 4094664, 4094664, 4094664, 4094664, 3398001, 3398001, 2621815, 3398001, 3398001, 3902262, 4151940, 3398001, 3398001, 3398001, 3398001, 4151940, 4151940, 4151940, 4151940, 6139139, 3343031, 3319831, 2287950, 2076069]⟩,
⟨72374,131066816822,25987547499,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 121786890, 125040426, 168326907, 184328750],[2790425, 2790425, 2790425, 2790425, 2790425, 2776957, 2776957, 2004473, 2776957, 2776957, 3187044, 3198071, 2776957, 2776957, 2776957, 2776957, 3198071, 3198071, 3198071, 3198071, 5543524, 3218646, 3127552, 2265753, 2062745]⟩]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 120842900694654070 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 ![5000000000000,1490000000000,0,0] 120842900694654070 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 120842900694654070 ≤ 123384740787839582 := by decide +kernel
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
  | none => ![1448377390562,126224502147,26935777674,382702649]
  | some i => match i.val with
    | 1 => ![440467374900,121719149967,18738339375,406520032]
    | 3 => ![415725093819,121907108667,18738339375,432399505]
    | 4 => ![415725093819,121907108667,18738339375,432399505]
    | 5 => ![1106728539043,119844369087,18708332159,524086649]
    | 7 => ![1293550994003,119844369087,18708332159,524086649]
    | 9 => ![1126814280303,119844369087,18708332159,524086649]
    | 10 => ![1172989204863,119878544046,18708332159,524086649]
    | 12 => ![1010305790562,119844369087,20123648197,559181882]
    | 13 => ![1375533037103,119844369087,18708332159,524086649]
    | 15 => ![1108680468803,119844369087,18708332159,524086649]
    | 16 => ![1090948233083,119844369087,18708332159,524086649]
    | 17 => ![1197915374383,119844369087,18708332159,524086649]
    | 18 => ![1010305790562,119844369087,21744452645,559181882]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 133850054, 130061845, 166528777, 182896826],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2876354, 3956894, 3956894, 3089535, 4143693, 2689924, 2689924, 2689924, 2689924, 4143693, 4143693, 4143693, 4143693, 5970682, 2909379, 2992566, 2295697, 2080039]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841801, 64841802, 64841801, 64841801, 64841801, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 3123331, 4182316, 2720089, 2720089, 2720089, 2720089, 4182316, 4182316, 4182316, 4182316, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 3123331, 4182316, 2720089, 2720089, 2720089, 2720089, 4182316, 4182316, 4182316, 4182316, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,119727726151,10810776181,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726252, 122726252, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168382, 107168382, 107168382, 73736308, 133850054, 130061845, 167760067, 182896826],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192346, 2849996, 3192346, 3192346, 2636321, 3682141, 2296597, 2296597, 2296597, 2296597, 3682141, 3682141, 3682141, 3682141, 5437760, 2909379, 2992566, 2275193, 2080039]⟩,
⟨49888,119727726151,8758675583,0,61995776,0,61995776,[124379841, 124379841, 124379841, 124379841, 124379841, 122726252, 122726252, 136554239, 122726252, 122726252, 150733211, 107168382, 176846817, 176846817, 176846817, 176846817, 107168382, 107168382, 107168382, 107168382, 76645768, 133850054, 130061845, 168324383, 182896826],[3146048, 3146048, 3146048, 3146048, 3146048, 3192346, 3192346, 2849996, 3192346, 3192346, 2558735, 3682141, 2153110, 2153110, 2153110, 2153110, 3682141, 3682141, 3682141, 3682141, 5225811, 2909379, 2992566, 2265796, 2080039]⟩,
⟨53272,119766639938,11923940638,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841372, 123841372, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 133850054, 130061845, 167820738, 182896826],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2849996, 3161124, 3161124, 2616498, 3682141, 2278028, 2278028, 2278028, 2278028, 3682141, 3682141, 3682141, 3682141, 5412860, 2909379, 2992566, 2274183, 2080039]⟩,
⟨58946,119856099389,14365038003,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 133850054, 130061845, 167960214, 182896826],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 2578985, 3682141, 2235337, 2235337, 2235337, 2235337, 3682141, 3682141, 3682141, 3682141, 5355686, 2909379, 2992566, 2271860, 2080039]⟩,
⟨51784,119727726151,9171609506,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 133850054, 131731205, 167468812, 183736702],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2623089, 3342228, 3342228, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5557295, 2909379, 2955907, 2280043, 2069896]⟩,
⟨46746,119727726151,6719338410,0,61995776,0,61995776,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 150733211, 107168382, 170456466, 181398347, 181398347, 170456466, 107168382, 107168382, 107168382, 107168382, 77922510, 133850054, 130061845, 168572018, 182896826],[2944235, 2944235, 2944235, 2944235, 2944235, 3192345, 3192345, 2849996, 3192345, 3192345, 2558735, 3682141, 2230291, 2098138, 2098138, 2230291, 3682141, 3682141, 3682141, 3682141, 5137495, 2909379, 2992566, 2261672, 2080039]⟩,
⟨49416,119727726151,8604012346,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168382, 107168383, 107168383, 73766703, 133850054, 130061845, 167765963, 182896826],[3701770, 3701770, 3701770, 3701770, 3701770, 3192346, 3192346, 2849996, 3192346, 3192346, 2634230, 3682141, 2294793, 2294793, 2294793, 2294793, 3682141, 3682141, 3682141, 3682141, 5435340, 2909379, 2992566, 2275095, 2080039]⟩,
⟨48940,119727726151,9298290865,0,61995776,0,61995776,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 133850054, 130061845, 167712401, 182896826],[3761052, 3761052, 3761052, 3761052, 3761052, 3216875, 3216875, 2849996, 3216875, 3216875, 2653226, 3682141, 2311187, 2311187, 2311187, 2311187, 3682141, 3682141, 3682141, 3682141, 5457323, 2909379, 2992566, 2275987, 2080039]⟩,
⟨54848,119752020711,11337910177,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 133850054, 130061845, 168035506, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2849996, 3172853, 3172853, 2558735, 3682141, 2217237, 2217237, 2217237, 2217237, 3682141, 3682141, 3682141, 3682141, 5328834, 2909379, 2992566, 2270606, 2080039]⟩,
⟨50132,119727726151,8724993758,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 133850054, 133642531, 167468812, 183736702],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2425769, 3342228, 3342228, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5557295, 2909379, 2913936, 2280043, 2069896]⟩,
⟨72374,126114718013,26934619237,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 162952050, 123345315, 185442545, 185442545, 185442545, 170456466, 123345315, 123345315, 123345315, 123345315, 79056941, 141642482, 139724888, 168792051, 184831881],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 1974851, 2737128, 2737128, 2355259, 3175013, 2049293, 2049293, 2049293, 2230291, 3175013, 3175013, 3175013, 3175013, 5059024, 2738261, 2780370, 2258008, 2056668]⟩]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 125411616637633799 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 ![5000000000000,1490000000000,0,0] 125411616637633799 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 125411616637633799 ≤ 127953456730819311 := by decide +kernel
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
  | none => ![1448377390562,133520991889,25519502631,383144940]
  | some i => match i.val with
    | 1 => ![440467374900,128372963888,17210015895,406520032]
    | 3 => ![415725093819,129411505226,17210015895,432399505]
    | 4 => ![415725093819,129411505226,17210015895,432399505]
    | 5 => ![1118581480223,112455387452,17180008679,599357804]
    | 7 => ![1263111020183,112455387452,17180008679,599357804]
    | 9 => ![1135073896243,112455387452,17180008679,599357804]
    | 10 => ![1172989204863,112533903152,17180008679,599357804]
    | 12 => ![1045070190562,112635505962,18014116979,598714346]
    | 13 => ![1377360488303,112455387452,17180008679,599357804]
    | 15 => ![1108680468803,112455387452,17180008679,599357804]
    | 16 => ![1163461298063,112455387452,17180008679,599357804]
    | 17 => ![1197915374383,112455387452,17180008679,599357804]
    | 18 => ![1067604199303,112687816862,19311410301,539673868]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 126100166, 122531294, 166528777, 182896826],[5985859, 5985859, 5985859, 5985859, 5985859, 4749771, 4749771, 4255074, 4749771, 4749771, 4184210, 4590111, 2965975, 2965975, 2965975, 2965975, 4590111, 4590111, 4590111, 4590111, 6215008, 3097881, 3197804, 2295697, 2080039]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100167, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,128372183885,17208940183,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,112331280479,12451561890,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 126100166, 122531294, 167795870, 182896826],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3134166, 3500250, 3500250, 3403563, 4041114, 2410490, 2410490, 2410490, 2410490, 4041114, 4041114, 4041114, 4041114, 5629376, 3097881, 3197804, 2274597, 2080039]⟩,
⟨49888,112331280479,10361101764,0,61995776,0,61995776,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 126100166, 122531294, 168232436, 182896826],[3227997, 3227997, 3227997, 3227997, 3227997, 3500250, 3500250, 3117524, 3500250, 3500250, 3206149, 4041114, 2247758, 2247758, 2247758, 2247758, 4041114, 4041114, 4041114, 4041114, 5450204, 3097881, 3197804, 2267327, 2080039]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 126100166, 122531294, 167845687, 182896826],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3117524, 3461479, 3461479, 3381035, 4041114, 2391920, 2391920, 2391920, 2391920, 4041114, 4041114, 4041114, 4041114, 5608931, 3097881, 3197804, 2273767, 2080039]⟩,
⟨58946,112513742644,15989965019,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 126100166, 122531294, 167960214, 182896826],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3117524, 3378474, 3378474, 3329247, 4041114, 2349230, 2349230, 2349230, 2349230, 4041114, 4041114, 4041114, 4041114, 5561928, 3097881, 3197804, 2271860, 2080039]⟩,
⟨51784,112331280479,10821914099,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 126100166, 123514912, 167573821, 183823613],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 3528193, 4041114, 2493259, 2493259, 2493259, 2493259, 4041114, 4041114, 4041114, 4041114, 5720508, 3097881, 3170264, 2278294, 2068846]⟩,
⟨46746,112331280479,8313939889,0,61995776,0,61995776,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102845, 98102844, 75359236, 126100166, 122531294, 168577538, 182896826],[3117524, 3117524, 3117524, 3117524, 3117524, 3500250, 3500250, 3117524, 3500250, 3500250, 3050094, 4041114, 2149662, 2149662, 2149662, 2149662, 4041114, 4041114, 4041114, 4041114, 5314803, 3097881, 3197804, 2261580, 2080039]⟩,
⟨49416,112331280479,10197200090,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 126100166, 122531294, 167765963, 182896826],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3154977, 3523526, 3523526, 3420296, 4041114, 2421638, 2421638, 2421638, 2421638, 4041114, 4041114, 4041114, 4041114, 5641651, 3097881, 3197804, 2275095, 2080039]⟩,
⟨48940,112433171694,10815638555,0,61995776,0,61995776,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 126100166, 122531294, 167931434, 182896826],[3518626, 3518626, 3518626, 3518626, 3518626, 3396510, 3396510, 3117524, 3396510, 3396510, 3342261, 4041114, 2359958, 2359958, 2359958, 2359958, 4041114, 4041114, 4041114, 4041114, 5573739, 3097881, 3197804, 2272339, 2080039]⟩,
⟨54848,112348664622,12987216736,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 126100166, 122531294, 168035506, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3117524, 3476044, 3476044, 3295200, 4041114, 2321165, 2321165, 2321165, 2321165, 4041114, 4041114, 4041114, 4041114, 5531027, 3097881, 3197804, 2270606, 2080039]⟩,
⟨50132,112564878237,10287271130,0,61995776,0,61995776,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 127161771, 125045094, 167641888, 183879948],[3848719, 3848719, 3848719, 3848719, 3848719, 3620090, 3620090, 3241319, 3620090, 3620090, 3489970, 3826423, 2467887, 2467887, 2467887, 2467887, 3826423, 3826423, 3826423, 3826423, 5692572, 3068158, 3127422, 2277161, 2068165]⟩,
⟨72374,133520211886,25518344194,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 133892594, 132326469, 168792051, 184831881],[2790425, 2790425, 2790425, 2790425, 2790425, 2890751, 2890751, 2578211, 2890751, 2890751, 2966002, 3263369, 2091668, 2091668, 2091668, 2091668, 3263369, 3263369, 3263369, 3263369, 5238300, 2908444, 2942836, 2258008, 2056668]⟩]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 121570873381224751 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 ![5000000000000,1490000000000,0,0] 121570873381224751 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 121570873381224751 ≤ 124112713474410263 := by decide +kernel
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
  | none => ![942322022556,116485132064,22087021752,462779086]
  | some i => match i.val with
    | 1 => ![440467389573,131011975903,16614438143,406520032]
    | 3 => ![415725016996,131184417711,16614438143,431777519]
    | 4 => ![415725016996,131184417711,16614438143,431777519]
    | 5 => ![757043962496,112257729541,16584430754,642664616]
    | 7 => ![980922294316,112218879948,16584430754,642664616]
    | 9 => ![777857373636,112293565978,16584430754,642664616]
    | 10 => ![828643963996,112343612676,16584430754,642664616]
    | 12 => ![699715626536,112397208146,16976091854,642664616]
    | 13 => ![1017902358436,112218879948,16584430754,642664616]
    | 15 => ![823028193216,112218880940,16584430754,642664616]
    | 16 => ![681940353016,112532099786,16584430754,649472691]
    | 17 => ![835221464076,112269755542,16584430754,642664616]
    | 18 => ![686719211439,112495616326,19738516369,644665635]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 114243557, 115628492, 166063633, 182393695],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3436142, 3391071, 2303443, 2086116]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 115628492, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3391071, 2304688, 2086116]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 115628492, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3391071, 2304688, 2086116]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 116878265, 115628492, 166854141, 182393695],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 5029754, 4330601, 3578321, 3578321, 3578321, 3578321, 4330601, 4330601, 4330601, 4330601, 6213150, 3356080, 3391071, 2290279, 2086116]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 118996312, 115628492, 167530388, 182393695],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 4402020, 4330601, 3120523, 3120523, 3120523, 3120523, 4330601, 4330601, 4330601, 4330601, 5887820, 3296778, 3391071, 2279018, 2086116]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816083, 111561611, 111561611, 111561611, 111561611, 91816083, 91816083, 91816083, 91816083, 65138611, 117087803, 115628492, 166917010, 182393695],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 4960404, 4330601, 3529392, 3529392, 3529392, 3529392, 4330601, 4330601, 4330601, 4330601, 6179874, 3350213, 3391071, 2289232, 2086116]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 117599094, 115628492, 167070416, 182393695],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 4813050, 4330601, 3410000, 3410000, 3410000, 3410000, 4330601, 4330601, 4330601, 4330601, 6103071, 3335898, 3391071, 2286677, 2086116]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816083, 91816083, 91816083, 63921676, 116301114, 116090356, 166680975, 182828874],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 5223214, 4330601, 3713092, 3713092, 3713092, 3713092, 4330601, 4330601, 4330601, 4330601, 6304805, 3372239, 3378140, 2293163, 2080860]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714414, 121051310, 106714414, 106714414, 92206133, 91816082, 127791839, 127791839, 127791839, 127791839, 91816082, 91816082, 91816082, 91816082, 68876932, 118996312, 115628492, 167642090, 182393695],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 4310901, 4330601, 3050517, 3050517, 3050517, 3050517, 4330601, 4330601, 4330601, 4330601, 5835547, 3296778, 3391071, 2277157, 2086116]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[101608375, 101608375, 101608375, 101608375, 101608375, 106714414, 106714414, 121051310, 106714414, 106714414, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816083, 91816082, 91816082, 91816082, 65842076, 117542559, 115628492, 167053453, 182393695],[3892928, 3892928, 3892928, 3892928, 3892928, 3697925, 3697925, 3239241, 3697925, 3697925, 4829344, 4330601, 3423201, 3423201, 3423201, 3423201, 4330601, 4330601, 4330601, 4330601, 6111009, 3337481, 3391071, 2286960, 2086116]⟩,
⟨48940,112405502363,10821394080,0,61995776,0,61995776,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816083, 91816083, 91816083, 63644853, 116122161, 115628492, 166627283, 182393695],[4740672, 4740672, 4740672, 4740672, 4740672, 3810928, 3810928, 3410683, 3810928, 3810928, 5283199, 4330601, 3754880, 3754880, 3754880, 3754880, 4330601, 4330601, 4330601, 4330601, 6333224, 3377249, 3391071, 2294057, 2086116]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 115628492, 167090284, 182393695],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 4793965, 4330601, 3396343, 3396343, 3396343, 3396343, 4330601, 4330601, 4330601, 4330601, 6093773, 3334044, 3391071, 2286347, 2086116]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 116170270, 119348287, 166641717, 182934003],[4705584, 4705584, 4705584, 4705584, 4705584, 3797270, 3797270, 3399301, 3797270, 3797270, 5267073, 4330601, 3743646, 3743646, 3743646, 3743646, 4330601, 4330601, 4330601, 4330601, 6325584, 3375902, 3286923, 2293816, 2079590]⟩,
⟨63174,116459991940,22085913915,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 118743542, 122083210, 167413792, 183573010],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 4497131, 3681055, 3193596, 3193596, 3193596, 3193596, 3681055, 3681055, 3681055, 3681055, 5942383, 3303855, 3210350, 2280959, 2071873]⟩]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 110798477949044856 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 ![5000000000000,1490000000000,0,0] 110798477949044856 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 110798477949044856 ≤ 113232478172168268 := by decide +kernel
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
  | none => ![1448377390563,109693114861,30098170376,383104458]
  | some i => match i.val with
    | 1 => ![440467374901,124543194252,18074326317,406520032]
    | 3 => ![415725093820,125581735592,18074326317,432399505]
    | 4 => ![415725093820,125581735592,18074326317,432399505]
    | 5 => ![1071753374284,102828567091,18044319103,626857635]
    | 7 => ![1233910535004,102828567091,18044319103,626857635]
    | 9 => ![1068516269604,102847584750,18044319103,626857635]
    | 10 => ![1172989204864,103133545183,18070936825,626857635]
    | 12 => ![998335390563,102828567091,18793613860,605870483]
    | 13 => ![1376326918984,102828567091,18044319103,626857635]
    | 15 => ![1108680468804,102828567091,18044319103,626857635]
    | 16 => ![1122453226924,103336971829,18044319103,626857635]
    | 17 => ![1197915374384,102828567091,18044319103,626857635]
    | 18 => ![1137818590563,103579492291,22137769700,512239411]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5985859, 5985859, 5985859, 5985859, 5985859, 5307384, 5307384, 5765058, 5307384, 5307384, 4314944, 4731234, 2510938, 2510938, 2510938, 2510938, 4731234, 4731234, 4731234, 4731234, 6215008, 3097881, 3197804, 2295697, 2080039]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 4375909, 4796962, 2544453, 2544453, 2544453, 2544453, 4796962, 4796962, 4796962, 4796962, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,102704460117,14587121316,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 126100166, 122531294, 167654421, 182896826],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4061074, 3778393, 3778393, 3573042, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5687429, 3097881, 3197804, 2276952, 2080039]⟩,
⟨49888,102704460117,12446734469,0,61995776,0,61995776,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 126100166, 122531294, 168144233, 182896826],[3306608, 3306608, 3306608, 3306608, 3306608, 3778393, 3778393, 3590480, 3778393, 3778393, 3318595, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5486403, 3097881, 3197804, 2268795, 2080039]⟩,
⟨53272,102829040700,15494605172,0,61995776,0,61995776,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515182, 105515182, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 126100166, 122531294, 167644643, 182896826],[3845012, 3845012, 3845012, 3845012, 3845012, 3739621, 3739621, 4071347, 3739621, 3739621, 3578533, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5691442, 3097881, 3197804, 2277115, 2080039]⟩,
⟨58946,103115440751,18069890469,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 126100166, 122531294, 167960214, 182896826],[3486773, 3486773, 3486773, 3486773, 3486773, 3650488, 3650488, 3749503, 3650488, 3650488, 3401809, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5561928, 3097881, 3197804, 2271860, 2080039]⟩,
⟨51784,102704460117,12969862798,0,61995776,0,61995776,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 126100166, 123415251, 167432654, 183706776],[4130271, 4130271, 4130271, 4130271, 4130271, 3969092, 3969092, 4315311, 3969092, 3969092, 3697576, 4131016, 2139864, 2139864, 2139864, 2139864, 4131016, 4131016, 4131016, 4131016, 5782940, 3097881, 3173055, 2280645, 2070257]⟩,
⟨46746,102704460117,10389388376,0,61995776,0,61995776,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 125164877, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75343142, 126100166, 122531294, 168574416, 182896826],[2956430, 2956430, 2956430, 2956430, 2956430, 3778393, 3778393, 3254773, 3778393, 3778393, 3124068, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5315916, 3097881, 3197804, 2261632, 2080039]⟩,
⟨49416,102704460117,12270808535,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 126100166, 122531294, 167765963, 182896826],[3701770, 3701770, 3701770, 3701770, 3701770, 3778393, 3778393, 3943883, 3778393, 3778393, 3510405, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5641651, 3097881, 3197804, 2275095, 2080039]⟩,
⟨48940,103319181525,12711448917,0,61995776,0,61995776,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71389460, 126100166, 122531294, 167807565, 182896826],[3655725, 3655725, 3655725, 3655725, 3655725, 3587080, 3587080, 3900174, 3587080, 3587080, 3487044, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5624577, 3097881, 3197804, 2274402, 2080039]⟩,
⟨54848,102782237963,15118408326,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 126100166, 122531294, 168035506, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3684438, 3754187, 3754187, 3367762, 4206511, 2150289, 2150289, 2150289, 2150289, 4206511, 4206511, 4206511, 4206511, 5531027, 3097881, 3197804, 2270606, 2080039]⟩,
⟨50132,103458811614,12273380846,0,61995776,0,61995776,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 129239653, 127358831, 167853977, 184055484],[3604355, 3604355, 3604355, 3604355, 3604355, 3543624, 3543624, 3851411, 3543624, 3543624, 3460981, 3794214, 2002834, 2002834, 2002834, 2002834, 3794214, 3794214, 3794214, 3794214, 5605528, 3010621, 3062641, 2273629, 2066045]⟩,
⟨72374,109579031753,30097011939,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 214550172, 214550172, 214550172, 202924354, 117816680, 117816680, 117816680, 117816680, 76465209, 133892594, 136706607, 168792051, 184831881],[2790425, 2790425, 2790425, 2790425, 2790425, 2853092, 2853092, 3103325, 2853092, 2853092, 3025654, 3329806, 1742416, 1742416, 1742416, 1838152, 3329806, 3329806, 3329806, 3329806, 5238300, 2908444, 2846650, 2258008, 2056668]⟩]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 120188669768695173 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 ![5000000000000,1490000000000,0,0] 120188669768695173 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 120188669768695173 ≤ 122730509861880685 := by decide +kernel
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
  | none => ![942322022558,105346098713,24233832018,462779086]
  | some i => match i.val with
    | 1 => ![440467389575,124102328070,18173821920,406520032]
    | 3 => ![415725016998,124102328070,18173821920,431777519]
    | 4 => ![415725016998,124102328070,18173821920,431777519]
    | 5 => ![757043962498,102618223085,18143814531,633841886]
    | 7 => ![1016034848978,102618223085,18143814531,633841886]
    | 9 => ![774835126898,102634794622,18143814531,633841886]
    | 10 => ![828643963998,102684667289,18170432427,633841886]
    | 12 => ![714514339598,102618223085,18143814531,633841886]
    | 13 => ![1061357956158,102618223085,18143814531,633841886]
    | 15 => ![858971708478,102618223085,18143814531,633841886]
    | 16 => ![672098601338,104664549657,18143814531,659372311]
    | 17 => ![835221464078,102618223085,18143814531,633841886]
    | 18 => ![704846411441,102618223085,18670877931,633179153]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 114935772, 166063633, 182393695],[6596718, 6596718, 6596718, 6596718, 6596718, 5042254, 5042254, 5481153, 5042254, 5042254, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3436142, 3412075, 2303443, 2086116]⟩,
⟨66736,124101548067,18172746208,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 114935772, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 5181468, 5181468, 5629020, 5181468, 5181468, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3444803, 3412075, 2304688, 2086116]⟩,
⟨66736,124101548067,18172746208,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 114935772, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 5181468, 5181468, 5629020, 5181468, 5181468, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3444803, 3412075, 2304688, 2086116]⟩,
⟨53888,102587327713,14613105306,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 116878265, 114935772, 166854141, 182393695],[4247463, 4247463, 4247463, 4247463, 4247463, 3936119, 3936119, 4278950, 3936119, 3936119, 5165288, 4524036, 3010357, 3010357, 3010357, 3010357, 4524036, 4524036, 4524036, 4524036, 6213150, 3356080, 3412075, 2290279, 2086116]⟩,
⟨49888,102587327713,12472110987,0,61995776,0,61995776,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 118283416, 114935772, 167636449, 182393695],[3116468, 3116468, 3116468, 3116468, 3116468, 3936119, 3936119, 3504327, 3630802, 3630802, 4414465, 4524036, 2565648, 2565648, 2565648, 2565648, 4524036, 4524036, 4524036, 4524036, 5838187, 3316738, 3412075, 2277251, 2086116]⟩,
⟨53272,102615571353,15539607266,0,61995776,0,61995776,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986220, 130698786, 130698786, 130698786, 130698786, 87986220, 87986220, 87986220, 87986220, 65091544, 117057377, 114935772, 166907881, 182393695],[4144437, 4144437, 4144437, 4144437, 4144437, 3874946, 3874946, 4211489, 3874946, 3874946, 5105250, 4524036, 2978579, 2978579, 2978579, 2978579, 4524036, 4524036, 4524036, 4524036, 6184706, 3351065, 3412075, 2289384, 2086116]⟩,
⟨58946,102665862278,18169386071,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 117599094, 114935772, 167070416, 182393695],[3863622, 3863622, 3863622, 3863622, 3863622, 3790406, 3790406, 4036410, 3708488, 3708488, 4929581, 4524036, 2882466, 2882466, 2882466, 2882466, 4524036, 4524036, 4524036, 4524036, 6103071, 3335898, 3412075, 2286677, 2086116]⟩,
⟨51784,102587327713,12995997532,0,61995776,0,61995776,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 116450100, 114935772, 166725676, 182393695],[4512653, 4512653, 4512653, 4512653, 4512653, 4082355, 4082355, 4440214, 4082355, 4082355, 5308809, 4524036, 3106502, 3106502, 3106502, 3106502, 4524036, 4524036, 4524036, 4524036, 6281145, 3368068, 3412075, 2292418, 2086116]⟩,
⟨46746,102587327713,10414640979,0,61995776,0,61995776,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 118283416, 114935772, 167773352, 182393695],[2971266, 2971266, 2971266, 2971266, 2971266, 3936119, 3936119, 3389485, 3630802, 3630802, 4302788, 4524036, 2504256, 2504256, 2504256, 2504256, 4524036, 4524036, 4524036, 4524036, 5774121, 3316738, 3412075, 2274972, 2086116]⟩,
⟨49416,102587327713,12296038749,0,61995776,0,61995776,[106045839, 106045839, 106045839, 106045839, 106045839, 100586638, 100586638, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 117904418, 114935772, 167162024, 182393695],[3721171, 3721171, 3721171, 3721171, 3721171, 3936119, 3936119, 3940163, 3630802, 3630802, 4841587, 4524036, 2828294, 2828294, 2828294, 2828294, 4524036, 4524036, 4524036, 4524036, 6060201, 3327349, 3412075, 2285152, 2086116]⟩,
⟨48940,103096387827,12757792461,0,61995776,0,61995776,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 116023082, 114935772, 166597555, 182393695],[4812932, 4812932, 4812932, 4812932, 4812932, 4236605, 4236605, 4605584, 4236605, 4236605, 5466391, 4524036, 3203100, 3203100, 3203100, 3203100, 4524036, 4524036, 4524036, 4524036, 6348959, 3380023, 3412075, 2294552, 2086116]⟩,
⟨54848,102596801955,15159719431,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 117665314, 114935772, 167090284, 182393695],[3829294, 3829294, 3829294, 3829294, 3829294, 3915599, 3915599, 4015536, 3689885, 3689885, 4910496, 4524036, 2870717, 2870717, 2870717, 2870717, 4524036, 4524036, 4524036, 4524036, 6093773, 3334044, 3412075, 2286347, 2086116]⟩,
⟨50132,102587327713,12463458814,0,61995776,0,61995776,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 116352768, 115557309, 166696473, 182979321],[4572937, 4572937, 4572937, 4572937, 4572937, 4115597, 4115597, 4476873, 4115597, 4115597, 5341434, 4524036, 3128520, 3128520, 3128520, 3128520, 4524036, 4524036, 4524036, 4524036, 6296602, 3370793, 3393064, 2292904, 2079043]⟩,
⟨63174,105319407997,24232724181,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 101235231, 144322241, 144322241, 144322241, 144322241, 101235231, 101235231, 101235231, 101235231, 67699885, 118743542, 122083210, 167413792, 183573010],[3371263, 3371263, 3371263, 3371263, 3371263, 3390266, 3390266, 3696740, 3390266, 3390266, 4599751, 3908702, 2679414, 2679414, 2679414, 2679414, 3908702, 3908702, 3908702, 3908702, 5942383, 3303855, 3210350, 2280959, 2071873]⟩]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 109437744425282270 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 ![5000000000000,1490000000000,0,0] 109437744425282270 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 109437744425282270 ≤ 111871744648405682 := by decide +kernel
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
  | none => ![1448377313739,104620521987,31048332761,383207717]
  | some i => match i.val with
    | 1 => ![440467389573,113516232823,20562914039,406520032]
    | 3 => ![415725016996,113792990014,20562914039,433740624]
    | 4 => ![415725016996,113792990014,20562914039,433740624]
    | 5 => ![1071753388956,91029013563,20532906651,584014588]
    | 7 => ![1243326889256,91029013563,20532906651,584014588]
    | 9 => ![1001534238716,91029013563,20532906651,584014588]
    | 10 => ![1172989219536,91528248050,20638520079,579127757]
    | 12 => ![985286913739,91562983357,21890229949,573113823]
    | 13 => ![1373351366376,91029013563,20532906651,584014588]
    | 15 => ![1108680483476,91029013563,20532906651,584014588]
    | 16 => ![1004379368356,92250511193,20532906651,584014588]
    | 17 => ![1197915389056,91836754490,20532906651,584014588]
    | 18 => ![1232252913739,92493187370,23425842621,538060755]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113515452820,20561838327,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 114243557, 116695457, 166063633, 182393695],[5985859, 5985859, 5985859, 5985859, 5985859, 5358039, 5358039, 7602072, 5279858, 5279858, 6456399, 5296544, 2843728, 2843728, 2843728, 2843728, 5296544, 5296544, 5296544, 5296544, 6644448, 3436142, 3361198, 2303443, 2086116]⟩,
⟨66736,113515452820,20561838327,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 116695457, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3361198, 2304688, 2086116]⟩,
⟨66736,113515452820,20561838327,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 116695457, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 5568600, 5568600, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3361198, 2304688, 2086116]⟩,
⟨53888,90993917661,17184921875,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 100406547, 100406547, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 117995249, 116695457, 167189277, 182393695],[3831854, 3831854, 3831854, 3831854, 3831854, 3943732, 3943732, 4915345, 3388969, 3388969, 4952693, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6047448, 3324806, 3361198, 2284698, 2086116]⟩,
⟨49888,90993917661,14983801686,0,61995776,0,61995776,[108744431, 108744431, 108744431, 108744431, 108744431, 100406547, 100406547, 94134004, 134045855, 134045855, 88995386, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69214332, 119722558, 116695457, 167707532, 182393695],[3627343, 3627343, 3627343, 3627343, 3627343, 3943732, 3943732, 4213530, 2905079, 2905079, 4473066, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5804923, 3276444, 3361198, 2276068, 2086116]⟩,
⟨53272,90993917661,17989601866,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 117288320, 116695457, 166977173, 182393695],[4117269, 4117269, 4117269, 4117269, 4117269, 3943732, 3943732, 5271767, 3646386, 3646386, 5187510, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6148031, 3344599, 3361198, 2288230, 2086116]⟩,
⟨58946,91513619847,20637473723,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78169359, 146831634, 146831634, 146831634, 146831634, 78169359, 78169359, 78169359, 78169359, 68118931, 119014435, 116788612, 167495070, 182481468],[3486773, 3486773, 3486773, 3486773, 3486773, 3792510, 3792510, 4480238, 3085950, 3085950, 4658964, 5120420, 2624309, 2624309, 2624309, 2624309, 5120420, 5120420, 5120420, 5120420, 5904348, 3296270, 3358590, 2279606, 2085056]⟩,
⟨51784,91519644574,15465433411,0,61995776,0,61995776,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 82768741, 155471013, 155471013, 155471013, 155471013, 82768741, 82768741, 82768741, 82768741, 65195766, 117124751, 118296429, 166928096, 183171024],[4183308, 4183308, 4183308, 4183308, 4183308, 3791530, 3791530, 5356142, 3706778, 3706778, 5242338, 4825205, 2479838, 2479838, 2479838, 2479838, 4825205, 4825205, 4825205, 4825205, 6174006, 3349178, 3316373, 2289047, 2076728]⟩,
⟨46746,90993917661,12914067005,0,61995776,0,61995776,[108744431, 108744431, 108744431, 108744431, 108744431, 100406547, 100406547, 103895605, 138733145, 138733145, 95338665, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71239257, 120094354, 116695457, 168100284, 182393695],[3627343, 3627343, 3627343, 3627343, 3627343, 3943732, 3943732, 3796242, 2802148, 2802148, 4157962, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5636533, 3266034, 3361198, 2269527, 2086116]⟩,
⟨49416,90993917661,14793248844,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 100406547, 100406547, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 118367010, 116695457, 167300819, 182393695],[3701770, 3701770, 3701770, 3701770, 3701770, 3943732, 3943732, 4750466, 3278439, 3278439, 4845552, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5995250, 3314397, 3361198, 2282841, 2086116]⟩,
⟨48940,92236643094,15016739006,0,61995776,0,61995776,[96574877, 96574877, 96574877, 96574877, 96574877, 107374248, 107374248, 76194987, 108500879, 108500879, 77338263, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65493100, 117316963, 116695457, 166985767, 182393695],[4105705, 4105705, 4105705, 4105705, 4105705, 3674983, 3674983, 5256992, 3635811, 3635811, 5177909, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6143482, 3343797, 3361198, 2288087, 2086116]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68507118, 119265379, 116695457, 167570362, 182393695],[3403513, 3403513, 3403513, 3403513, 3403513, 3742306, 3742306, 4385722, 3011687, 3011687, 4586642, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5869114, 3289244, 3361198, 2278352, 2086116]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88292530, 165846779, 165846779, 165846779, 165846779, 88292530, 88292530, 88292530, 88292530, 69041869, 119611069, 120107293, 167674081, 183788439],[3311072, 3311072, 3311072, 3311072, 3311072, 3635541, 3635541, 4255521, 2931077, 2931077, 4500353, 4508565, 2307054, 2307054, 2307054, 2307054, 4508565, 4508565, 4508565, 4508565, 5820576, 3279566, 3265672, 2276625, 2069271]⟩,
⟨72374,104610772411,31047174324,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115591104, 202924354, 216942228, 216942228, 216942228, 115591104, 115591104, 115591104, 115591104, 72407663, 121786890, 129056590, 168326907, 184328750],[2790425, 2790425, 2790425, 2790425, 2790425, 2583029, 2583029, 3600093, 2471579, 2471579, 4003240, 3392118, 1838152, 1722717, 1722717, 1722717, 3392118, 3392118, 3392118, 3392118, 5543524, 3218646, 3015106, 2265753, 2062745]⟩]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 116230106006908882 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 ![5000000000000,1490000000000,0,0] 116230106006908882 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 116230106006908882 ≤ 118771946100094394 := by decide +kernel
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
  | none => ![1448377313739,121992892730,27724211651,383207715]
  | some i => match i.val with
    | 1 => ![440467389573,124543194252,18074326317,406520032]
    | 3 => ![415725016996,124715636060,18074326317,432399505]
    | 4 => ![415725016996,124715636060,18074326317,432399505]
    | 5 => ![1071753388956,102842966644,18044318929,661454987]
    | 7 => ![1233910549676,102842966644,18044318929,661454987]
    | 9 => ![1068516284276,102847584750,18044318929,661454987]
    | 10 => ![1172989219536,103133545183,18070936825,661454987]
    | 12 => ![998335313739,102746124834,19757733531,660777405]
    | 13 => ![1376326933656,102842966644,18044318929,661454987]
    | 15 => ![1108680483476,102842966644,18044318929,661454987]
    | 16 => ![1122453241596,103336971829,18044318929,661454987]
    | 17 => ![1197915389056,102842966644,18044318929,661454987]
    | 18 => ![1133514618316,103655677412,22857549195,566537073]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 113681816, 166063633, 182393695],[5985859, 5985859, 5985859, 5985859, 5985859, 5307384, 5307384, 5765058, 5307384, 5307384, 6219425, 5103176, 3654464, 3654464, 3654464, 3654464, 5103176, 5103176, 5103176, 5103176, 6644448, 3436142, 3455674, 2303443, 2086116]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994463, 113681816, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3444803, 3455674, 2304688, 2086116]⟩,
⟨66736,124542414249,18073250605,128310011,3036009,94698049,4185042,[64841801, 64841801, 64841801, 64841802, 64841801, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 113681816, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3444803, 3455674, 2304688, 2086116]⟩,
⟨53888,102704460117,14587121316,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986221, 87986220, 66542346, 116992937, 113681816, 167189277, 182393695],[3831854, 3831854, 3831854, 3831854, 3831854, 3778393, 3778393, 4061074, 3778393, 3778393, 4815409, 4524036, 2812179, 2812179, 2812179, 2812179, 4524036, 4524036, 4524036, 4524036, 6047448, 3352869, 3455674, 2284698, 2086116]⟩,
⟨49888,102704460117,12446734469,0,61995776,0,61995776,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 90844330, 87986221, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 116992937, 113681816, 167679089, 182393695],[3306608, 3306608, 3306608, 3306608, 3306608, 3778393, 3778393, 3590480, 3778393, 3778393, 4379681, 4524036, 2546527, 2546527, 2546527, 2546527, 4524036, 4524036, 4524036, 4524036, 5818233, 3352869, 3455674, 2276541, 2086116]⟩,
⟨53272,102829040700,15494605172,0,61995776,0,61995776,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 116992937, 113681816, 167179499, 182393695],[3845012, 3845012, 3845012, 3845012, 3845012, 3739621, 3739621, 4071347, 3739621, 3739621, 4824801, 4524036, 2817961, 2817961, 2817961, 2817961, 4524036, 4524036, 4524036, 4524036, 6052024, 3352869, 3455674, 2284861, 2086116]⟩,
⟨58946,103115440751,18069890469,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 116992937, 113681816, 167495070, 182393695],[3486773, 3486773, 3486773, 3486773, 3486773, 3650488, 3650488, 3749503, 3650488, 3650488, 4529792, 4524036, 2631352, 2631352, 2631352, 2631352, 4524036, 4524036, 4524036, 4524036, 5904348, 3352869, 3455674, 2279606, 2086116]⟩,
⟨51784,102704460117,12969862798,0,61995776,0,61995776,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 117256116, 115702707, 166967510, 183203645],[4130271, 4130271, 4130271, 4130271, 4130271, 3969092, 3969092, 4315311, 3969092, 3969092, 5038633, 4524036, 2943318, 2943318, 2943318, 2943318, 4524036, 4524036, 4524036, 4524036, 6153145, 3345500, 3388993, 2288391, 2076334]⟩,
⟨46746,102704460117,10389388376,0,61995776,0,61995776,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 97792142, 87986221, 163050538, 163050538, 163050538, 163050538, 87986221, 87986221, 87986221, 87986221, 71285596, 116992937, 113681816, 168109272, 182393695],[2956430, 2956430, 2956430, 2956430, 2956430, 3778393, 3778393, 3254773, 3778393, 3778393, 4054248, 4524036, 2353619, 2353619, 2353619, 2353619, 4524036, 4524036, 4524036, 4524036, 5632845, 3352869, 3455674, 2269378, 2086116]⟩,
⟨49416,102704460117,12270808535,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986221, 141280034, 141280034, 141280034, 141280034, 87986221, 87986221, 87986221, 87986221, 67117425, 116992937, 113681816, 167300819, 182393695],[3701770, 3701770, 3701770, 3701770, 3701770, 3778393, 3778393, 3943883, 3778393, 3778393, 4708268, 4524036, 2746220, 2746220, 2746220, 2746220, 4524036, 4524036, 4524036, 4524036, 5995250, 3352869, 3455674, 2282841, 2086116]⟩,
⟨48940,103319181525,12711448917,0,61995776,0,61995776,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986221, 142400318, 142400318, 142400318, 142400318, 87986221, 87986221, 87986221, 87986221, 67331914, 116992937, 113681816, 167342421, 182393695],[3655725, 3655725, 3655725, 3655725, 3655725, 3587080, 3587080, 3900174, 3587080, 3587080, 4668307, 4524036, 2721619, 2721619, 2721619, 2721619, 4524036, 4524036, 4524036, 4524036, 5975782, 3352869, 3455674, 2282148, 2086116]⟩,
⟨54848,102782237963,15118408326,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986221, 148538452, 148538452, 148538452, 148538452, 87986221, 87986221, 87986221, 87986221, 68507118, 116992937, 113681816, 167570362, 182393695],[3403513, 3403513, 3403513, 3403513, 3403513, 3754187, 3754187, 3684438, 3754187, 3754187, 4468374, 4524036, 2595283, 2595283, 2595283, 2595283, 4524036, 4524036, 4524036, 4524036, 5869114, 3352869, 3455674, 2278352, 2086116]⟩,
⟨50132,103627103524,12236674965,0,61995776,0,61995776,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 118617027, 119358150, 167375833, 183541593],[3618744, 3618744, 3618744, 3618744, 3618744, 3555797, 3555797, 3865069, 3555797, 3555797, 4636213, 4185042, 2701861, 2701861, 2701861, 2701861, 4185042, 4185042, 4185042, 4185042, 5960146, 3307397, 3286647, 2281591, 2072252]⟩,
⟨72374,121992112727,27723053214,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 121786890, 125057650, 168326907, 184328750],[2790425, 2790425, 2790425, 2790425, 2790425, 2853092, 2853092, 3103325, 2853092, 2853092, 3905663, 3193456, 2256025, 2256025, 2256025, 2256025, 3193456, 3193456, 3193456, 3193456, 5543524, 3218646, 3127070, 2265753, 2062745]⟩]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 117500441784834105 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 ![5000000000000,1490000000000,0,0] 117500441784834105 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 117500441784834105 ≤ 120042281878019617 := by decide +kernel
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
  | none => ![942322088262,124187862337,20597997741,462668609]
  | some i => match i.val with
    | 1 => ![440467374900,131011975903,16614438143,406520032]
    | 3 => ![415725093819,131011975903,16614438143,431777519]
    | 4 => ![415725093819,131011975903,16614438143,431777519]
    | 5 => ![757043947823,112305958271,16584430927,581903058]
    | 7 => ![980922279643,112305958271,16584430927,550168641]
    | 9 => ![777857358963,112305958271,16584430927,565627732]
    | 10 => ![828643949323,112343612676,16584430927,550168641]
    | 12 => ![699715611863,112305958271,16976092027,631592136]
    | 13 => ![1030461104863,112305861941,16584430927,550168641]
    | 15 => ![832988780763,112305958271,16584430927,550168641]
    | 16 => ![699715611863,112305958271,16584430927,631592136]
    | 17 => ![835221780463,112305958271,16584430927,550168641]
    | 18 => ![699715688262,112305958271,17099950027,631592136]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 133850054, 130061845, 166528777, 182896826],[6596718, 6596718, 6596718, 6596718, 6596718, 4375282, 4375282, 3920055, 4375282, 4375282, 3079179, 4131859, 2167050, 2167050, 2167050, 2167050, 4131859, 4131859, 4131859, 4131859, 5970682, 2909379, 2992566, 2295697, 2080039]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 133850054, 130061845, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 3112975, 4170482, 2187255, 2187255, 2187255, 2187255, 4170482, 4170482, 4170482, 4170482, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,131011195900,16613362431,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 133850054, 130061845, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 4459776, 4459776, 3998577, 4459776, 4459776, 3112975, 4170482, 2187255, 2187255, 2187255, 2187255, 4170482, 4170482, 4170482, 4170482, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,112236057594,12472685597,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503336, 193387337, 193387337, 193387337, 193387337, 103503336, 103503336, 103503336, 103503336, 71463753, 133850054, 130061845, 167319285, 182896826],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3251479, 3632840, 3632840, 2784529, 3812824, 1953338, 1953338, 1953338, 1953338, 3812824, 3812824, 3812824, 3812824, 5618663, 2909379, 2992566, 2282533, 2080039]⟩,
⟨49888,112189315334,10391858249,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 150457453, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74950300, 133850054, 130061845, 167995532, 182896826],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 2563327, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343090, 2909379, 2992566, 2271272, 2080039]⟩,
⟨53272,112272193411,13503866697,0,61995776,0,61995776,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 71787889, 133850054, 130061845, 167382154, 182896826],[4128665, 4128665, 4128665, 4128665, 4128665, 3582524, 3582524, 3239241, 3582524, 3582524, 2762231, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5592860, 2909379, 2992566, 2281486, 2080039]⟩,
⟨58946,112322653468,16032254706,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72578809, 133850054, 130061845, 167535560, 182896826],[3863622, 3863622, 3863622, 3863622, 3863622, 3512263, 3512263, 3239241, 3512263, 3512263, 2707824, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5529901, 2909379, 2992566, 2278931, 2080039]⟩,
⟨51784,112189315334,10853589547,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130523710, 167146119, 183332005],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 2909379, 2982423, 2285417, 2074783]⟩,
⟨46746,112189315334,8344546188,0,61995776,0,61995776,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 152874229, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75721792, 133850055, 130061845, 168145169, 182896826],[3239241, 3239241, 3239241, 3239241, 3239241, 3697925, 3697925, 3239241, 3697925, 3697925, 2523081, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5289724, 2909378, 2992566, 2268780, 2080039]⟩,
⟨49416,112189315334,10227779254,0,61995776,0,61995776,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72646471, 133850054, 130061845, 167548684, 182896826],[3840947, 3840947, 3840947, 3840947, 3840947, 3697925, 3697925, 3239241, 3697925, 3697925, 2703169, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5524514, 2909379, 2992566, 2278713, 2080039]⟩,
⟨48940,112189315334,10866363364,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130061845, 167146119, 182896826],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 2909379, 2992566, 2285417, 2080039]⟩,
⟨54848,112248179242,13009602691,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 133850054, 130061845, 167555429, 182896826],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3239241, 3615962, 3615962, 2700777, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5521746, 2909379, 2992566, 2278601, 2080039]⟩,
⟨50132,112189315334,10369184558,0,61995776,0,61995776,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130669769, 167146119, 183469625],[4610157, 4610157, 4610157, 4610157, 4610157, 3766225, 3766225, 3371982, 3766225, 3766225, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5689732, 2909379, 2979216, 2285417, 2073121]⟩,
⟨63174,124187082334,20596889904,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 202924354, 205914582, 205914582, 205914582, 112462211, 112462211, 112462211, 112462211, 74349163, 138599134, 134760639, 167878936, 184076141],[3371263, 3371263, 3371263, 3371263, 3371263, 3236382, 3236382, 2894579, 3236382, 3236382, 2594686, 3498078, 1838152, 1813528, 1813528, 1813528, 3498078, 3498078, 3498078, 3498078, 5388975, 2805091, 2889382, 2273213, 2065796]⟩]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 115466986239541550 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 ![5000000000000,1490000000000,0,0] 115466986239541550 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 115466986239541550 ≤ 117900986462664962 := by decide +kernel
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
  | none => ![1448377216266,132111416938,25803978622,382478868]
  | some i => match i.val with
    | 1 => ![440467429083,121746156693,18738339375,406520032]
    | 3 => ![415725206352,121933784333,18738339375,432399505]
    | 4 => ![415725206352,121933784333,18738339375,432399505]
    | 5 => ![1106728593226,119811831862,18708332412,508037042]
    | 7 => ![1293550717126,119811834862,18708332412,487920277]
    | 9 => ![1126814003426,119811831862,18708332412,498837492]
    | 10 => ![1172988927986,119878544046,18708332412,487920277]
    | 12 => ![1010305903095,119811834862,20123617335,559181882]
    | 13 => ![1375533091286,119811831862,18708332412,487920277]
    | 15 => ![1108680191926,119811831862,18708332412,507143117]
    | 16 => ![1090948287266,119811831862,18708332412,515264751]
    | 17 => ![1197915428566,119811831862,18708332412,487920277]
    | 18 => ![1010305903095,119811831862,21744421783,559181882]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863339,100334165,3946792,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 133179726, 129410489, 154422962, 169722927],[5985859, 5985859, 5985859, 5985859, 5985859, 3956894, 3956894, 2876354, 3956894, 3956894, 2247836, 3765832, 1960629, 1960629, 1960629, 1960629, 3765832, 3765832, 3765832, 3765832, 5677703, 2924099, 3006869, 2497291, 2242506]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 2267937, 3791786, 1977219, 1977219, 1977219, 1977219, 3791786, 3791786, 3791786, 3791786, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,121600164590,18737263663,128310011,3036009,94698049,4185042,[64841801, 64841801, 64841801, 64841801, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2917145, 4014962, 4014962, 2267937, 3791786, 1977219, 1977219, 1977219, 1977219, 3791786, 3791786, 3791786, 3791786, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,119727726151,10810776181,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726253, 122726253, 170456466, 114150349, 214417546, 170456466, 170456466, 214417546, 114150349, 114150349, 114150349, 114150349, 77070268, 133179726, 129410489, 155654252, 169722927],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192346, 2849996, 3192345, 3192345, 2230291, 3439383, 1743508, 2230291, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 5196447, 2924099, 3006869, 2476787, 2242506]⟩,
⟨49888,119727726151,8758675583,0,61995776,0,61995776,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 133179727, 129410489, 156218567, 169722927],[3146048, 3146048, 3146048, 3146048, 3146048, 3192345, 3192345, 2849996, 3192345, 3192345, 1892755, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4995192, 2924099, 3006869, 2467389, 2242506]⟩,
⟨53272,119766639938,11923940638,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841373, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77383068, 133179726, 129410489, 155714922, 169722927],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2849996, 3161124, 3161124, 2230291, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5174810, 2924099, 3006869, 2475776, 2242506]⟩,
⟨58946,119856099389,14365038003,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 192521746, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 133179726, 129410489, 155854398, 169722927],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2849996, 3089348, 3089348, 1963792, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5125068, 2924099, 3006869, 2473454, 2242506]⟩,
⟨51784,119727726151,9171609506,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 133179727, 131079849, 155362997, 170562803],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2623089, 3342228, 3342228, 2230291, 3439383, 1779379, 1779379, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5300319, 2924099, 2970211, 2481637, 2229006]⟩,
⟨46746,119727726151,6719338410,0,61995776,0,61995776,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81256470, 133179726, 129410489, 156466203, 169722927],[2944235, 2944235, 2944235, 2944235, 2944235, 3192345, 3192345, 2849996, 3192345, 3192345, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4915145, 2924099, 3006869, 2463265, 2242506]⟩,
⟨49416,119727726151,8604012346,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 189384429, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3192346, 3192346, 2849996, 3192346, 3192346, 2001684, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 5194344, 2924099, 3006869, 2476688, 2242506]⟩,
⟨48940,119727726151,9298290865,0,61995776,0,61995776,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 133179726, 129410489, 155606586, 169722927],[3761052, 3761052, 3761052, 3761052, 3761052, 3216875, 3216875, 2849996, 3216875, 3216875, 2012132, 3439383, 1743508, 1743508, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5213446, 2924099, 3006869, 2477580, 2242506]⟩,
⟨54848,119752020711,11337910177,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150348, 214417546, 170456466, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2849996, 3172853, 3172853, 2230291, 3439383, 1743508, 2230291, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5098216, 2924099, 3006869, 2472200, 2242506]⟩,
⟨50132,119727726151,8724993758,0,61995776,0,61995776,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 133179726, 132991175, 155362997, 170562803],[4081615, 4081615, 4081615, 4081615, 4081615, 3342228, 3342228, 2425769, 3342228, 3342228, 2059648, 3439383, 1779379, 1779379, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5300319, 2924099, 2928239, 2481637, 2229006]⟩,
⟨72374,132032728775,25802820185,0,61995776,0,61995776,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 188105049, 141694079, 141694079, 205956619, 127366765, 234382566, 234382566, 170456466, 234382566, 127366765, 127366765, 127366765, 127366765, 82390901, 141750674, 137738863, 156686236, 171657981],[2790425, 2790425, 2790425, 2790425, 2790425, 2737128, 2737128, 2017136, 2737128, 2737128, 1813182, 3062419, 1579099, 1579099, 2230291, 1579099, 3062419, 3062419, 3062419, 3062419, 4847676, 2735885, 2823982, 2459601, 2215779]⟩]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 123164575384551678 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 ![5000000000000,1490000000000,0,0] 123164575384551678 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 123164575384551678 ≤ 125706415477737190 := by decide +kernel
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
  | none => ![942322211839,121086999441,21211537165,462682105]
  | some i => match i.val with
    | 1 => ![440467445062,124239956609,18142761623,406520032]
    | 3 => ![415725217396,124387047764,18142761623,431777519]
    | 4 => ![415725217396,124387047764,18142761623,431777519]
    | 5 => ![757044017985,120393654701,18112754686,581903058]
    | 7 => ![990685640265,120393654701,18112754686,530093017]
    | 9 => ![742028791685,120393654701,18112754686,594729820]
    | 10 => ![828644019485,120453842883,18112754686,530093017]
    | 12 => ![663453411839,120393657701,18589701273,668068934]
    | 13 => ![1054245849665,120393654701,18112754686,530093017]
    | 15 => ![853301699345,120393654701,18112754686,530093017]
    | 16 => ![663453355985,120393654701,18112754686,668068934]
    | 17 => ![835221519565,120393654701,18112754686,530093017]
    | 18 => ![663453411839,120393657701,21010594569,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 133179726, 129410489, 148117535, 162860960],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 2158703, 3615731, 1864679, 1864679, 1864679, 1864679, 3615731, 3615731, 3615731, 3615731, 5677703, 2924099, 3006869, 2602293, 2356776]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2173282, 3641685, 1881270, 1881270, 1881270, 1881270, 3641685, 3641685, 3641685, 3641685, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2173282, 3641685, 1881270, 1881270, 1881270, 1881270, 3641685, 3641685, 3641685, 3641685, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,120309548990,10681707891,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 189151046, 114150349, 214417546, 214417546, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 74797713, 133179726, 129410489, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 2004502, 3439383, 1743508, 1743508, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5353645, 2924099, 3006869, 2589129, 2356776]⟩,
⟨49888,120309548990,8632624748,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78436309, 133179726, 129410489, 149613781, 162860960],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 1866837, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5101954, 2924099, 3006869, 2577376, 2356776]⟩,
⟨53272,120360049253,11798842295,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 170456466, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 74563876, 133179726, 129410489, 148862688, 162860960],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5371883, 2924099, 3006869, 2589884, 2356776]⟩,
⟨58946,120430567825,14237903172,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 133179726, 129410489, 149124318, 162860960],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 2230291, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5276514, 2924099, 3006869, 2585527, 2356776]⟩,
⟨51784,120309548990,9041792436,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129973337, 148625343, 163343103],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 2059648, 3439383, 1779379, 1779379, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5469293, 2924099, 2994509, 2593836, 2348747]⟩,
⟨46746,120309548990,6593903086,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 203650111, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 79426159, 133179726, 129410489, 149805771, 162860960],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 1832176, 3439383, 1743508, 2230291, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5033484, 2924099, 3006869, 2574179, 2356776]⟩,
⟨49416,120309548990,8478688230,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 193846997, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76296772, 133179726, 129410489, 149198799, 162860960],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 1947786, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5249952, 2924099, 3006869, 2584287, 2356776]⟩,
⟨48940,120309548990,9177265304,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 170456466, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179726, 129410489, 148625343, 162860960],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 2230291, 3439383, 1779379, 1779379, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2924099, 3006869, 2593836, 2356776]⟩,
⟨54848,120326489148,11209931116,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 133179726, 129410489, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5269428, 2924099, 3006869, 2585196, 2356776]⟩,
⟨50132,120309548990,8598093304,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 184585201, 114150348, 170456466, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 132828164, 148625343, 163343103],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2514965, 3380738, 3380738, 2059648, 3439383, 2230291, 1779379, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2924099, 2931819, 2593836, 2348747]⟩,
⟨63174,121003201781,21210429328,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 170456466, 170456466, 225543865, 170456466, 122563691, 122563691, 122563691, 122563691, 77683123, 133662885, 133030528, 149467694, 164040275],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2494106, 2961425, 2961425, 2230291, 3196897, 2230291, 2230291, 1651884, 2230291, 3196897, 3196897, 3196897, 3196897, 5154054, 2913489, 2927375, 2579809, 2337137]⟩]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 113248245619048586 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 ![5000000000000,1490000000000,0,0] 113248245619048586 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 113248245619048586 ≤ 115682245842171998 := by decide +kernel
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
  | none => ![942322200797,121086999442,21211537165,462682105]
  | some i => match i.val with
    | 1 => ![440467429085,124239956609,18142761623,406520032]
    | 3 => ![415725206354,124239956609,18142761623,431777519]
    | 4 => ![415725206354,124239956609,18142761623,431777519]
    | 5 => ![757044002008,120393654702,18112754661,581903058]
    | 7 => ![990685624288,120393654702,18112754661,530093017]
    | 9 => ![742028775708,120393657702,18112754661,594729820]
    | 10 => ![828644003508,120453842344,18112754661,530093017]
    | 12 => ![663453400797,120393657702,18589717407,668068934]
    | 13 => ![1054245833688,120393654702,18112754661,530093017]
    | 15 => ![853301683368,120393657702,18112754661,530093017]
    | 16 => ![663453340008,120393657702,18112754661,668068934]
    | 17 => ![835221503588,120393654702,18112754661,530093017]
    | 18 => ![663453400797,120393657702,18546683361,668068934]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863339,100334165,3946792,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 133179726, 129410489, 154422962, 169722927],[6596718, 6596718, 6596718, 6596718, 6596718, 3699675, 3699675, 2945460, 3699675, 3699675, 2158703, 3615731, 1864679, 1864679, 1864679, 1864679, 3615731, 3615731, 3615731, 3615731, 5677703, 2924099, 3006869, 2497291, 2242506]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 170456466, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2173282, 3641685, 1881270, 2230291, 1881270, 1881270, 3641685, 3641685, 3641685, 3641685, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,124239176606,18141685911,128310011,3036009,94698049,4185042,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3747436, 3747436, 2945460, 3747436, 3747436, 2173282, 3641685, 1881270, 1881270, 1881270, 1881270, 3641685, 3641685, 3641685, 3641685, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,120309548990,10681707891,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 133179726, 129410489, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2945460, 3299115, 3299115, 2230291, 3439383, 1743508, 2230291, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 5353645, 2924099, 3006869, 2484127, 2242506]⟩,
⟨49888,120309548990,8632624748,0,61995776,0,61995776,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 133179726, 129410489, 155919208, 169722927],[3204090, 3204090, 3204090, 3204090, 3204090, 3299115, 3299115, 2945460, 3299115, 3299115, 1866837, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5101954, 2924099, 3006869, 2472374, 2242506]⟩,
⟨53272,120360049253,11798842295,0,61995776,0,61995776,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 74563876, 133179727, 129410489, 155168115, 169722927],[4341089, 4341089, 4341089, 4341089, 4341089, 3258598, 3258598, 2945460, 3258598, 3258598, 2013350, 3439383, 1743508, 1743508, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5371883, 2924099, 3006869, 2484882, 2242506]⟩,
⟨58946,120430567825,14237903172,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 192644069, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 133179727, 129410489, 155429745, 169722927],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2945460, 3202019, 3202019, 1962315, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5276514, 2924099, 3006869, 2480525, 2242506]⟩,
⟨51784,120309548990,9041792436,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129973337, 154930770, 170205070],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2868955, 3380738, 3380738, 2059648, 3439383, 1779379, 2230291, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2924099, 2994509, 2488834, 2234477]⟩,
⟨46746,120309548990,6593903086,0,61995776,0,61995776,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 203650111, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79426159, 133179726, 129410489, 156111198, 169722927],[2990548, 2990548, 2990548, 2990548, 2990548, 3299115, 3299115, 2945460, 3299115, 3299115, 1832176, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5033484, 2924099, 3006869, 2469177, 2242506]⟩,
⟨49416,120309548990,8478688230,0,61995776,0,61995776,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 193846997, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76296772, 133179727, 129410489, 155504226, 169722927],[3745510, 3745510, 3745510, 3745510, 3745510, 3299115, 3299115, 2945460, 3299115, 3299115, 1947786, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5249952, 2924099, 3006869, 2479285, 2242506]⟩,
⟨48940,120309548990,9177265304,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129410489, 154930770, 169722927],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2945460, 3380738, 3380738, 2059648, 3439383, 1779379, 1779379, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2924099, 3006869, 2488834, 2242506]⟩,
⟨54848,120326489148,11209931116,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 133179726, 129410489, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 2945460, 3285524, 3285524, 1958439, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5269428, 2924099, 3006869, 2480194, 2242506]⟩,
⟨50132,120309548990,8598093304,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135374322, 115997570, 115997570, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129922198, 154930770, 170205070],[4876411, 4876411, 4876411, 4876411, 4876411, 3380738, 3380738, 2875906, 3380738, 3380738, 2059648, 3439383, 2230291, 2230291, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5469293, 2924099, 2995632, 2488834, 2234477]⟩,
⟨63174,121003201781,21210429328,0,61995776,0,61995776,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 225543865, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 133662885, 133030528, 155773121, 170902242],[3371263, 3371263, 3371263, 3371263, 3371263, 2961425, 2961425, 2494106, 2961425, 2961425, 2230291, 3196897, 1651884, 1651884, 1651884, 1651884, 3196897, 3196897, 3196897, 3196897, 5154054, 2913489, 2927375, 2474807, 2224907]⟩]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 115196957893033358 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 ![5000000000000,1490000000000,0,0] 115196957893033358 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 115196957893033358 ≤ 117630958116156770 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80
