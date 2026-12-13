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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307207007912,11891732058,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722334130087,13616714695,9984912397,619563736],
![0,61754826839,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,249409433746,67885959930,419135859],
![4093671169650,151223289106,0,1431349377],
![42880160894602,0,0,0],
![0,698080250913,34374093211,0],
![16794677047302,203845571186,23248104421,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406556531018,100620628546,17553399323,500899002]
  | some i => match i.val with
    | 1 => ![440573468958,128790985098,17324639655,406453841]
    | 3 => ![440573468958,128790985098,17324639655,406453841]
    | 4 => ![440573468958,128790985098,17324639655,406453841]
    | 5 => ![1397962799897,100536561657,17294625492,503686867]
    | 7 => ![1428079602135,101026288111,17695963390,494871292]
    | 9 => ![1372081271281,100536561657,17294625492,512216583]
    | 10 => ![1529883460299,101657766934,18403519210,466551209]
    | 12 => ![1403553857298,100804960641,18916544189,501739992]
    | 13 => ![1822113366528,100536561657,17294625492,503686867]
    | 15 => ![1461524024751,100536561657,17294625492,503686867]
    | 16 => ![1614559286450,102628848622,19008958433,448852378]
    | 17 => ![1577940735898,100536561657,17294625492,503686867]
    | 18 => ![1728970338514,104106672750,22723921980,418204733]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 118397947, 98102844, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 3312975, 4040436, 2335883, 2335883, 2335883, 2335883, 4040436, 4040436, 4040436, 4040436, 5546732, 3395109, 3506743, 2472460, 2242129]⟩,
⟨49888,101001267616,12815727953,0,0,0,0,[114218916, 114218916, 114218916, 114218916, 114218916, 117300186, 117300186, 129133696, 117300186, 117300186, 119866844, 99546162, 166127827, 166127827, 166127827, 166127827, 99546162, 99546162, 99546162, 99546162, 72824566, 115950855, 112669227, 155980101, 170168751],[3436422, 3436422, 3436422, 3436422, 3436422, 3343705, 3343705, 3012441, 3343705, 3343705, 3271855, 3979434, 2301987, 2301987, 2301987, 2301987, 3979434, 3979434, 3979434, 3979434, 5509412, 3381478, 3490294, 2470945, 2234707]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102845, 98102844, 98102844, 98102844, 71952690, 115463910, 112196064, 155810993, 169722927],[3592120, 3592120, 3592120, 3592120, 3592120, 3460897, 3460897, 3098978, 3460897, 3460897, 3348312, 4040436, 2365012, 2365012, 2365012, 2365012, 4040436, 4040436, 4040436, 4040436, 5578805, 3395109, 3506743, 2473761, 2242129]⟩,
⟨58946,101632594921,18398057069,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 124135705, 124135705, 134102805, 124135705, 124135705, 124832175, 101994967, 173009460, 173009460, 173009460, 173009460, 101994967, 101994967, 101994967, 101994967, 74409618, 116578746, 113472019, 156287536, 170925160],[3202027, 3202027, 3202027, 3202027, 3202027, 3152354, 3152354, 2903340, 3152354, 3152354, 3132857, 3875935, 2199087, 2199087, 2199087, 2199087, 3875935, 3875935, 3875935, 3875935, 5383258, 3363901, 3462387, 2465826, 2224256]⟩,
⟨51784,100779993252,13399252351,0,0,0,0,[112257331, 112257331, 112257331, 112257331, 112257331, 115642322, 115642322, 128404650, 115642322, 115642322, 118670639, 103936882, 164469963, 164469963, 164469963, 164469963, 103936882, 103936882, 103936882, 103936882, 72442709, 115730785, 114108637, 155906036, 171012249],[3504613, 3504613, 3504613, 3504613, 3504613, 3390115, 3390115, 3032850, 3390115, 3390115, 3305341, 3793860, 2329590, 2329590, 2329590, 2329590, 3793860, 3793860, 3793860, 3793860, 5539804, 3387638, 3440256, 2472178, 2223205]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 139085259, 98102845, 184274262, 184274262, 184274262, 184274262, 98102845, 98102844, 98102845, 98102845, 78959542, 115463910, 112196064, 157170034, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2793947, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 5064910, 3395109, 3506743, 2451133, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 115463910, 112196064, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 3226191, 4040436, 2264346, 2264346, 2264346, 2264346, 4040436, 4040436, 4040436, 4040436, 5467968, 3395109, 3506743, 2469264, 2242129]⟩,
⟨48940,102603443605,12860330290,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 138717698, 128407599, 128407599, 128962109, 104269213, 178733286, 178733286, 178733286, 178733286, 104269213, 104269213, 104269213, 104269213, 75727992, 117544312, 114217586, 156543246, 171539636],[3012441, 3012441, 3012441, 3012441, 3012441, 3032768, 3032768, 2802017, 3032768, 3032768, 3017245, 3782307, 2129968, 2129968, 2129968, 2129968, 3782307, 3782307, 3782307, 3782307, 5288407, 3336871, 3436468, 2461569, 2216836]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3067242, 4040436, 2159859, 2159859, 2159859, 2159859, 4040436, 4040436, 4040436, 4040436, 5327838, 3395109, 3506743, 2463410, 2242129]⟩,
⟨50132,104080913140,12137695271,0,0,0,0,[138284383, 138284383, 138284383, 138284383, 138284383, 137639492, 137639492, 152829435, 137639492, 137639492, 134542340, 117629196, 186467133, 186467133, 186467133, 186467133, 117629196, 117629196, 117629196, 117629196, 77509334, 119013741, 118597392, 156888753, 171825595],[2811530, 2811530, 2811530, 2811530, 2811530, 2825690, 2825690, 2523403, 2825690, 2825690, 2893690, 3334495, 2036576, 2036576, 2036576, 2036576, 3334495, 3334495, 3334495, 3334495, 5165208, 3295736, 3307391, 2455816, 2213383]⟩,
⟨51867,100595705386,17548133952,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 127918780, 115845291, 115845291, 118817088, 98947444, 164672933, 164672933, 164672933, 164672933, 98947444, 98947444, 98947444, 98947444, 72489459, 115547500, 112472949, 155915104, 169983814],[3496265, 3496265, 3496265, 3496265, 3496265, 3384433, 3384433, 3046451, 3384433, 3384433, 3301241, 4004739, 2326211, 2326211, 2326211, 2326211, 4004739, 4004739, 4004739, 4004739, 5536083, 3392769, 3497118, 2472027, 2237786]⟩]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 107805771358234258 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 ![5000000000000,1490000000000,0,0] 107805771358234258 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 107805771358234258 ≤ 110180626898676093 := by decide +kernel
end p_31_25_0_0_0_v

namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489506093515,0,0,331287375],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264828727826,11847506883,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148149444228,26050127665,8236773109,690917800],
![0,25957770655,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417875310816,59656605098,448228590],
![3491344688470,0,0,1690851977],
![41655117377370,0,0,0],
![0,908091102520,39049190011,0],
![16137207159945,0,22373249232,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312828232840,100536561657,17294625516,547562559]
  | some i => match i.val with
    | 1 => ![440573480002,127914176041,17324639655,406453743]
    | 3 => ![440573480002,127914176041,17324639655,406453743]
    | 4 => ![440573480002,127914176041,17324639655,406453743]
    | 5 => ![1397962862008,100536561657,17294625516,517953138]
    | 7 => ![1458662379697,100750358736,17726992959,498174705]
    | 9 => ![1414459567347,100539365010,17294625516,512796762]
    | 10 => ![1529883522410,101349391203,18471765425,478228547]
    | 12 => ![1394813082796,100932827093,18405747873,519048601]
    | 13 => ![1822113097499,100536561657,17294625516,512796762]
    | 15 => ![1461524086862,100536561657,17294625516,512796762]
    | 16 => ![1628925256236,102116190738,18867028302,452833794]
    | 17 => ![1577940466869,100536561657,17294625516,512796762]
    | 18 => ![1739604735344,103690840038,23092412727,425177354]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 103358207, 100432974, 148042798, 162860960],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 88325987, 91816082, 122414205, 122414205, 122414205, 122414205, 91816082, 91816082, 91816082, 91816082, 67638297, 103358207, 100432974, 149455748, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3499663, 3499663, 3133639, 3499663, 3499663, 4506118, 4329874, 3200545, 3200545, 3200545, 3200545, 4329874, 4329874, 4329874, 4329874, 5946974, 3818318, 3941953, 2579575, 2356380]⟩,
⟨49888,100725404448,12875493195,0,0,0,0,[116664944, 116664944, 116664944, 116664944, 116664944, 116502839, 116502839, 129360134, 116502839, 116502839, 91286510, 93370990, 126517301, 126517301, 126517301, 126517301, 93370990, 93370990, 93370990, 93370990, 68583367, 103882799, 100942720, 149639053, 163341253],[3361488, 3361488, 3361488, 3361488, 3361488, 3366026, 3366026, 3007470, 3366026, 3366026, 4356616, 4251354, 3085684, 3085684, 3085684, 3085684, 4251354, 4251354, 4251354, 4251354, 5861208, 3796146, 3920408, 2576523, 2348383]⟩,
⟨53272,100514461349,15982548374,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 103358207, 100432974, 149505566, 162860960],[3474291, 3474291, 3474291, 3474291, 3474291, 3460897, 3460897, 3098978, 3460897, 3460897, 4465487, 4329874, 3169328, 3169328, 3169328, 3169328, 4329874, 4329874, 4329874, 4329874, 5923665, 3818318, 3941953, 2578745, 2356380]⟩,
⟨58946,101324293182,18466286909,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134600833, 121317173, 121317173, 94760215, 95953637, 131331635, 131331635, 131331635, 131331635, 95953637, 95953637, 95953637, 95953637, 69692256, 104754129, 101789389, 149854132, 164139004],[3202027, 3202027, 3202027, 3202027, 3202027, 3231255, 3231255, 2892406, 3231255, 3231255, 4181712, 4131272, 2964184, 2964184, 2964184, 2964184, 4131272, 4131272, 4131272, 4131272, 5760576, 3765450, 3884624, 2572942, 2335101]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111558220, 111558220, 111558220, 111558220, 111558220, 112186811, 112186811, 124567788, 112186811, 112186811, 88172350, 94698049, 122201273, 122201273, 122201273, 122201273, 94698049, 94698049, 94698049, 94698049, 67589253, 104706732, 101743334, 149446236, 164022515],[3528917, 3528917, 3528917, 3528917, 3528917, 3507065, 3507065, 3140258, 3507065, 3507065, 4513877, 4184339, 3206505, 3206505, 3206505, 3206505, 4184339, 4184339, 4184339, 4184339, 5951425, 3767098, 3886570, 2579733, 2337040]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 113402623, 113402623, 126204921, 113402623, 113402623, 109013300, 91816083, 151085505, 151085505, 151085505, 151085505, 91816083, 91816083, 91816083, 91816083, 74242180, 103358207, 100432974, 150736629, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3464799, 3464799, 3094429, 3464799, 3464799, 3617387, 4329874, 2552439, 2552439, 2552439, 2552439, 4329874, 4329874, 4329874, 4329874, 5396584, 3818318, 3941953, 2558248, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402622, 126204921, 113402622, 113402622, 91426090, 91816083, 126710750, 126710750, 126710750, 126710750, 91816083, 91816083, 91816083, 91816083, 68627924, 103358207, 100432974, 149647695, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3464799, 3464799, 3094429, 3464799, 3464799, 4349568, 4329874, 3080269, 3080269, 3080269, 3080269, 4329874, 4329874, 4329874, 4329874, 5857165, 3818318, 3941953, 2576379, 2356380]⟩,
⟨48940,102090908729,12966943191,0,0,0,0,[130282698, 130282698, 130282698, 130282698, 130282698, 127446620, 127446620, 137679561, 127446620, 127446620, 99590829, 97470851, 138026559, 138026559, 138026559, 138026559, 97470851, 97470851, 97470851, 97470851, 71234303, 105266005, 102286778, 150153225, 164607655],[2987214, 2987214, 2987214, 2987214, 2987214, 3059669, 3059669, 2824810, 3059669, 3059669, 3977546, 4067147, 2817191, 2817191, 2817191, 2817191, 4067147, 4067147, 4067147, 4067147, 5635981, 3747655, 3863602, 2567962, 2327298]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 126204920, 113402622, 113402622, 97104137, 91816082, 134580161, 134580161, 134580161, 134580161, 91816082, 91816082, 91816082, 91816082, 70440492, 103358206, 100432974, 149999258, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3464799, 3464799, 3094429, 3464799, 3464799, 4082646, 4329874, 2892860, 2892860, 2892860, 2892860, 4329874, 4329874, 4329874, 4329874, 5699160, 3818318, 3941953, 2570525, 2356380]⟩,
⟨50132,103665180204,12228370120,0,0,0,0,[139134944, 139134944, 139134944, 139134944, 139134944, 135493711, 135493711, 150446845, 135493711, 135493711, 104989066, 104432556, 145508173, 145508173, 145508173, 145508173, 104432556, 104432556, 104432556, 104432556, 72957549, 109977552, 107268758, 150487464, 164884287],[2792856, 2792856, 2792856, 2792856, 2792856, 2872802, 2872802, 2563073, 2872802, 2872802, 3757283, 3776629, 2652926, 2652926, 2652926, 2652926, 3776629, 3776629, 3776629, 3776629, 5498828, 3583866, 3678033, 2562397, 2322692]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 84173668, 91816082, 116659354, 116659354, 116659354, 116659354, 91816082, 91816082, 91816082, 91816082, 66312778, 103358206, 100432974, 149198652, 162860960],[3756867, 3756867, 3756867, 3756867, 3756867, 3699721, 3699721, 3312518, 3699721, 3699721, 4740852, 4329874, 3361644, 3361644, 3361644, 3361644, 4329874, 4329874, 4329874, 4329874, 6067266, 3818318, 3941953, 2583855, 2356380]⟩]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 102940816113631941 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 ![5000000000000,1490000000000,0,0] 102940816113631941 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 102940816113631941 ≤ 105287070645057306 := by decide +kernel
end p_31_25_25_0_0_v

namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813427,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307207007913,11891732058,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148149444228,22790922235,8236773109,700027940],
![0,29172750910,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417868743544,62628631620,1922444479],
![3491344688469,0,0,0],
![43743093049890,0,0,91053054],
![0,908097669792,41379560811,0],
![16794677047302,0,23248104421,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406556531018,100620628546,17553399323,500899002]
  | some i => match i.val with
    | 1 => ![440573468959,127914176041,17324639655,406453841]
    | 3 => ![440573468959,127914176041,17324639655,406453841]
    | 4 => ![440573468959,127914176041,17324639655,406453841]
    | 5 => ![1397962799897,100536561657,17294625491,503686338]
    | 7 => ![1432440046471,102303896845,17583304057,493653787]
    | 9 => ![1372081271281,100536561657,17294625491,512215874]
    | 10 => ![1529883460299,101657766934,18403519210,466551209]
    | 12 => ![1400492322706,100932827093,18448405331,502597414]
    | 13 => ![1822113366528,100536561657,17294625491,503686338]
    | 15 => ![1461524024751,100536561657,17294625491,503686338]
    | 16 => ![1621078934901,103168226091,18944725020,450659300]
    | 17 => ![1577940735898,100536561657,17294625491,503686338]
    | 18 => ![1728970338514,104106672750,21088845498,418204733]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103936882, 103936882, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3793860, 3793860, 2472460, 2242129]⟩,
⟨49888,102278569798,12539002814,0,0,0,0,[114567680, 114567680, 114567680, 114567680, 114567680, 117594949, 117594949, 128311560, 117594949, 117594949, 92074504, 92854247, 127609411, 127609411, 127609411, 127609411, 92854247, 92854247, 92854247, 92854247, 68834913, 107314424, 104277223, 155993269, 170043604],[3424298, 3424298, 3424298, 3424298, 3424298, 3335453, 3335453, 3035456, 3335453, 3335453, 4316824, 4277448, 3055112, 3055112, 3055112, 3055112, 4277448, 4277448, 4277448, 4277448, 5838380, 3676445, 3782029, 2470726, 2236790]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 103936882, 103936882, 155810993, 169722927],[3592120, 3592120, 3592120, 3592120, 3592120, 3460897, 3460897, 3098978, 3460897, 3460897, 4465487, 4329874, 3169328, 3169328, 3169328, 3169328, 4329874, 4329874, 4329874, 4329874, 5923665, 3793860, 3793860, 2473761, 2242129]⟩,
⟨58946,101632594921,18398057069,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 124135705, 124135705, 134102805, 124135705, 124135705, 96827154, 95708205, 134196281, 134196281, 134196281, 134196281, 95708205, 95708205, 95708205, 95708205, 70352072, 106079609, 105212837, 156287536, 170925160],[3202027, 3202027, 3202027, 3202027, 3202027, 3152354, 3152354, 2903340, 3152354, 3152354, 4094353, 4141645, 2901288, 2901288, 2901288, 2901288, 4141645, 4141645, 4141645, 4141645, 5706197, 3719372, 3749504, 2465826, 2224256]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[112012442, 112012442, 112012442, 112012442, 112012442, 115435350, 115435350, 128174837, 115435350, 115435350, 90516281, 94698049, 125449812, 125449812, 125449812, 125449812, 94698049, 94698049, 94698049, 94698049, 68337491, 104694182, 105297145, 155896790, 171004597],[3513126, 3513126, 3513126, 3513126, 3513126, 3395909, 3395909, 3039283, 3395909, 3395909, 4395512, 4184339, 3115567, 3115567, 3115567, 3115567, 4184339, 4184339, 4184339, 4184339, 5883522, 3767534, 3746573, 2472332, 2223297]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 103936882, 103936882, 157170034, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3545533, 4329874, 2504744, 2504744, 2504744, 2504744, 4329874, 4329874, 4329874, 4329874, 5345534, 3793860, 3793860, 2451133, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 103936882, 103936882, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3793860, 3793860, 2469264, 2242129]⟩,
⟨48940,103142691654,12748160755,0,0,0,0,[129655151, 129655151, 129655151, 129655151, 129655151, 127971475, 127971475, 138246557, 127971475, 127971475, 101275080, 97750270, 140360824, 140360824, 140360824, 140360824, 97750270, 97750270, 97750270, 97750270, 71771956, 108966238, 105882287, 156562935, 171555931],[3000992, 3000992, 3000992, 3000992, 3000992, 3044976, 3044976, 2812361, 3044976, 3044976, 3906361, 4055337, 2765940, 2765940, 2765940, 2765940, 4055337, 4055337, 4055337, 4055337, 5593189, 3619023, 3726231, 2461241, 2216639]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3793860, 3793860, 2463410, 2242129]⟩,
⟨50132,104080913140,12137695271,0,0,0,0,[138284383, 138284383, 138284383, 138284383, 138284383, 137639492, 137639492, 152829435, 137639492, 137639492, 106537320, 105462278, 147653954, 147653954, 147653954, 147653954, 105462278, 105462278, 105462278, 105462278, 73451788, 110759697, 108410516, 156888753, 171825595],[2811530, 2811530, 2811530, 2811530, 2811530, 2825690, 2825690, 2523403, 2825690, 2825690, 3703460, 3740832, 2609574, 2609574, 2609574, 2609574, 3740832, 3740832, 3740832, 3740832, 5459492, 3556676, 3638342, 2455816, 2213383]⟩,
⟨51867,100595705386,17548133952,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 127918780, 115845291, 115845291, 90812068, 92427486, 125859754, 125859754, 125859754, 125859754, 92427486, 92427486, 92427486, 92427486, 68431913, 104097541, 104213767, 155915104, 169983814],[3496265, 3496265, 3496265, 3496265, 3496265, 3384433, 3384433, 3046451, 3384433, 3384433, 4380575, 4298999, 3104091, 3104091, 3104091, 3104091, 4298999, 4298999, 4298999, 4298999, 5874953, 3788275, 3784235, 2472027, 2237786]⟩]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 105395058803670420 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 ![5000000000000,1490000000000,0,0] 105395058803670420 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 105395058803670420 ≤ 107769914344112255 := by decide +kernel
end p_31_25_8_0_0_v

namespace p_31_27_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663777897562,15839028993,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![4762488545,52015558365,0,129881667],
![0,0,8788781811,559458207],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417875310816,0,2139080565],
![3491344688469,0,59656605098,0],
![0,0,0,0],
![41655117377370,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985586742,101883223943,17314011999,537138548]
  | some i => match i.val with
    | 1 => ![440573480003,130360133085,16772630953,407624245]
    | 3 => ![440573480003,130360133085,16772630953,407624245]
    | 4 => ![440573480003,130360133085,16772630953,407624245]
    | 5 => ![1072010665272,96537379499,16742616814,524878901]
    | 7 => ![1122861336199,97289598883,17878536809,500689720]
    | 9 => ![1015510327005,96547842900,16828881516,556328495]
    | 10 => ![1173270631527,97376529718,19350994014,477610506]
    | 12 => ![963980060808,96933644936,21161946074,587301489]
    | 13 => ![1378218961290,96537379499,16742616814,514374690]
    | 15 => ![1108946291155,96537379499,16742616814,514374690]
    | 16 => ![1184688811979,96537379499,16742616814,514374690]
    | 17 => ![1198202944252,96537379499,16742616814,514374690]
    | 18 => ![1177979761447,97755705743,21508415159,475454583]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095932, 113095932, 84892811, 91816082, 117656041, 117656041, 117656041, 117656041, 91816082, 91816083, 91816083, 91816083, 66542346, 103358206, 100432974, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3475461, 3475461, 3207195, 3475461, 3475461, 4698089, 4329874, 3333743, 3333743, 3333743, 3333743, 4329874, 4329874, 4329874, 4329874, 6046432, 3818318, 3941953, 2583114, 2356380]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 104736819, 101772570, 149396741, 163981551],[3654648, 3654648, 3654648, 3654648, 3654648, 3246531, 3246531, 2983136, 3246531, 3246531, 4554244, 4133440, 3237519, 3237519, 3237519, 3237519, 4133440, 4133440, 4133440, 4133440, 5974583, 3766052, 3885335, 2580557, 2337722]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 103433451, 100506090, 149072555, 162929850],[4060769, 4060769, 4060769, 4060769, 4060769, 3460897, 3460897, 3194526, 3460897, 3460897, 4861954, 4326031, 3449706, 3449706, 3449706, 3449706, 4326031, 4326031, 4326031, 4326031, 6126265, 3815138, 3938863, 2585955, 2355233]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 89831621, 96297731, 124500917, 124500917, 124500917, 124500917, 96297731, 96297731, 96297731, 96297731, 68118931, 105553127, 103476764, 149548971, 164107544],[3486187, 3486187, 3486187, 3486187, 3486187, 3227079, 3227079, 2820334, 3227079, 3227079, 4430086, 4116729, 3142130, 3142130, 3142130, 3142130, 4116729, 4116729, 4116729, 4116729, 5903356, 3737674, 3813307, 2578023, 2335625]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[92668101, 92668101, 92668101, 92668101, 92668101, 110031567, 110031567, 122174691, 110031567, 110031567, 79623779, 94698049, 110353497, 110353497, 110353497, 110353497, 94698049, 94698049, 94698049, 94698049, 64860345, 104706732, 105643608, 148916940, 163584443],[4286848, 4286848, 4286848, 4286848, 4286848, 3581988, 3581988, 3207250, 3581988, 3581988, 5018971, 4184339, 3570797, 3570797, 3570797, 3570797, 4184339, 4184339, 4184339, 4184339, 6207398, 3767098, 3734529, 2588546, 2344334]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095932, 113095931, 99827671, 91816082, 138354808, 138354808, 138354808, 138354808, 91816082, 91816082, 91816082, 91816082, 71309909, 103358206, 100432974, 150167890, 162860960],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 3967536, 4329874, 2809984, 2809984, 2809984, 2809984, 4329874, 4329874, 4329874, 4329874, 5629963, 3818318, 3941953, 2567718, 2356380]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816082, 91816082, 91816082, 67117425, 103358206, 100432974, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3475461, 3475461, 3207195, 3475461, 3475461, 4590966, 4329874, 3263850, 3263850, 3263850, 3263850, 4329874, 4329874, 4329874, 4329874, 5994243, 3818318, 3941953, 2581257, 2356380]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 103358206, 100432974, 149583453, 162860960],[3448030, 3448030, 3448030, 3448030, 3448030, 3475461, 3475461, 3207195, 3475461, 3475461, 4401963, 4329874, 3120523, 3120523, 3120523, 3120523, 4329874, 4329874, 4329874, 4329874, 5887223, 3818318, 3941953, 2577448, 2356380]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103358206, 100432974, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 4368678, 4329874, 3094951, 3094951, 3094951, 3094951, 4329874, 4329874, 4329874, 4329874, 5868128, 3818318, 3941953, 2576769, 2356380]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 106277767, 106052082, 149563192, 164119314],[3470451, 3470451, 3470451, 3470451, 3470451, 3142231, 3142231, 2812574, 3142231, 3142231, 4418488, 4058844, 3133219, 3133219, 3133219, 3133219, 4058844, 4058844, 4058844, 4058844, 5896702, 3712483, 3720329, 2577786, 2335429]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 104022460, 101078428, 149176666, 163469121],[3920697, 3920697, 3920697, 3920697, 3920697, 3384433, 3384433, 3095354, 3384433, 3384433, 4761967, 4230449, 3375421, 3375421, 3375421, 3375421, 4230449, 4230449, 4230449, 4230449, 6077553, 3790885, 3914673, 2584221, 2346254]⟩]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 100859113138467508 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 ![5000000000000,1490000000000,0,0] 100859113138467508 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 100859113138467508 ≤ 103233968678909343 := by decide +kernel
end p_31_27_24_0_0_v

namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849151879982,20202639198,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![660228523988,75646548011,59366279,0],
![0,0,10286194294,598718582],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2156865941682,260468873057,0,468893324],
![4093671169650,140163849795,67885959930,1212715562],
![0,0,0,168876351],
![42880160894602,901925822097,57622197632,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![781842930749,92012645353,16933977317,562820428]
  | some i => match i.val with
    | 1 => ![440573468958,129512212342,16963991480,406961275]
    | 3 => ![440573468958,129512212342,16963991480,406961275]
    | 4 => ![440573468958,129512212342,16963991480,406961275]
    | 5 => ![757225692569,92061135242,16958341521,581807978]
    | 7 => ![948291736206,93261862939,18008538150,487185619]
    | 9 => ![778634189435,95934294801,16958225374,565113673]
    | 10 => ![828843075406,100388046435,18684519332,529230380]
    | 12 => ![700473474094,91965318716,17450947060,630895759]
    | 13 => ![1033111548747,92124461722,16933977317,524532020]
    | 15 => ![835421956749,92124461722,16933977317,524532020]
    | 16 => ![687473815615,91950648039,16933977317,643967189]
    | 17 => ![835421956749,94567689731,16958754946,524532020]
    | 18 => ![687473954958,91950648039,17421698142,643967189]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 4104970, 4501220, 2908932, 2908932, 2908932, 2908932, 4501220, 4501220, 4501220, 4501220, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 4104970, 4501220, 2908932, 2908932, 2908932, 2908932, 4501220, 4501220, 4501220, 4501220, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 96575943, 88422980, 133848119, 133848119, 133848119, 133848119, 88422980, 88422980, 88422980, 88422980, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 4104970, 4501220, 2908932, 2908932, 2908932, 2908932, 4501220, 4501220, 4501220, 4501220, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120569943, 108586317, 108586317, 110550383, 98102844, 153215804, 153215804, 153215804, 153215804, 98102844, 98102844, 98102844, 98102844, 68872021, 115463910, 112196064, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3252172, 3632230, 3632230, 3563953, 4040436, 2516970, 2516970, 2516970, 2516970, 4040436, 4040436, 4040436, 4040436, 5835013, 3395109, 3506743, 2483710, 2242129]⟩,
⟨49888,93238705459,14497472589,0,0,0,0,[117044887, 117044887, 117044887, 117044887, 117044887, 121501807, 121501807, 131414714, 121501807, 121501807, 119869345, 101967245, 166131293, 166131293, 166131293, 166131293, 101967245, 101967245, 101967245, 101967245, 71846855, 116767677, 113462931, 155790465, 170916597],[3350852, 3350852, 3350852, 3350852, 3350852, 3226086, 3226086, 2962360, 3226086, 3226086, 3271785, 3877107, 2301930, 2301930, 2301930, 2301930, 3877107, 3877107, 3877107, 3877107, 5587228, 3358612, 3462702, 2474103, 2224360]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 111594546, 98102844, 154662948, 154662948, 154662948, 154662948, 98102844, 98102844, 98102844, 98102844, 69205342, 115463910, 112196064, 155278121, 169722927],[4124894, 4124894, 4124894, 4124894, 4124894, 3581922, 3581922, 3207191, 3581922, 3581922, 3527654, 4040436, 2492876, 2492876, 2492876, 2492876, 4040436, 4040436, 4040436, 4040436, 5804763, 3395109, 3506743, 2482633, 2242129]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 114043406, 104302501, 158056912, 158056912, 158056912, 158056912, 104302501, 104302501, 104302501, 104302501, 69987077, 117555542, 114228499, 155429745, 170618047],[3862973, 3862973, 3862973, 3862973, 3862973, 3463937, 3463937, 3101696, 3463937, 3463937, 3442523, 3781150, 2436367, 2436367, 2436367, 2436367, 3781150, 3781150, 3781150, 3781150, 5735247, 3336557, 3436089, 2480109, 2227965]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 107782378, 98421733, 149379526, 149379526, 149379526, 149379526, 98421733, 98421733, 98421733, 98421733, 67988408, 115478498, 112805553, 155042085, 170297200],[4605053, 4605053, 4605053, 4605053, 4605053, 3765592, 3765592, 3371416, 3765592, 3765592, 3660178, 4026958, 2580844, 2580844, 2580844, 2580844, 4026958, 4026958, 4026958, 4026958, 5915201, 3394701, 3485555, 2486563, 2232568]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 124006310, 98102845, 171864864, 171864864, 171864864, 171864864, 98102844, 98102844, 98102844, 98102844, 73167473, 115463910, 112196064, 156046611, 169722927],[3168103, 3168103, 3168103, 3168103, 3168103, 3544089, 3544089, 3168103, 3544089, 3544089, 3155976, 4040436, 2212909, 2212909, 2212909, 2212909, 4040436, 4040436, 4040436, 4040436, 5482120, 3395109, 3506743, 2469838, 2242129]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113721, 103113721, 103113721, 103113721, 103113721, 111121767, 111121767, 123573084, 111121767, 111121767, 114364298, 98102844, 158501648, 158501648, 158501648, 158501648, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3544089, 3544089, 3168103, 3544089, 3544089, 3431368, 4040436, 2428962, 2428962, 2428962, 2428962, 4040436, 4040436, 4040436, 4040436, 5727095, 3395109, 3506743, 2479778, 2242129]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67786005, 115463910, 112196064, 155002828, 169722927],[4700464, 4700464, 4700464, 4700464, 4700464, 3796633, 3796633, 3398730, 3796633, 3796633, 3682219, 4040436, 2595475, 2595475, 2595475, 2595475, 4040436, 4040436, 4040436, 4040436, 5933569, 3395109, 3506743, 2487217, 2242129]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 114364298, 98102844, 158501648, 158501648, 158501648, 158501648, 98102844, 98102844, 98102844, 98102844, 70089513, 115463910, 112196064, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3448476, 3448476, 3168103, 3448476, 3448476, 3431368, 4040436, 2428962, 2428962, 2428962, 2428962, 4040436, 4040436, 4040436, 4040436, 5727095, 3395109, 3506743, 2479778, 2242129]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871290, 103871289, 107148331, 98102844, 148500776, 148500776, 148500776, 148500776, 98102844, 98102844, 98102844, 98102844, 67786005, 115463910, 112771068, 155002828, 170264709],[4700464, 4700464, 4700464, 4700464, 4700464, 3796633, 3796633, 3398730, 3796632, 3796633, 3682219, 4040436, 2595475, 2595475, 2595475, 2595475, 4040436, 4040436, 4040436, 4040436, 5933569, 3395109, 3486754, 2487217, 2233109]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 111751047, 98102844, 154879848, 154879848, 154879848, 154879848, 98102844, 98102844, 98102844, 98102844, 69255301, 115463910, 112196064, 155287811, 169722927],[4108155, 4108155, 4108155, 4108155, 4108155, 3699721, 3699721, 3200449, 3699721, 3699721, 3522213, 4040436, 2489264, 2489264, 2489264, 2489264, 4040436, 4040436, 4040436, 4040436, 5800230, 3395109, 3506743, 2482472, 2242129]⟩]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 102012946085114228 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 ![5000000000000,1490000000000,0,0] 102012946085114228 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 102012946085114228 ≤ 104359200616539593 := by decide +kernel
end p_31_27_3_0_0_v

namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,16949745568,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124598521653,52015558365,0,689339872],
![0,0,8788781811,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,417868743544,0,2013497532],
![3491344688469,0,62628631620,0],
![43743093049890,0,0,0],
![0,705201495031,40805328242,0],
![16794677047302,202896174762,23822336990,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033715033669,95426662925,16742616788,547561871]
  | some i => match i.val with
    | 1 => ![440573468958,130360133085,16772630953,407624245]
    | 3 => ![440573468958,130360133085,16772630953,407624245]
    | 4 => ![440573468958,130360133085,16772630953,407624245]
    | 5 => ![1118849662837,95426662925,16742616788,517953138]
    | 7 => ![1221102214961,97594905050,17662771673,486537336]
    | 9 => ![1135346368177,96547842900,16828881516,512219122]
    | 10 => ![1173270620482,99833871941,18807162939,499933071]
    | 12 => ![1045321119970,95426662925,17576925274,543525534]
    | 13 => ![1378218945309,95426662925,16742616788,514374407]
    | 15 => ![1108946275175,95426662925,16742616788,521397333]
    | 16 => ![1184688795998,97010723713,16742616788,514374407]
    | 17 => ![1198202928271,95426662925,16767394420,514374407]
    | 18 => ![1198816750082,96202440235,17924832225,492778662]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358207, 103936882, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 103358206, 103936882, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816083, 91816083, 91816083, 91816083, 67271617, 103936882, 103936882, 155690054, 169722927],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 4564124, 4329874, 3245110, 3245110, 3245110, 3245110, 4329874, 4329874, 4329874, 4329874, 5980250, 3793860, 3793860, 2475774, 2242129]⟩,
⟨49888,97570707889,13558952330,0,0,0,0,[117385455, 117385455, 117385455, 117385455, 117385455, 119311703, 119311703, 128891475, 119311703, 119311703, 92164539, 95125198, 127734193, 127734193, 127734193, 127734193, 95125198, 95125198, 95125198, 95125198, 68863654, 108080594, 105021710, 155998844, 170745076],[3341318, 3341318, 3341318, 3341318, 3341318, 3287395, 3287395, 3019222, 3287395, 3287395, 4312277, 4166286, 3051619, 3051619, 3051619, 3051619, 4166286, 4166286, 4166286, 4166286, 5835772, 3649811, 3756148, 2470633, 2226431]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 87981922, 92039111, 121937352, 121937352, 121937352, 121937352, 92039111, 92039111, 92039111, 92039111, 67528464, 106079561, 104009997, 155739872, 169791817],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 4523493, 4318611, 3213894, 3213894, 3213894, 3213894, 4318611, 4318611, 4318611, 4318611, 5956941, 3719373, 3791319, 2474945, 2240982]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 89831621, 99144979, 124500917, 124500917, 124500917, 124500917, 99144979, 99144979, 99144979, 99144979, 68118931, 109436783, 106339515, 155854398, 170969511],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 4430086, 3996390, 3142130, 3142130, 3142130, 3142130, 3996390, 3996390, 3996390, 3996390, 5903356, 3602665, 3710337, 2473038, 2223721]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816082, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 103936882, 104920500, 155468006, 170649714],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 4775496, 4329874, 3384248, 3384248, 3384248, 3384248, 4329874, 4329874, 4329874, 4329874, 6084144, 3793860, 3759666, 2479472, 2227582]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 99827671, 91816082, 138354808, 138354808, 138354808, 138354808, 91816082, 91816082, 91816082, 91816082, 71309909, 103936882, 103936882, 156473317, 169722927],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 3967536, 4329874, 2809984, 2809984, 2809984, 2809984, 4329874, 4329874, 4329874, 4329874, 5629963, 3793860, 3793860, 2462733, 2242129]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816083, 91816083, 91816083, 67117425, 103936882, 103936882, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 4590966, 4329874, 3263850, 3263850, 3263850, 3263850, 4329874, 4329874, 4329874, 4329874, 5994243, 3793860, 3793860, 2476272, 2242129]⟩,
⟨48940,96986666722,14028681761,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 106964169, 103936882, 155888880, 169722927],[3448030, 3448030, 3448030, 3448030, 3448030, 3475461, 3475461, 3207195, 3475461, 3475461, 4401963, 4329874, 3120523, 3120523, 3120523, 3120523, 4329874, 4329874, 4329874, 4329874, 5887223, 3688621, 3793860, 2472464, 2242129]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 103936882, 103936882, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 4368678, 4329874, 3094951, 3094951, 3094951, 3094951, 4329874, 4329874, 4329874, 4329874, 5868128, 3793860, 3793860, 2471785, 2242129]⟩,
⟨50132,96178577186,13861261203,0,0,0,0,[115243120, 115243120, 115243120, 115243120, 115243120, 117805260, 117805260, 130806291, 117805260, 117805260, 91077589, 96068831, 126227750, 126227750, 126227750, 126227750, 96068831, 96068831, 96068831, 96068831, 68516674, 105419464, 105331061, 155931544, 171033361],[3401290, 3401290, 3401290, 3401290, 3401290, 3329566, 3329566, 2975718, 3329566, 3329566, 4367167, 4126403, 3093790, 3093790, 3093790, 3093790, 4126403, 4126403, 4126403, 4126403, 5867261, 3742321, 3745394, 2471754, 2222950]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 83025006, 91816083, 115067381, 115067381, 115067381, 115067381, 91816083, 91816083, 91816083, 91816083, 65946098, 103936882, 103936882, 155432958, 169722927],[3986804, 3986804, 3986804, 3986804, 3986804, 3699721, 3699721, 3312518, 3699721, 3699721, 4809156, 4329874, 3406926, 3406926, 3406926, 3406926, 4329874, 4329874, 4329874, 4329874, 6100542, 3793860, 3793860, 2480055, 2242129]⟩]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 102160136641828082 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 ![5000000000000,1490000000000,0,0] 102160136641828082 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 102160136641828082 ≤ 104506391173253447 := by decide +kernel
end p_31_27_9_0_0_v

namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![276186985808,1467200289,0,0],
![0,0,0,0],
![0,0,0,3845365],
![0,0,0,0],
![0,0,0,0],
![913401657245,25679100025,10430167197,609844626],
![0,59215206775,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498067,400730565407,0,1804512514],
![4093671169650,0,68950917094,0],
![0,0,0,0],
![42880160894602,699573140434,33802712207,0],
![16794677047302,202352681664,23819485426,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985839234,104964021567,16729894635,541384201]
  | some i => match i.val with
    | 1 => ![440573468958,134605942994,15814427691,407624245]
    | 3 => ![440573468958,134605942994,15814427691,407624245]
    | 4 => ![440573468958,134605942994,15814427691,407624245]
    | 5 => ![1072010649291,101340485603,15784413527,555533335]
    | 7 => ![1106709849730,102527080703,16756846655,521735817]
    | 9 => ![1021328431238,101387299573,15808661586,555533335]
    | 10 => ![1173270620482,102979020243,18111114432,492793614]
    | 12 => ![961539017090,101344385883,16430212281,588925055]
    | 13 => ![1379364356682,101340485603,15784413527,555533335]
    | 15 => ![1108946275175,101340485603,15784413527,555533335]
    | 16 => ![1198090340857,101750769983,16101902606,544499055]
    | 17 => ![1198202928271,101340485603,15784413527,555533335]
    | 18 => ![1139348081026,102459779584,18489155624,504919703]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243611, 151590853, 151590853, 151590853, 151590853, 83243611, 83243611, 83243611, 83243611, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5178846, 5178846, 5626214, 5178846, 5178846, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,134572865316,15809557427,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5178846, 5178846, 5626214, 5178846, 5178846, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,134572865316,15809557427,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 5178846, 5178846, 5626214, 5178846, 5178846, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,101315389719,14895264843,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 105096252, 105096252, 101191711, 105096252, 105096252, 110306180, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 70599892, 115463910, 112196064, 155548606, 169722927],[3831211, 3831211, 3831211, 3831211, 3831211, 3753557, 3753557, 3909885, 3753557, 3753557, 3572442, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5686474, 3395109, 3506743, 2478130, 2242129]⟩,
⟨49888,102501700104,12490662049,0,0,0,0,[106388808, 106388808, 106388808, 106388808, 106388808, 112458462, 112458462, 103796121, 112458462, 112458462, 111998577, 97770105, 183649250, 183649250, 183649250, 183649250, 97770105, 97770105, 97770105, 97770105, 71140145, 116643765, 113342526, 155653393, 170803149],[3708623, 3708623, 3708623, 3708623, 3708623, 3497621, 3497621, 3799809, 3497621, 3497621, 3513608, 4054499, 2070604, 2070604, 2070604, 2070604, 4054499, 4054499, 4054499, 4054499, 5643475, 3362081, 3466888, 2476385, 2225730]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[98181052, 98181052, 98181052, 98181052, 98181052, 105515182, 105515183, 97387662, 105515183, 105515183, 107834235, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 69810788, 115463910, 112196064, 155395552, 169722927],[4037130, 4037130, 4037130, 4037130, 4037130, 3738993, 3738993, 4070663, 3738993, 3738993, 3658375, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5749819, 3395109, 3506743, 2480678, 2242129]⟩,
⟨58946,102953531205,18105722451,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 117801668, 117801668, 108791990, 117801668, 117801668, 115244990, 102544656, 192149976, 192149976, 192149976, 192149976, 102544656, 102544656, 102544656, 102544656, 72176477, 117093137, 114907768, 155854398, 170969511],[3486187, 3486187, 3486187, 3486187, 3486187, 3329667, 3329667, 3625080, 3329667, 3329667, 3401237, 3852703, 1967952, 1967952, 1967952, 1967952, 3852703, 3852703, 3852703, 3852703, 5560993, 3349501, 3412475, 2473038, 2223721]⟩,
⟨51784,101319289063,13278923968,0,0,0,0,[92433427, 92433427, 92433427, 92433427, 92433427, 100653030, 100653030, 92900027, 100653030, 100653030, 104918082, 96060874, 174931743, 174931743, 174931743, 174931743, 96060874, 96060874, 96060874, 96060874, 68879883, 115467789, 112957437, 155214995, 170440309],[4298699, 4298699, 4298699, 4298699, 4298699, 3932652, 3932652, 4275136, 3932652, 3932652, 3759750, 4126739, 2175874, 2175874, 2175874, 2175874, 4126739, 4126739, 4126739, 4126739, 5834299, 3395000, 3480275, 2483684, 2230185]⟩,
⟨46746,101315389719,10688858393,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096252, 105096252, 115184120, 105096252, 105096252, 125296919, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75385293, 115463910, 112196064, 156476776, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3402941, 3753557, 3753557, 3119847, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5312108, 3395109, 3506743, 2462676, 2242129]⟩,
⟨49416,101315389719,12570013049,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 105096252, 105096252, 103964007, 105096252, 105096252, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3753557, 3753557, 3792917, 3753557, 3753557, 3509816, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5640703, 3395109, 3506743, 2476272, 2242129]⟩,
⟨48940,101725575654,13042936495,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 108767823, 108767823, 110654882, 108767823, 108767823, 116455533, 95414757, 179225016, 179225016, 179225016, 179225016, 95414757, 95414757, 95414757, 95414757, 72562912, 115849121, 112570372, 155929351, 170075608],[3403244, 3403244, 3403244, 3403244, 3403244, 3625920, 3625920, 3560320, 3625920, 3625920, 3367350, 4154048, 2124030, 2124030, 2124030, 2124030, 4154048, 4154048, 4154048, 4154048, 5530237, 3384326, 3493731, 2471790, 2236257]⟩,
⟨54848,101315389719,15445190180,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 110663331, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3560026, 3753557, 3753557, 3367196, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5530098, 3395109, 3506743, 2471785, 2242129]⟩,
⟨50132,102434415134,12496810333,0,0,0,0,[109526355, 109526355, 109526355, 109526355, 109526355, 115112641, 115112641, 106245856, 115112641, 115112641, 113590463, 104001130, 189391353, 189391353, 189391353, 189391353, 104001130, 104001130, 104001130, 104001130, 71648313, 116576846, 115385245, 155751956, 170884725],[3599551, 3599551, 3599551, 3599551, 3599551, 3405353, 3405353, 3713592, 3405353, 3405353, 3458269, 3791627, 2001264, 2001264, 2001264, 2001264, 3791627, 3791627, 3791627, 3791627, 5603030, 3363954, 3397311, 2474744, 2224745]⟩,
⟨51867,104938056243,16724826858,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 107845611, 107845611, 99538585, 107845611, 107845611, 109231947, 97587160, 182124324, 182124324, 182124324, 182124324, 97587160, 97587160, 97587160, 97587160, 70256971, 116582043, 113282551, 155482093, 170661373],[3920697, 3920697, 3920697, 3920697, 3920697, 3657980, 3657980, 3979754, 3657980, 3657980, 3609786, 4062231, 2089018, 2089018, 2089018, 2089018, 4062231, 4062231, 4062231, 4062231, 5713767, 3363808, 3468973, 2479237, 2227442]⟩]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 103604068090370485 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 ![5000000000000,1490000000000,0,0] 103604068090370485 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 103604068090370485 ≤ 105978923630812320 := by decide +kernel
end p_31_31_0_0_0_v

namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![526378219231,3576906184,0,0],
![0,0,0,0],
![0,674395214,0,3374547],
![0,0,0,0],
![0,0,0,0],
![305797636202,45567413620,9079689365,692607937],
![0,15093713742,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,418395342950,0,472042223],
![3491344688469,0,63693588784,1388518589],
![43743093049890,0,0,99170748],
![0,908097669792,40276330103,0],
![16794677047302,0,24351335129,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780503471655,99094099178,15386752070,563777682]
  | some i => match i.val with
    | 1 => ![440573468958,136367985582,15416766235,406961275]
    | 3 => ![440573468958,136367985582,15416766235,406961275]
    | 4 => ![440573468958,136367985582,15416766235,406961275]
    | 5 => ![757225692569,99035822680,15411116275,582451178]
    | 7 => ![863148506734,101388560982,16727733423,514880503]
    | 9 => ![728326490105,103273623625,15411000129,606485133]
    | 10 => ![828843075406,107729855594,17059713501,529230380]
    | 12 => ![667991280238,98968290363,15830636877,663556861]
    | 13 => ![961874180201,99101224461,15386752070,561497913]
    | 15 => ![777456326396,99087302581,15386752070,565955580]
    | 16 => ![657436817986,100020835895,15386752070,674169509]
    | 17 => ![835421956749,101512826390,15411529701,561497769]
    | 18 => ![658320960329,98952938695,15808878656,673280440]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,136334485115,15411991386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4924572, 4924572, 5349933, 4924572, 4924572, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,136334485115,15411991386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4924572, 4924572, 5349933, 4924572, 4924572, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,136334485115,15411991386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4924572, 4924572, 5349933, 4924572, 4924572, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,99011279782,15406395570,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586637, 96343500, 103936882, 103936882, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 104095281, 103936882, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3935458, 3935458, 4114794, 3793860, 3793860, 5164421, 4523276, 3009852, 3009852, 3009852, 3009852, 4523276, 4523276, 4523276, 4523276, 6212106, 3788354, 3793860, 2483710, 2242129]⟩,
⟨49888,101363453562,12737261042,0,0,0,0,[106535897, 106535897, 106535897, 106535897, 106535897, 112997616, 112997616, 104293745, 112997616, 112997616, 82686943, 92809921, 137865377, 137865377, 137865377, 137865377, 92809921, 92809921, 92809921, 92809921, 66463656, 108591583, 105518236, 155533343, 170703790],[3703510, 3703510, 3703510, 3703510, 3703510, 3478878, 3478878, 3781454, 3478878, 3478878, 4829258, 4279687, 2820730, 2820730, 2820730, 2820730, 4279687, 4279687, 4279687, 4279687, 6053573, 3632047, 3738887, 2478384, 2226929]⟩,
⟨53272,103248063899,15406269674,0,0,0,0,[89895233, 89895233, 89895233, 89895233, 89895233, 102033781, 102033781, 94174423, 102033781, 102033781, 76111210, 87986220, 126901543, 126901543, 126901543, 126901543, 87986220, 87986220, 87986220, 87986220, 64364526, 106964169, 103936882, 155126198, 169722927],[4426874, 4426874, 4426874, 4426874, 4426874, 3874295, 3874295, 4210781, 3874295, 3874295, 5261903, 4523276, 3074928, 3074928, 3074928, 3074928, 4523276, 4523276, 4523276, 4523276, 6258291, 3688621, 3793860, 2485163, 2242129]⟩,
⟨58946,107703226629,17054573796,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 110207858, 110207858, 101718874, 110207858, 110207858, 81013741, 93906877, 135075619, 135075619, 135075619, 135075619, 93906877, 93906877, 93906877, 93906877, 65929531, 108382314, 105877852, 155429745, 170618047],[3862973, 3862973, 3862973, 3862973, 3862973, 3575860, 3575860, 3887604, 3575860, 3575860, 4928753, 4224292, 2881982, 2881982, 2881982, 2881982, 4224292, 4224292, 4224292, 4224292, 6102046, 3639322, 3726386, 2480109, 2227965]⟩,
⟨51784,98943763669,13808954288,0,0,0,0,[82448217, 82448217, 82448217, 82448217, 82448217, 97127255, 97127256, 89645832, 97127255, 97127255, 73168443, 88097870, 121995017, 121995017, 121995017, 121995017, 88097870, 88097870, 88097870, 88097870, 63425125, 103966220, 104460206, 154943993, 170216014],[4843454, 4843454, 4843454, 4843454, 4843454, 4081669, 4081669, 4439468, 4081669, 4081669, 5482043, 4517638, 3212279, 3212279, 3212279, 3212279, 4517638, 4517638, 4517638, 4517638, 6354714, 3792840, 3775668, 2488196, 2233920]⟩,
⟨46746,99076665870,11171505399,0,0,0,0,[112282179, 112282179, 112282179, 112282179, 112282179, 103936882, 103936882, 111703805, 103936882, 103936882, 87502144, 87986220, 145893846, 145893846, 145893846, 145893846, 87986220, 87986220, 87986220, 87986220, 68000783, 104220269, 103936882, 155831483, 169722927],[3503749, 3503749, 3503749, 3503749, 3503749, 3793860, 3793860, 3523856, 3793860, 3793860, 4547721, 4523276, 2644458, 2644458, 2644458, 2644458, 4523276, 4523276, 4523276, 4523276, 5914078, 3784009, 3793860, 2473420, 2242129]⟩,
⟨49416,99062747331,13055230193,0,0,0,0,[95959160, 95959160, 95959160, 95959160, 95959160, 103223725, 103223725, 97861946, 103936882, 103936882, 78507434, 87986220, 130896810, 130896810, 130896810, 130896810, 87986220, 87986220, 87986220, 87986220, 65129458, 104087054, 103936882, 155274564, 169722927],[4131038, 4131038, 4131038, 4131038, 4131038, 3824002, 3824002, 4050617, 3793860, 3793860, 5096178, 4523276, 2973731, 2973731, 2973731, 2973731, 4523276, 4523276, 4523276, 4523276, 6179775, 3788640, 3793860, 2482692, 2242129]⟩,
⟨48940,99996056651,13402695502,0,0,0,0,[81145504, 81145504, 81145504, 81145504, 81145504, 96268953, 96268953, 88853641, 96268953, 96268953, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 105977733, 103936882, 154912120, 169722927],[4920918, 4920918, 4920918, 4920918, 4920918, 4117945, 4117945, 4479472, 4117945, 4117945, 5523014, 4523276, 3236306, 3236306, 3236306, 3236306, 4523276, 4523276, 4523276, 4523276, 6371582, 3722913, 3793860, 2488727, 2242129]⟩,
⟨54848,101487689154,15406805617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 102212692, 103936882, 103936882, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 106964169, 103936882, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3793860, 3793860, 3866733, 3793860, 3793860, 4909671, 4523276, 2870235, 2870235, 2870235, 2870235, 4523276, 4523276, 4523276, 4523276, 6092750, 3688621, 3793860, 2479778, 2242129]⟩,
⟨50132,98928415685,13261498300,0,0,0,0,[81254640, 81254640, 81254640, 81254640, 81254640, 96340857, 96340858, 88920008, 96340857, 96340857, 72696788, 87986220, 121208619, 121208619, 121208619, 121208619, 87986220, 87986220, 87986220, 87986220, 63274561, 103936882, 104434554, 154914790, 170191844],[4914428, 4914428, 4914428, 4914428, 4914428, 4114906, 4114906, 4476121, 4114906, 4114906, 5519582, 4523276, 3234293, 3234293, 3234293, 3234293, 4523276, 4523276, 4523276, 4523276, 6370169, 3793860, 3776559, 2488682, 2234322]⟩,
⟨45067,99069542297,12892570579,0,0,0,0,[96335274, 96335274, 96335274, 96335274, 96335274, 103571885, 103571885, 98090664, 103936882, 103936882, 78656059, 87986220, 131144615, 131144615, 131144615, 131144615, 87986220, 87986220, 87986220, 87986220, 65176902, 104206652, 103936882, 155283766, 169722927],[4115142, 4115142, 4115142, 4115142, 4115142, 3809287, 3809287, 4040950, 3793860, 3793860, 5085899, 4523276, 2968290, 2968290, 2968290, 2968290, 4523276, 4523276, 4523276, 4523276, 6174906, 3784482, 3793860, 2482539, 2242129]⟩]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 98286836759510028 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 ![5000000000000,1490000000000,0,0] 98286836759510028 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 98286836759510028 ≤ 100633091290935393 := by decide +kernel
end p_31_31_11_0_0_v

namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136670244650,0,0,0],
![0,0,0,146720664],
![77678993246,22926359887,0,0],
![0,0,0,720247610],
![0,0,0,0],
![570499373469,51090582185,0,0],
![0,0,4044411962,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,418530529201,0,1788500344],
![3491344688469,0,66502345728,0],
![43743093049890,0,0,0],
![0,706325292260,40468006442,0],
![16794677047302,201772377533,24159658790,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761345067382,90380119697,17613272529,611265256]
  | some i => match i.val with
    | 1 => ![440573468958,126502247276,17643286692,406961275]
    | 3 => ![440573468958,126502247276,17643286692,406961275]
    | 4 => ![440573468958,126502247276,17643286692,406961275]
    | 5 => ![757225692569,90251204677,17613272529,616873730]
    | 7 => ![894799701198,92873531479,19544386072,529044848]
    | 9 => ![729822247020,92712029040,17637520587,634883287]
    | 10 => ![828843075406,96845061257,19468612578,566138700]
    | 12 => ![688069297806,89758480415,19317358752,668235838]
    | 13 => ![1038884302856,91518490465,17613272529,561743194]
    | 15 => ![840644688224,91518490465,17613272529,561743194]
    | 16 => ![664563932463,90833453631,17613272529,688778341]
    | 17 => ![835421956749,91518490465,17638050159,561743194]
    | 18 => ![681729376590,89713239130,20043362439,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 104964984, 103936882, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 4168042, 4168042, 5501536, 3797856, 3797856, 5324066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6212106, 3758120, 3793860, 2483710, 2242129]⟩,
⟨49888,92850467176,14581583690,0,0,0,0,[110442502, 110442502, 110442502, 110442502, 110442502, 110243929, 110243929, 83249405, 118546298, 118546298, 81922361, 84831171, 159345038, 159345038, 159345038, 159345038, 84831171, 84831171, 84831171, 84831171, 66956454, 109307591, 106213980, 155628926, 170782899],[3567703, 3567703, 3567703, 3567703, 3567703, 3574606, 3574606, 4795812, 3308822, 3308822, 4874723, 4701754, 2414920, 2414920, 2414920, 2414920, 4701754, 4701754, 4701754, 4701754, 6008852, 3607156, 3714701, 2476792, 2225974]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 106964169, 103936882, 155130715, 169722927],[4417552, 4417552, 4417552, 4417552, 4417552, 4289728, 4289728, 5665238, 3921645, 3921645, 5425742, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6255901, 3688621, 3793860, 2485087, 2242129]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 108382314, 106092869, 155429745, 170618047],[3862973, 3862973, 3862973, 3862973, 3862973, 3825239, 3825239, 5110601, 3531051, 3531051, 5082485, 4723722, 2426473, 2426473, 2426473, 2426473, 4723722, 4723722, 4723722, 4723722, 6102046, 3639322, 3718911, 2480109, 2227965]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 104023342, 105946327, 155004626, 170266197],[4696094, 4696094, 4696094, 4696094, 4696094, 4515081, 4515081, 5938394, 4110257, 4110257, 5587822, 4750303, 2446869, 2446869, 2446869, 2446869, 4750303, 4750303, 4750303, 4750303, 6322627, 3790855, 3724005, 2487187, 2233084]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 106964169, 103936882, 156064044, 169722927],[3037838, 3037838, 3037838, 3037838, 3037838, 3795518, 3795518, 4216358, 3296755, 3296755, 4474612, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5805266, 3688621, 3793860, 2469548, 2242129]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 106964169, 103936882, 155465385, 169722927],[3801407, 3801407, 3801407, 3801407, 3801407, 3795518, 3795518, 5049338, 3487201, 3487201, 5042675, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6085370, 3688621, 3793860, 2479515, 2242129]⟩,
⟨48940,90810878829,15313313680,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 106077716, 103936882, 154933643, 169722927],[4868609, 4868609, 4868609, 4868609, 4868609, 4653882, 4653882, 6098500, 4222689, 4222689, 5679066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6360192, 3719438, 3793860, 2488369, 2242129]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 106964169, 103936882, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3795518, 3795518, 5076448, 3506606, 3506606, 5060292, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6092750, 3688621, 3793860, 2479778, 2242129]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 103936882, 106802258, 154985480, 170250351],[4742625, 4742625, 4742625, 4742625, 4742625, 4549300, 4549300, 5981579, 4138896, 4138896, 5612433, 4595049, 2458152, 2458152, 2458152, 2458152, 4595049, 4595049, 4595049, 4595049, 6332759, 3793860, 3694250, 2487506, 2233348]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 105211352, 103936882, 155225910, 169722927],[4221074, 4221074, 4221074, 4221074, 4221074, 4130147, 4130147, 5476928, 3781841, 3781841, 5310170, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6205523, 3749555, 3793860, 2483502, 2242129]⟩]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 96698869613297369 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 ![5000000000000,1490000000000,0,0] 96698869613297369 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 96698869613297369 ≤ 99045124144722734 := by decide +kernel
end p_31_31_15_0_0_v

namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879460,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![276186985808,1467200289,0,0],
![0,0,0,0],
![0,0,0,3845365],
![0,0,0,0],
![0,0,0,0],
![913401657245,25679100025,10430167196,609844626],
![0,59215206775,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498067,400730565407,0,1653838680],
![4093671169650,0,68950917094,0],
![0,0,0,150673836],
![40792185222082,715408594389,51444945122,0],
![16137207159945,186517227710,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985850279,104964021567,16729894635,541384201]
  | some i => match i.val with
    | 1 => ![440573480004,134605942994,15814427691,407624245]
    | 3 => ![440573480004,134605942994,15814427691,407624245]
    | 4 => ![440573480004,134605942994,15814427691,407624245]
    | 5 => ![1072010665272,101340485603,15784413554,555533334]
    | 7 => ![1106709860775,102527080703,16756846682,521735816]
    | 9 => ![1021328447218,101387299573,15808661586,555533334]
    | 10 => ![1173270631527,102979020243,18111114432,492793614]
    | 12 => ![961539028135,101344385883,20237895952,588925055]
    | 13 => ![1379364372663,101340485603,15784413554,555533334]
    | 15 => ![1108946291155,101340485603,15784413554,555533334]
    | 16 => ![1211913111083,101647443323,15965021189,549255779]
    | 17 => ![1198202944252,101340485603,15784413554,555533334]
    | 18 => ![1139776594887,102443024799,21291636149,504769819]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2862858,100334165,3946129,[64841801, 64841801, 64841801, 64841801, 64841801, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6209302, 6209302, 6209302, 6209302, 6209302, 5178846, 5178846, 5626214, 5178846, 5178846, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,134572865316,15809557427,135946601,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5178846, 5178846, 5626214, 5178846, 5178846, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,134572865316,15809557427,135946601,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 77312140, 77312140, 71357016, 77312140, 77312140, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 5178846, 5178846, 5626214, 5178846, 5178846, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,101315389719,14895264843,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 105096251, 105096251, 101191711, 105096251, 105096251, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 115463910, 112196064, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3753557, 3753557, 3909885, 3753557, 3753557, 3572442, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5686474, 3395109, 3506743, 2583114, 2356380]⟩,
⟨49888,102501700104,12490662049,0,0,0,0,[106388808, 106388808, 106388808, 106388808, 106388808, 112458462, 112458462, 103796121, 112458462, 112458462, 111998577, 97770105, 183649250, 183649250, 183649250, 183649250, 97770105, 97770105, 97770105, 97770105, 71140145, 116643765, 113342526, 149347966, 163941182],[3708623, 3708623, 3708623, 3708623, 3708623, 3497621, 3497621, 3799809, 3497621, 3497621, 3513608, 4054499, 2070604, 2070604, 2070604, 2070604, 4054499, 4054499, 4054499, 4054499, 5643475, 3362081, 3466888, 2581369, 2338395]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[98181052, 98181052, 98181052, 98181052, 98181052, 105515182, 105515183, 97387662, 105515183, 105515183, 107834235, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69810788, 115463910, 112196064, 149090125, 162860960],[4037130, 4037130, 4037130, 4037130, 4037130, 3738993, 3738993, 4070663, 3738993, 3738993, 3658375, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5749819, 3395109, 3506743, 2585662, 2356380]⟩,
⟨58946,102953531205,18105722451,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 117801668, 117801668, 108791990, 117801668, 117801668, 115244990, 102544656, 192149976, 192149976, 192149976, 192149976, 102544656, 102544656, 102544656, 102544656, 72176477, 117093137, 114907768, 149548971, 164107544],[3486187, 3486187, 3486187, 3486187, 3486187, 3329667, 3329667, 3625080, 3329667, 3329667, 3401237, 3852703, 1967952, 1967952, 1967952, 1967952, 3852703, 3852703, 3852703, 3852703, 5560993, 3349501, 3412475, 2578023, 2335625]⟩,
⟨51784,101319289063,13278923968,0,0,0,0,[92433427, 92433427, 92433427, 92433427, 92433427, 100653030, 100653030, 92900027, 100653030, 100653030, 104918082, 96060874, 174931743, 174931743, 174931743, 174931743, 96060874, 96060874, 96060874, 96060874, 68879883, 115467789, 117446963, 148909568, 163578342],[4298699, 4298699, 4298699, 4298699, 4298699, 3932652, 3932652, 4275136, 3932652, 3932652, 3759750, 4126739, 2175874, 2175874, 2175874, 2175874, 4126739, 4126739, 4126739, 4126739, 5834299, 3395000, 3339596, 2588668, 2344436]⟩,
⟨46746,101315389719,10688858393,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096251, 115184120, 105096251, 105096251, 125296919, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75385293, 115463910, 112196064, 150171349, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3402941, 3753557, 3753557, 3119847, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5312108, 3395109, 3506743, 2567660, 2356380]⟩,
⟨49416,101315389719,12570013049,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 105096252, 105096252, 103964007, 105096252, 105096252, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 115463910, 112196064, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3753557, 3753557, 3792917, 3753557, 3753557, 3509816, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5640703, 3395109, 3506743, 2581257, 2356380]⟩,
⟨48940,101622273787,13064424421,0,0,0,0,[116502109, 116502109, 116502109, 116502109, 116502109, 107843169, 107843169, 111692392, 107843169, 107843169, 117129727, 94922495, 178300362, 178300362, 178300362, 178300362, 94922495, 94922495, 94922495, 94922495, 72778131, 115683042, 112408994, 149665667, 163061587],[3366046, 3366046, 3366046, 3366046, 3366046, 3658064, 3658064, 3524252, 3658064, 3658064, 3348477, 4174853, 2135196, 2135196, 2135196, 2135196, 4174853, 4174853, 4174853, 4174853, 5513108, 3388975, 3499341, 2576080, 2353040]⟩,
⟨54848,101315389719,15445190180,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 110663331, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 115463910, 112196064, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3560026, 3753557, 3753557, 3367196, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5530098, 3395109, 3506743, 2576769, 2356380]⟩,
⟨50132,102417664369,12500463816,0,0,0,0,[109567546, 109567546, 109567546, 109567546, 109567546, 114962705, 114962705, 106278017, 114962705, 114962705, 113611362, 104020265, 189426199, 189426199, 189426199, 189426199, 104020265, 104020265, 104020265, 104020265, 71654984, 116560186, 118689283, 149447823, 164023829],[3598119, 3598119, 3598119, 3598119, 3598119, 3410565, 3410565, 3712474, 3410565, 3410565, 3457542, 3790962, 2000843, 2000843, 2000843, 2000843, 3790962, 3790962, 3790962, 3790962, 5602499, 3364420, 3304819, 2579707, 2337018]⟩,
⟨51867,104938056243,16724826858,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 107845611, 107845611, 99538585, 107845611, 107845611, 109231947, 97587160, 182124324, 182124324, 182124324, 182124324, 97587160, 97587160, 97587160, 97587160, 70256971, 116582043, 113282551, 149176666, 163799406],[3920697, 3920697, 3920697, 3920697, 3920697, 3657980, 3657980, 3979754, 3657980, 3657980, 3609786, 4062231, 2089018, 2089018, 2089018, 2089018, 4062231, 4062231, 4062231, 4062231, 5713767, 3363808, 3468973, 2584221, 2340755]⟩]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 101560695314033915 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 ![5000000000000,1490000000000,0,0] 101560695314033915 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 101560695314033915 ≤ 103935550854475750 := by decide +kernel
end p_31_31_16_0_0_v

namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![250894284197,0,0,422795706],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![211792316189,3079869907,0,0],
![0,0,0,0],
![0,0,0,2913309],
![0,0,0,0],
![0,0,0,0],
![960845922126,25281142854,10430167197,610776683],
![0,59613163946,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,400730565407,0,1645549145],
![4093671169650,0,68950917094,0],
![0,0,0,158963371],
![40792185222082,715131608868,51444945122,0],
![16137207159945,186794213230,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049888932365,99727815984,15784413553,570344366]
  | some i => match i.val with
    | 1 => ![440573480003,134605942994,15814427691,406453777]
    | 3 => ![440573480003,134605942994,15814427691,406453777]
    | 4 => ![440573480003,134605942994,15814427691,406453777]
    | 5 => ![1072010703616,99727815984,15784413553,560730276]
    | 7 => ![1152494784135,100993576775,16821724348,525751538]
    | 9 => ![1085723188423,101387299573,15808661586,555533334]
    | 10 => ![1173270569127,103808533595,17927535957,516744640]
    | 12 => ![1015525519399,99727815984,19443811208,588188377]
    | 13 => ![1379364411007,99727815984,15784413553,555533334]
    | 15 => ![1108946329500,99727815984,15784413553,555533334]
    | 16 => ![1211913149427,100034773705,15965021188,549255779]
    | 17 => ![1198202982596,99727815984,15809191158,555533334]
    | 18 => ![1162772850279,100471594086,18569532216,521288145]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2862858,100334165,3946129,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6052884, 6052884, 6052884, 6052884, 6052884, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,134572865316,15809557427,135946600,2862858,100334165,3946129,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463910, 112196064, 148042798, 162860960],[6052884, 6052884, 6052884, 6052884, 6052884, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,134572865316,15809557427,135946600,2862858,100334165,3946129,[66471257, 66471257, 66471257, 66471257, 66471257, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 115463911, 112196064, 148042798, 162860960],[6052884, 6052884, 6052884, 6052884, 6052884, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,99703107048,15252924519,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 96358436, 104400062, 104400062, 109479449, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70335979, 115463910, 112196064, 149191991, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4114163, 3777759, 3777759, 3601182, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5707478, 3395109, 3506743, 2583966, 2356380]⟩,
⟨49888,100968564129,12822813103,0,0,0,0,[110790143, 110790143, 110790143, 110790143, 110790143, 110945094, 110945094, 102399323, 110945094, 110945094, 113404935, 98003421, 184087507, 184087507, 184087507, 184087507, 98003421, 98003421, 98003421, 98003421, 71589088, 116722481, 113419014, 149435042, 164013251],[3555618, 3555618, 3555618, 3555618, 3555618, 3550231, 3550231, 3858845, 3550231, 3550231, 3464719, 4044638, 2065312, 2065312, 2065312, 2065312, 4044638, 4044638, 4044638, 4044638, 5607744, 3359877, 3464229, 2579919, 2337195]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[104371361, 104371361, 104371361, 104371361, 104371361, 105515182, 105515182, 97387662, 105515182, 105515182, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 115463910, 112196064, 149233401, 162860960],[3778756, 3778756, 3778756, 3778756, 3778756, 3738993, 3738993, 4070663, 3738993, 3738993, 3577932, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5690486, 3395109, 3506743, 2583277, 2356380]⟩,
⟨58946,103782845521,17922188024,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 112634626, 112634626, 103958716, 112634626, 112634626, 114418259, 101884460, 190771552, 190771552, 190771552, 190771552, 101884460, 101884460, 101884460, 101884460, 71912565, 118031860, 114691336, 149497783, 164065178],[3486187, 3486187, 3486187, 3486187, 3486187, 3491497, 3491497, 3793101, 3491497, 3491497, 3429492, 3880606, 1984597, 1984597, 1984597, 1984597, 3880606, 3880606, 3880606, 3880606, 5581998, 3323223, 3419999, 2578875, 2336330]⟩,
⟨51784,99703107048,13639528604,0,0,0,0,[97623187, 97623187, 97623187, 97623187, 97623187, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 115463911, 116510767, 149021412, 163670910],[4060708, 4060708, 4060708, 4060708, 4060708, 3968425, 3968425, 4314586, 3968425, 3968425, 3696955, 4130323, 2139504, 2139504, 2139504, 2139504, 4130323, 4130323, 4130323, 4130323, 5781969, 3395109, 3365804, 2586806, 2342895]⟩,
⟨46746,99703107048,11036450797,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 105096251, 105096251, 115184121, 105096251, 105096251, 124470188, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 75121380, 115463911, 112196064, 150120161, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3402941, 3753557, 3753557, 3142990, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5330361, 3395109, 3506743, 2568512, 2356380]⟩,
⟨49416,99703107048,12917297286,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 105096251, 105096251, 99130733, 105096251, 105096251, 111280941, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70911059, 115463910, 112196064, 149303532, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3753557, 3753557, 3996992, 3753557, 3753557, 3538556, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5661708, 3395109, 3506743, 2582109, 2356380]⟩,
⟨48940,100009991116,13399796979,0,0,0,0,[116502109, 116502109, 116502109, 116502109, 116502109, 107843169, 107843169, 106859117, 107843169, 107843169, 116302996, 94922495, 178300362, 178300362, 178300362, 178300362, 94922495, 94922495, 94922495, 94922495, 72514218, 115683042, 112408994, 149614479, 163061587],[3366046, 3366046, 3366046, 3366046, 3366046, 3658064, 3658064, 3692273, 3658064, 3658064, 3371620, 4174853, 2135196, 2135196, 2135196, 2135196, 4174853, 4174853, 4174853, 4174853, 5534113, 3388975, 3499341, 2576932, 2353040]⟩,
⟨54848,99703107048,15804371658,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 105830057, 105096252, 105096252, 115634293, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72300752, 115463910, 112196064, 149573076, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3728047, 3753557, 3753557, 3390339, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5551102, 3395109, 3506743, 2577621, 2356380]⟩,
⟨50132,100446706686,12930346263,0,0,0,0,[111778182, 111778182, 111778182, 111778182, 111778182, 111752207, 111752207, 103170765, 111752207, 111752207, 113906233, 104290244, 189917844, 189917844, 189917844, 189917844, 104290244, 104290244, 104290244, 104290244, 71749114, 116203463, 115480025, 149466081, 164038940],[3521270, 3521270, 3521270, 3521270, 3521270, 3522173, 3522173, 3826240, 3522173, 3522173, 3447292, 3781576, 1994906, 1994906, 1994906, 1994906, 3781576, 3781576, 3781576, 3781576, 5595007, 3374406, 3394658, 2579403, 2336767]⟩,
⟨45067,99703107048,12771666354,0,0,0,0,[100926588, 100926588, 100926588, 100926588, 100926588, 102601107, 102601107, 94698049, 102601107, 102601107, 108400497, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 69991552, 115463910, 112196064, 149125186, 162860960],[3921090, 3921090, 3921090, 3921090, 3921090, 3850317, 3850317, 4184339, 3850317, 3850317, 3638690, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5734891, 3395109, 3506743, 2585078, 2356380]⟩]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 100821625448701749 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 ![5000000000000,1490000000000,0,0] 100821625448701749 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 100821625448701749 ≤ 103167879980127114 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136670244650,0,0,0],
![0,0,0,0],
![77678993246,22926359887,0,146720664],
![0,0,0,0],
![0,0,0,609531016],
![1116447920441,75671230776,5792551251,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,260390326022,0,277591104],
![4093671169650,139731402283,71759674038,1378149334],
![40792185222082,0,0,0],
![0,901925822097,28265619994,0],
![16137207159945,0,23179325130,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750628086060,91062755827,17613272554,618430027]
  | some i => match i.val with
    | 1 => ![440573480003,126502247276,17643286692,406961275]
    | 3 => ![440573480003,126502247276,17643286692,406961275]
    | 4 => ![440573480003,126502247276,17643286692,406961275]
    | 5 => ![757225708550,91062755827,17613272554,614019309]
    | 7 => ![929594060882,93669188486,18645763592,525858775]
    | 9 => ![729822263001,92712029040,17637520587,634883287]
    | 10 => ![828843086450,96845061257,19468612578,566138700]
    | 12 => ![688069308850,89758480415,19317342260,668235838]
    | 13 => ![1038884318837,91518490465,17613272554,561743722]
    | 15 => ![840644704205,91518490465,17613272554,561743722]
    | 16 => ![664563948443,91062755827,17613272554,688778341]
    | 17 => ![835421972730,91518490465,17638050159,561743722]
    | 18 => ![681729387634,89713239130,20481329406,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411047, 115463910, 112196064, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 115463910, 112196064, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68872021, 115463910, 112196064, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 4148755, 4148755, 5501536, 3797856, 3797856, 3882475, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5835013, 3395109, 3506743, 2588694, 2356380]⟩,
⟨49888,93645933271,14409247442,0,0,0,0,[114737112, 114737112, 114737112, 114737112, 114737112, 113962803, 113962803, 85860992, 122265171, 122265171, 110247266, 87885073, 165081420, 165081420, 165081420, 165081420, 87885073, 87885073, 87885073, 87885073, 71555742, 116716634, 113413333, 149428574, 164007897],[3418408, 3418408, 3418408, 3418408, 3418408, 3445325, 3445325, 4640517, 3204717, 3204717, 3574490, 4528384, 2319410, 2319410, 2319410, 2319410, 4528384, 4528384, 4528384, 4528384, 5610398, 3360041, 3464427, 2580027, 2337284]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68445357, 115463910, 112196064, 148825288, 162860960],[4417552, 4417552, 4417552, 4417552, 4417552, 4289728, 4289728, 5665238, 3921645, 3921645, 3938964, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5873733, 3395109, 3506743, 2590072, 2356380]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 117682694, 114352051, 149124318, 163756080],[3862973, 3862973, 3862973, 3862973, 3862973, 3825239, 3825239, 5110601, 3531051, 3531051, 3745317, 4383785, 2229873, 2229873, 2229873, 2229873, 4383785, 4383785, 4383785, 4383785, 5735247, 3332997, 3431794, 2585093, 2341476]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 115508895, 114205509, 148699199, 163404230],[4696094, 4696094, 4696094, 4696094, 4696094, 4515081, 4515081, 5938394, 4110257, 4110257, 4025035, 4413776, 2243837, 2243837, 2243837, 2243837, 4413776, 4413776, 4413776, 4413776, 5932728, 3393850, 3436888, 2592171, 2347335]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 115463910, 112196064, 149758617, 162860960],[3037838, 3037838, 3037838, 3037838, 3037838, 3795518, 3795518, 4216358, 3296755, 3296755, 3391923, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5474967, 3395109, 3506743, 2574532, 2356380]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70170826, 115463910, 112196064, 149159958, 162860960],[3801407, 3801407, 3801407, 3801407, 3801407, 3795518, 3795518, 5049338, 3487201, 3487201, 3725307, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5720623, 3395109, 3506743, 2584500, 2356380]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 115463910, 112196064, 148628216, 162860960],[4868609, 4868609, 4868609, 4868609, 4868609, 4653882, 4653882, 6098500, 4222689, 4222689, 4073489, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5965940, 3395109, 3506743, 2593353, 2356380]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70089513, 115463910, 112196064, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3795518, 3795518, 5076448, 3506606, 3506606, 3734162, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5727095, 3395109, 3506743, 2584762, 2356380]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 115463910, 115577806, 148680053, 163388384],[4742625, 4742625, 4742625, 4742625, 4742625, 4549300, 4549300, 5981579, 4138896, 4138896, 4038104, 4428073, 2145063, 2145063, 2145063, 2145063, 4428073, 4428073, 4428073, 4428073, 5941686, 3395109, 3391921, 2592490, 2347599]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68769300, 115463910, 112196064, 148888119, 162860960],[4287871, 4287871, 4287871, 4287871, 4287871, 4178558, 4178558, 5540948, 3827658, 3827658, 3896075, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5844335, 3395109, 3506743, 2589026, 2356380]⟩]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 96798597914314108 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 ![5000000000000,1490000000000,0,0] 96798597914314108 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 96798597914314108 ≤ 99144852445739473 := by decide +kernel
end p_31_31_23_0_0_v

namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3576906184,0,0],
![526378219231,0,0,0],
![0,0,0,0],
![0,674395214,0,3374547],
![0,0,0,0],
![0,0,0,0],
![305797636202,60661127360,9079689365,143360495],
![0,0,0,549247442],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,306809966281,0,472042223],
![3491344688470,111585376670,60721562263,1613272369],
![0,0,0,0],
![41655117377370,722338276548,38051437775,0],
![16137207159945,185759393246,23371001468,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780503487635,99094099178,15386752095,563777682]
  | some i => match i.val with
    | 1 => ![440573480002,136367985582,15416766235,406961275]
    | 3 => ![440573480002,136367985582,15416766235,406961275]
    | 4 => ![440573480002,136367985582,15416766235,406961275]
    | 5 => ![757225708549,99035822680,15411116275,582451178]
    | 7 => ![863148517777,100113727546,16727733317,514877787]
    | 9 => ![728326506084,103273623625,15411000129,606485133]
    | 10 => ![828843086449,107729855594,17059713501,529230380]
    | 12 => ![667991291281,99261237333,15887546121,663556861]
    | 13 => ![961874196181,99101224461,15386752095,561498053]
    | 15 => ![777456342376,99087302581,15386752095,565955580]
    | 16 => ![657436833965,100181248687,15386752095,674169509]
    | 17 => ![835421972729,101512826390,15411529701,561498053]
    | 18 => ![658320976309,100104155497,15863365807,673280440]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,136334485115,15411991386,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 4924572, 4924572, 5349933, 4924572, 4924572, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,136334485115,15411991386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 4924572, 4924572, 5349933, 4924572, 4924572, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,136334485115,15411991386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 81084053, 81084053, 74838390, 81084053, 81084053, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 4924572, 4924572, 5349933, 4924572, 4924572, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,99011279782,15406395570,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 96343500, 103936882, 103936882, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 103358207, 100432974, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 3935458, 3935458, 4114794, 3793860, 3793860, 5164421, 4523276, 3009852, 3009852, 3009852, 3009852, 4523276, 4523276, 4523276, 4523276, 6212106, 3818318, 3941953, 2588694, 2356380]⟩,
⟨49888,100088926013,13013385062,0,0,0,0,[106535897, 106535897, 106535897, 106535897, 106535897, 112997616, 112997616, 104293745, 112997616, 112997616, 82686943, 92809921, 137865377, 137865377, 137865377, 137865377, 92809921, 92809921, 92809921, 92809921, 66463656, 104985620, 102014329, 149227916, 163841823],[3703510, 3703510, 3703510, 3703510, 3703510, 3478878, 3478878, 3781454, 3478878, 3478878, 4829258, 4279687, 2820730, 2820730, 2820730, 2820730, 4279687, 4279687, 4279687, 4279687, 6053573, 3757403, 3875117, 2583368, 2340049]⟩,
⟨53272,103248063899,15406269674,0,0,0,0,[89895233, 89895233, 89895233, 89895233, 89895233, 102033781, 102033781, 94174423, 102033781, 102033781, 76111210, 87986220, 126901543, 126901543, 126901543, 126901543, 87986220, 87986220, 87986220, 87986220, 64364526, 103358207, 100432974, 148820771, 162860960],[4426874, 4426874, 4426874, 4426874, 4426874, 3874295, 3874295, 4210781, 3874295, 3874295, 5261903, 4523276, 3074928, 3074928, 3074928, 3074928, 4523276, 4523276, 4523276, 4523276, 6258291, 3818318, 3941953, 2590147, 2356380]⟩,
⟨58946,107703226629,17054573796,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 110207858, 110207858, 101718874, 110207858, 110207858, 81013741, 93906877, 135075619, 135075619, 135075619, 135075619, 93906877, 93906877, 93906877, 93906877, 65929531, 105355710, 102373944, 149124318, 163756080],[3862973, 3862973, 3862973, 3862973, 3862973, 3575860, 3575860, 3887604, 3575860, 3575860, 4928753, 4224292, 2881982, 2881982, 2881982, 2881982, 4224292, 4224292, 4224292, 4224292, 6102046, 3744537, 3859918, 2585093, 2341476]⟩,
⟨51784,98943763669,13808954288,0,0,0,0,[82448217, 82448217, 82448217, 82448217, 82448217, 97127255, 97127256, 89645832, 97127255, 97127255, 73168443, 88097870, 121995017, 121995017, 121995017, 121995017, 88097870, 88097870, 88097870, 88097870, 63425125, 103966220, 101023780, 148638566, 163354047],[4843454, 4843454, 4843454, 4843454, 4843454, 4081669, 4081669, 4439468, 4081669, 4081669, 5482043, 4517638, 3212279, 3212279, 3212279, 3212279, 4517638, 4517638, 4517638, 4517638, 6354714, 3792840, 3916982, 2593181, 2348170]⟩,
⟨46746,99076665870,11171505399,0,0,0,0,[112282179, 112282179, 112282179, 112282179, 112282179, 103936882, 103936882, 111703805, 103936882, 103936882, 87502144, 87986220, 145893846, 145893846, 145893846, 145893846, 87986220, 87986220, 87986220, 87986220, 68000783, 103358207, 100432974, 149526056, 162860960],[3503749, 3503749, 3503749, 3503749, 3503749, 3793860, 3793860, 3523856, 3793860, 3793860, 4547721, 4523276, 2644458, 2644458, 2644458, 2644458, 4523276, 4523276, 4523276, 4523276, 5914078, 3818318, 3941953, 2578404, 2356380]⟩,
⟨49416,99062747331,13055230193,0,0,0,0,[95959160, 95959160, 95959160, 95959160, 95959160, 103223725, 103223725, 97861946, 103936882, 103936882, 78507434, 87986221, 130896810, 130896810, 130896810, 130896810, 87986221, 87986221, 87986221, 87986221, 65129458, 103358207, 100432974, 148969137, 162860960],[4131038, 4131038, 4131038, 4131038, 4131038, 3824002, 3824002, 4050617, 3793860, 3793860, 5096178, 4523276, 2973731, 2973731, 2973731, 2973731, 4523276, 4523276, 4523276, 4523276, 6179775, 3818318, 3941953, 2587677, 2356380]⟩,
⟨48940,98940526225,13622257459,0,0,0,0,[81145504, 81145504, 81145504, 81145504, 81145504, 96268953, 96268953, 88853641, 96268953, 96268953, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 103358206, 100432974, 148606693, 162860960],[4920918, 4920918, 4920918, 4920918, 4920918, 4117945, 4117945, 4479472, 4117945, 4117945, 5523014, 4523276, 3236306, 3236306, 3236306, 3236306, 4523276, 4523276, 4523276, 4523276, 6371582, 3818318, 3941953, 2593711, 2356380]⟩,
⟨54848,101487689154,15406805617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 102212692, 103936882, 103936882, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 103358207, 100432974, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3793860, 3793860, 3866733, 3793860, 3793860, 4909671, 4523276, 2870235, 2870235, 2870235, 2870235, 4523276, 4523276, 4523276, 4523276, 6092750, 3818318, 3941953, 2584762, 2356380]⟩,
⟨50132,98928415685,13261498300,0,0,0,0,[81254640, 81254640, 81254640, 81254640, 81254640, 96340857, 96340858, 88920008, 96340857, 96340857, 72696788, 87986220, 121208619, 121208619, 121208619, 121208619, 87986220, 87986220, 87986220, 87986220, 63274561, 103936882, 100995272, 148609363, 163329877],[4914428, 4914428, 4914428, 4914428, 4914428, 4114906, 4114906, 4476121, 4114906, 4114906, 5519582, 4523276, 3234293, 3234293, 3234293, 3234293, 4523276, 4523276, 4523276, 4523276, 6370169, 3793860, 3918187, 2593667, 2348573]⟩,
⟨45067,99069542297,12892570579,0,0,0,0,[96335274, 96335274, 96335274, 96335274, 96335274, 103571885, 103571885, 98090664, 103936882, 103936882, 78656059, 87986220, 131144615, 131144615, 131144615, 131144615, 87986220, 87986220, 87986220, 87986220, 65176902, 103358207, 100432974, 148978339, 162860960],[4115142, 4115142, 4115142, 4115142, 4115142, 3809287, 3809287, 4040950, 3793860, 3793860, 5085899, 4523276, 2968290, 2968290, 2968290, 2968290, 4523276, 4523276, 4523276, 4523276, 6174906, 3818318, 3941953, 2587523, 2356380]⟩]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 96239014273703135 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 ![5000000000000,1490000000000,0,0] 96239014273703135 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 96239014273703135 ≤ 98585268805128500 := by decide +kernel
end p_31_31_27_0_0_v

namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145769453545,0,0,0],
![0,0,0,0],
![68579784350,21606302247,0,867213697],
![0,0,0,0],
![0,0,0,0],
![570499373469,51137712823,0,0],
![0,0,4045668703,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,417999130926,63530319207,278062718],
![3491344688470,0,0,1636020661],
![41655117377370,0,0,0],
![0,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749612481353,100185315199,17635934469,613025694]
  | some i => match i.val with
    | 1 => ![440573480002,126507815904,17642029953,406961275]
    | 3 => ![440573480002,126507815904,17642029953,406961275]
    | 4 => ![440573480002,126507815904,17642029953,406961275]
    | 5 => ![757225708549,91524131681,17612015814,607935789]
    | 7 => ![887469553425,92913986269,19555415541,528072540]
    | 9 => ![720722881932,92717990438,17636263847,634883287]
    | 10 => ![828843086449,98646756915,19069881755,560310690]
    | 12 => ![678969925521,91524131681,19120727909,668235838]
    | 13 => ![1032414847315,91524131681,17612015814,561498053]
    | 15 => ![835512373800,91524131681,17612015814,561498053]
    | 16 => ![655464567375,92492783774,17612015814,688778283]
    | 17 => ![835421972729,91524131681,17636793419,561498053]
    | 18 => ![672630004305,91524131681,19892639764,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126476681310,17636721169,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418412, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6105683, 6105683, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,126476681310,17636721169,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 65889449, 65889449, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6105683, 6105683, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,126476681310,17636721169,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 65889449, 65889449, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6105683, 6105683, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,91501391156,17072346823,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 96512506, 96512506, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 103358207, 100432974, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 4107651, 4107651, 5501536, 3797856, 3797856, 5324066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6212106, 3818318, 3941953, 2588694, 2356380]⟩,
⟨49888,92890912259,14572821338,0,0,0,0,[109537769, 109537769, 109537769, 109537769, 109537769, 110433014, 110433014, 82699230, 117762854, 117762854, 81564847, 84875357, 159428035, 159428035, 159428035, 159428035, 84875357, 84875357, 84875357, 84875357, 66842327, 105716535, 102724558, 149301363, 163902611],[3599154, 3599154, 3599154, 3599154, 3599154, 3568033, 3568033, 4828527, 3330753, 3330753, 4895982, 4699127, 2413538, 2413538, 2413538, 2413538, 4699127, 4699127, 4699127, 4699127, 6019209, 3731993, 3845099, 2582145, 2339037]⟩,
⟨53272,92694963456,17630999457,0,0,0,0,[88956738, 88956738, 88956738, 88956738, 88956738, 92611081, 92611081, 70183738, 99940922, 99940922, 73432036, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64246140, 103358207, 100432974, 148797809, 162860960],[4474266, 4474266, 4474266, 4474266, 4474266, 4289728, 4289728, 5719595, 3962749, 3962749, 5461064, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6270442, 3818318, 3941953, 2590529, 2356380]⟩,
⟨58946,98622307371,19064259725,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104166983, 104166983, 78298896, 111496824, 111496824, 78705424, 83032320, 155966114, 155966114, 155966114, 155966114, 83032320, 83032320, 83032320, 83032320, 65929531, 105094734, 102120355, 149124318, 163756080],[3862973, 3862973, 3862973, 3862973, 3862973, 3785861, 3785861, 5110601, 3531051, 3531051, 5082485, 4808721, 2471178, 2471178, 2471178, 2471178, 4808721, 4808721, 4808721, 4808721, 6102046, 3753609, 3870636, 2585093, 2341476]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[83803278, 83803278, 83803278, 83803278, 83803278, 88148495, 88148496, 67049877, 95478336, 95478336, 71395592, 83312175, 156453586, 156453586, 156453586, 156453586, 83312175, 83312175, 83312175, 83312175, 63596058, 103949432, 102212100, 148671720, 163381487],[4762877, 4762877, 4762877, 4762877, 4762877, 4515081, 4515081, 6000373, 4151360, 4151360, 5623144, 4792080, 2463062, 2463062, 2463062, 2463062, 4792080, 4792080, 4792080, 4792080, 6337169, 3793424, 3866758, 2592629, 2347713]⟩,
⟨46746,91501391156,12804660674,0,0,0,0,[127427973, 127427973, 127427973, 127427973, 127427973, 103936882, 103936882, 93578407, 118968840, 118968840, 88634349, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 69099080, 103358207, 100432974, 149739080, 162860960],[3060191, 3060191, 3060191, 3060191, 3060191, 3793860, 3793860, 4240879, 3296993, 3296993, 4490546, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5814407, 3818318, 3941953, 2574857, 2356380]⟩,
⟨49416,91501391156,14683939510,0,0,0,0,[103124881, 103124881, 103124881, 103124881, 103124881, 103936882, 103936882, 78799500, 112209679, 112209679, 79030727, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 66033375, 103358207, 100432974, 149144459, 162860960],[3828179, 3828179, 3828179, 3828179, 3828179, 3793860, 3793860, 5075979, 3506270, 3506270, 5059987, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6092622, 3818318, 3941953, 2584758, 2356380]⟩,
⟨48940,92427107941,14977120219,0,0,0,0,[80902094, 80902094, 80902094, 80902094, 80902094, 85636245, 85636245, 65285644, 92966086, 92966086, 70249159, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63230089, 103358207, 100432974, 148600737, 162860960],[4935392, 4935392, 4935392, 4935392, 4935392, 4653882, 4653882, 6163744, 4271801, 4271801, 5714388, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6374733, 3818318, 3941953, 2593810, 2356380]⟩,
⟨54848,91501391156,17631535400,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 78792714, 112200015, 112200015, 79026316, 77885203, 146297880, 146297880, 146297880, 146297880, 77885202, 77885203, 77885203, 77885203, 66031967, 103358206, 100432974, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3793860, 3793860, 5076448, 3506606, 3506606, 5060292, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6092750, 3818318, 3941953, 2584762, 2356380]⟩,
⟨50132,91501391156,14881394813,0,0,0,0,[83020754, 83020754, 83020754, 83020754, 83020754, 87470877, 87470877, 66574018, 94800718, 94800718, 71086370, 86088172, 155775968, 155775968, 155775968, 155775968, 86088172, 86088172, 86088172, 86088172, 63497347, 103949432, 103122155, 148652574, 163365641],[4809408, 4809408, 4809408, 4809408, 4809408, 4549300, 4549300, 6043558, 4180000, 4180000, 5647755, 4627008, 2474344, 2474344, 2474344, 2474344, 4627008, 4627008, 4627008, 4627008, 6347301, 3793424, 3828295, 2592947, 2347977]⟩,
⟨51867,100160496489,17630649295,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 95698805, 95698805, 72352099, 103028646, 103028646, 74841080, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64695940, 103358207, 100432974, 148885052, 162860960],[4294202, 4294202, 4294202, 4294202, 4294202, 4142042, 4142042, 5547016, 3832247, 3832247, 5349747, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6224273, 3818318, 3941953, 2589077, 2356380]⟩]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 95848079881868334 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 ![5000000000000,1490000000000,0,0] 95848079881868334 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 95848079881868334 ≤ 98222935422310169 := by decide +kernel
end p_31_31_30_0_0_v

namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136670244650,0,0,0],
![0,0,0,0],
![77678993246,22926359887,0,146720664],
![0,0,0,0],
![0,0,0,0],
![570499373469,37493131292,0,720247610],
![0,13597450895,4044411962,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,418530529201,0,266475066],
![3491344688470,0,63530319207,1454607204],
![41655117377370,0,0,193001109],
![0,722160746215,61422439242,0],
![16137207159945,185936923579,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761345083362,90380119697,17613272555,611265256]
  | some i => match i.val with
    | 1 => ![440573480002,126502247276,17643286692,406961275]
    | 3 => ![440573480002,126502247276,17643286692,406961275]
    | 4 => ![440573480002,126502247276,17643286692,406961275]
    | 5 => ![757225708549,90251204677,17613272555,616873730]
    | 7 => ![933127980144,93750000384,18554460986,521973757]
    | 9 => ![729822263000,92712029040,17637520587,634883287]
    | 10 => ![828843086449,96845061257,19468612578,566138700]
    | 12 => ![688069308849,89758480415,19317342036,668235838]
    | 13 => ![1038884318836,91518490465,17613272555,561743476]
    | 15 => ![840644704204,91518490465,17613272555,561743476]
    | 16 => ![664563948442,90639178087,17613272555,688778341]
    | 17 => ![835421972729,91518490465,17638050159,561743476]
    | 18 => ![681729387633,89713239130,20043346571,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358206, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 103358207, 100432974, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 103358207, 100432974, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 4168042, 4168042, 5501536, 3797856, 3797856, 5324066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6212106, 3818318, 3941953, 2588694, 2356380]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 83791786, 81269961, 152655738, 152655738, 152655738, 152655738, 81269961, 81269961, 81269961, 81269961, 67553218, 104500152, 101542600, 149439246, 163906474],[3403244, 3403244, 3403244, 3403244, 3403244, 3432195, 3432195, 4624745, 3194143, 3194143, 4763560, 4913517, 2526295, 2526295, 2526295, 2526295, 4913517, 4913517, 4913517, 4913517, 5954695, 3774279, 3895054, 2579849, 2338972]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 103358207, 100432974, 148825288, 162860960],[4417552, 4417552, 4417552, 4417552, 4417552, 4289728, 4289728, 5665238, 3921645, 3921645, 5425742, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6255901, 3818318, 3941953, 2590072, 2356380]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 105576990, 102588962, 149124318, 163756080],[3862973, 3862973, 3862973, 3862973, 3862973, 3825239, 3825239, 5110601, 3531051, 3531051, 5082485, 4723722, 2426473, 2426473, 2426473, 2426473, 4723722, 4723722, 4723722, 4723722, 6102046, 3736845, 3850830, 2585093, 2341476]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 104023342, 102442419, 148699199, 163404230],[4696094, 4696094, 4696094, 4696094, 4696094, 4515081, 4515081, 5938394, 4110257, 4110257, 5587822, 4750303, 2446869, 2446869, 2446869, 2446869, 4750303, 4750303, 4750303, 4750303, 6322627, 3790855, 3857024, 2592171, 2347335]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 103358207, 100432974, 149758617, 162860960],[3037838, 3037838, 3037838, 3037838, 3037838, 3795518, 3795518, 4216358, 3296755, 3296755, 4474612, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5805266, 3818318, 3941953, 2574532, 2356380]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 103358207, 100432974, 149159958, 162860960],[3801407, 3801407, 3801407, 3801407, 3801407, 3795518, 3795518, 5049338, 3487201, 3487201, 5042675, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6085370, 3818318, 3941953, 2584500, 2356380]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 103358207, 100432974, 148628216, 162860960],[4868609, 4868609, 4868609, 4868609, 4868609, 4653882, 4653882, 6098500, 4222689, 4222689, 5679066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6360192, 3818318, 3941953, 2593353, 2356380]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 103358207, 100432974, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3795518, 3795518, 5076448, 3506606, 3506606, 5060292, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6092750, 3818318, 3941953, 2584762, 2356380]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 103936882, 103298351, 148680053, 163388384],[4742625, 4742625, 4742625, 4742625, 4742625, 4549300, 4549300, 5981579, 4138896, 4138896, 5612433, 4595049, 2458152, 2458152, 2458152, 2458152, 4595049, 4595049, 4595049, 4595049, 6332759, 3793860, 3820848, 2592490, 2347599]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 103358206, 100432974, 148920483, 162860960],[4221074, 4221074, 4221074, 4221074, 4221074, 4130147, 4130147, 5476928, 3781841, 3781841, 5310170, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6205523, 3818318, 3941953, 2588487, 2356380]⟩]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 94610781470388188 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 ![5000000000000,1490000000000,0,0] 94610781470388188 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 94610781470388188 ≤ 96957036001813553 := by decide +kernel
end p_31_31_31_0_0_v

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136670244650,0,0,0],
![0,0,0,0],
![77678993246,22926359887,0,146720664],
![0,0,0,0],
![0,0,0,0],
![1116447920441,18243574725,5792551251,0],
![0,57427656053,0,609531016],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,260390326022,71759674038,1485961408],
![4093671169650,139731402283,0,0],
![42880160894602,0,0,169779031],
![0,700153444566,33462538843,0],
![16794677047302,201772377533,24159658790,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750628070080,91062755827,17613272529,618430027]
  | some i => match i.val with
    | 1 => ![440573468958,126502247276,17643286692,406961275]
    | 3 => ![440573468958,126502247276,17643286692,406961275]
    | 4 => ![440573468958,126502247276,17643286692,406961275]
    | 5 => ![757225692569,91062755827,17613272529,614019309]
    | 7 => ![933127964165,93750000384,18554460960,529032078]
    | 9 => ![729822247020,92712029040,17637520587,634883287]
    | 10 => ![828843075406,96845061257,19468612578,566138700]
    | 12 => ![688069297806,89758480415,19317358398,668235838]
    | 13 => ![1038884302856,91518490465,17613272529,561743722]
    | 15 => ![840644688224,91518490465,17613272529,561743722]
    | 16 => ![664563932463,91062755827,17613272529,688778341]
    | 17 => ![835421956749,91518490465,17638050159,561743722]
    | 18 => ![681729376590,89713239130,20481345544,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411047, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68872021, 115463910, 112196064, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 4148755, 4148755, 5501536, 3797856, 3797856, 3882475, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5835013, 3395109, 3506743, 2483710, 2242129]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 110419630, 87556723, 164464656, 164464656, 164464656, 164464656, 87556723, 87556723, 87556723, 87556723, 71610764, 116605856, 113305690, 155744673, 170768441],[3403244, 3403244, 3403244, 3403244, 3403244, 3432195, 3432195, 4624745, 3194143, 3194143, 3568498, 4544965, 2329679, 2329679, 2329679, 2329679, 4544965, 4544965, 4544965, 4544965, 5606018, 3363142, 3468169, 2474865, 2226149]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68445357, 115463910, 112196064, 155130715, 169722927],[4417552, 4417552, 4417552, 4417552, 4417552, 4289728, 4289728, 5665238, 3921645, 3921645, 3938964, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5873733, 3395109, 3506743, 2485087, 2242129]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 117682694, 114352051, 155429745, 170618047],[3862973, 3862973, 3862973, 3862973, 3862973, 3825239, 3825239, 5110601, 3531051, 3531051, 3745317, 4383785, 2229873, 2229873, 2229873, 2229873, 4383785, 4383785, 4383785, 4383785, 5735247, 3332997, 3431794, 2480109, 2227965]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 115508895, 114205509, 155004626, 170266197],[4696094, 4696094, 4696094, 4696094, 4696094, 4515081, 4515081, 5938394, 4110257, 4110257, 4025035, 4413776, 2243837, 2243837, 2243837, 2243837, 4413776, 4413776, 4413776, 4413776, 5932728, 3393850, 3436888, 2487187, 2233084]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 115463910, 112196064, 156064044, 169722927],[3037838, 3037838, 3037838, 3037838, 3037838, 3795518, 3795518, 4216358, 3296755, 3296755, 3391923, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5474967, 3395109, 3506743, 2469548, 2242129]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70170826, 115463910, 112196064, 155465385, 169722927],[3801407, 3801407, 3801407, 3801407, 3801407, 3795518, 3795518, 5049338, 3487201, 3487201, 3725307, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5720623, 3395109, 3506743, 2479515, 2242129]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 115463910, 112196064, 154933643, 169722927],[4868609, 4868609, 4868609, 4868609, 4868609, 4653882, 4653882, 6098500, 4222689, 4222689, 4073489, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5965940, 3395109, 3506743, 2488369, 2242129]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 115463910, 112196064, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3795518, 3795518, 5076448, 3506606, 3506606, 3734162, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5727095, 3395109, 3506743, 2479778, 2242129]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 115463910, 115577806, 154985480, 170250351],[4742625, 4742625, 4742625, 4742625, 4742625, 4549300, 4549300, 5981579, 4138896, 4138896, 4038104, 4428073, 2145063, 2145063, 2145063, 2145063, 4428073, 4428073, 4428073, 4428073, 5941686, 3395109, 3391921, 2487506, 2233348]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68769300, 115463910, 112196064, 155193546, 169722927],[4287871, 4287871, 4287871, 4287871, 4287871, 4178558, 4178558, 5540948, 3827658, 3827658, 3896075, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5844335, 3395109, 3506743, 2484041, 2242129]⟩]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 98841970658689218 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 ![5000000000000,1490000000000,0,0] 98841970658689218 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 98841970658689218 ≤ 101188225190114583 := by decide +kernel
end p_31_31_7_0_0_v

namespace p_31_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663777897562,15839028993,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1127036503650,14512008518,4438265192,0],
![0,79046719002,7600353006,545421431],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,426548330080,0,466352362],
![6101699898751,0,76056596084,1000737525],
![0,0,0,159057570],
![42442277363392,641967279003,53087202272,0],
![17341332898281,215907635101,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985705127,101883223943,17314011999,537138548]
  | some i => match i.val with
    | 1 => ![440573235201,130360133085,16772630953,407624245]
    | 3 => ![440573235201,130360133085,16772630953,407624245]
    | 4 => ![440573235201,130360133085,16772630953,407624245]
    | 5 => ![1072010452518,96537379499,16742616263,524878901]
    | 7 => ![1123017528933,97514539918,17874505461,500618052]
    | 9 => ![1015510445390,96547842900,16828881516,556328495]
    | 10 => ![1173270786821,99508350487,18879203650,477610506]
    | 12 => ![1012729205113,96537379499,19795815809,557876693]
    | 13 => ![1378218748536,96537379499,16742616263,514374890]
    | 15 => ![1108946409541,96537379499,16742616263,514374890]
    | 16 => ![1134746477851,96964206824,17237168827,500533905]
    | 17 => ![1198202731498,96537379499,16742616263,514374890]
    | 18 => ![1177979713878,97755705743,18943078642,475455373]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 146945236, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2621374, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095932, 122176627, 113095932, 113095932, 139630090, 103503337, 193518430, 193518430, 170456466, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 127199363, 123599381, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3475461, 3475461, 3207195, 3475461, 3475461, 2781984, 3812184, 1951427, 1951427, 2229916, 1951427, 3812184, 3812184, 3812184, 3812184, 5480198, 3066590, 3167367, 2390812, 2169861]⟩,
⟨49888,97490362040,13576359108,0,0,0,0,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 128573071, 124934210, 160946973, 176550692],[3654125, 3654125, 3654125, 3654125, 3654125, 3247296, 3247296, 2983784, 3247296, 3247296, 2727363, 3667385, 1909791, 1909791, 1909791, 1909791, 3667385, 3667385, 3667385, 3667385, 5416991, 3028135, 3130000, 2388248, 2156324]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 127214072, 123672496, 160622315, 175498601],[4060769, 4060769, 4060769, 4060769, 4060769, 3460897, 3460897, 3194526, 3460897, 3460897, 2842488, 3807844, 1997547, 1997547, 1997547, 1997547, 3807844, 3807844, 3807844, 3807844, 5550212, 3066179, 3165320, 2393653, 2169029]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 129759383, 126086947, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 3151142, 3151142, 2827125, 3151142, 3151142, 2673549, 3602889, 1868770, 1868770, 1868770, 1868770, 3602889, 3602889, 3602889, 3602889, 5354786, 2998704, 3097731, 2385721, 2154807]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388, 97354388, 97354388, 97354388, 97354388, 113095932, 113095932, 125833654, 113095932, 113095932, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 127199363, 127199363, 160613916, 176275037],[4072069, 4072069, 4072069, 4072069, 4072069, 3475461, 3475461, 3104822, 3475461, 3475461, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5553659, 3066590, 3066590, 2393793, 2159653]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 127199363, 123599381, 161717649, 175429710],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 2494507, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134096, 3066590, 3167367, 2375416, 2169861]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095932, 122176627, 113095932, 113095932, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 127199363, 123599381, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3475461, 3475461, 3207195, 3475461, 3475461, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3066590, 3167367, 2388955, 2169861]⟩,
⟨48940,96940160995,14038355464,0,0,0,0,[109084021, 109084021, 109084021, 109084021, 109084021, 116436700, 116436700, 125785632, 116436700, 116436700, 142689947, 105281875, 197759197, 197759197, 197759197, 197759197, 105281875, 105281875, 105281875, 105281875, 74168403, 127799403, 124182439, 160982393, 175979081],[3614928, 3614928, 3614928, 3614928, 3614928, 3367877, 3367877, 3106166, 3367877, 3367877, 2714803, 3747104, 1900216, 1900216, 1900216, 1900216, 3747104, 3747104, 3747104, 3747104, 5402456, 3049793, 3151045, 2387658, 2163227]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75156396, 127199362, 123599381, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3066591, 3167367, 2384467, 2169861]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 128912106, 126194018, 161112952, 176688064],[3470451, 3470451, 3470451, 3470451, 3470451, 3142231, 3142231, 2812574, 3142231, 3142231, 2668506, 3596846, 1864926, 1864926, 1864926, 1864926, 3596846, 3596846, 3596846, 3596846, 5349716, 3018645, 3094734, 2385484, 2154665]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 127863616, 124244835, 160726426, 176037871],[3920697, 3920697, 3920697, 3920697, 3920697, 3384433, 3384433, 3095354, 3384433, 3384433, 2805570, 3761116, 1969405, 1969405, 1969405, 1969405, 3761116, 3761116, 3761116, 3761116, 5507491, 3047996, 3149299, 2391920, 2162517]⟩]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 109073159276645936 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 ![5000000000000,1490000000000,0,0] 109073159276645936 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 109073159276645936 ≤ 111448014817087771 := by decide +kernel
end p_31_3_0_0_0_v

namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,16949745568,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246872536758,14512008518,4438265192,0],
![0,79046719002,7600353006,545421431],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,426548330080,0,443992191],
![6101699898751,0,76056596084,1032378886],
![0,0,0,149776380],
![42442277363392,641808118751,53087202272,0],
![17341332898281,216066795353,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033715168033,95426662925,16742616263,547561871]
  | some i => match i.val with
    | 1 => ![440573235199,130360133085,16772630953,407624245]
    | 3 => ![440573235199,130360133085,16772630953,407624245]
    | 4 => ![440573235199,130360133085,16772630953,407624245]
    | 5 => ![1118849797202,95426662925,16742616263,517953693]
    | 7 => ![1207492197987,96524282375,18014077799,490348955]
    | 9 => ![1135346502541,96547842900,16828881516,512639465]
    | 10 => ![1173270786819,99833871941,18807162939,499933071]
    | 12 => ![1045320943631,95426662925,19760009746,543525534]
    | 13 => ![1378218748534,95426662925,16742616263,514374890]
    | 15 => ![1108946409539,95426662925,16742616263,521397333]
    | 16 => ![1156773543217,95665239599,17019048291,506638426]
    | 17 => ![1198202731496,95426662925,16767394420,514374890]
    | 18 => ![1207114507363,95877979039,18737833747,490458401]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841801, 64841801, 64841801, 64841801, 64841801, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 146945236, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[6209302, 6209302, 6209302, 6209302, 6209302, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2621374, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 170456466, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 127199362, 123599381, 160934387, 175429710],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 2731826, 3812184, 1940558, 1940558, 2229916, 1940558, 3812184, 3812184, 3812184, 3812184, 5422155, 3066591, 3167367, 2388457, 2169861]⟩,
⟨49888,96500342102,13790845084,0,0,0,0,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 146238012, 108076986, 202676590, 202676590, 202676590, 202676590, 108076986, 108076986, 108076986, 108076986, 75301030, 128742414, 125098761, 161202076, 176761828],[3377943, 3377943, 3377943, 3377943, 3377943, 3313149, 3313149, 2961421, 3313149, 3313149, 2636902, 3649936, 1840835, 1840835, 1840835, 1840835, 3649936, 3649936, 3649936, 3649936, 5317936, 3023395, 3125394, 2384000, 2153774]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 127274607, 123672496, 160984205, 175498601],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 2714160, 3802758, 1935500, 1935500, 1935500, 1935500, 3802758, 3802758, 3802758, 3802758, 5401713, 3064484, 3165320, 2387628, 2169029]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 129671976, 126002014, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 2673549, 3602889, 1868770, 1868770, 1868770, 1868770, 3602889, 3602889, 3602889, 3602889, 5354786, 3000623, 3100109, 2385721, 2154807]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 127199362, 127157149, 160712339, 176356497],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 2810565, 3767103, 1973213, 1973213, 1973213, 1973213, 3767103, 3767103, 3767103, 3767103, 5513271, 3066591, 3067772, 2392154, 2158669]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77959187, 127199362, 123599381, 161717649, 175429710],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 2494507, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134096, 3066591, 3167367, 2375416, 2169861]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 127199362, 123599381, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3066591, 3167367, 2388955, 2169861]⟩,
⟨48940,95641505447,14308490125,0,0,0,0,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 127534758, 123925283, 161048912, 175736783],[3541318, 3541318, 3541318, 3541318, 3541318, 3410546, 3410546, 3150725, 3410546, 3410546, 2691215, 3774373, 1918009, 1918009, 1918009, 1918009, 3774373, 3774373, 3774373, 3774373, 5375161, 3057202, 3158244, 2386550, 2166153]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 127199362, 123599381, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3066591, 3167367, 2384467, 2169861]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 127833830, 125952042, 161200935, 176760884],[3378960, 3378960, 3378960, 3378960, 3378960, 3313864, 3313864, 2962044, 3313864, 3313864, 2637307, 3559454, 1841144, 1841144, 1841144, 1841144, 3559454, 3559454, 3559454, 3559454, 5318343, 3048829, 3101508, 2384019, 2153786]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503336, 190929770, 190929770, 190929770, 190929770, 103503336, 103503336, 103503336, 103503336, 72595376, 127199362, 123599381, 160677291, 175429710],[3986804, 3986804, 3986804, 3986804, 3986804, 3699721, 3699721, 3312518, 3699721, 3699721, 2822994, 3812184, 1982686, 1982686, 1982686, 1982686, 3812184, 3812184, 3812184, 3812184, 5527653, 3066591, 3167367, 2392738, 2169861]⟩]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 108282077213313199 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 ![5000000000000,1490000000000,0,0] 108282077213313199 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 108282077213313199 ≤ 110628331744738564 := by decide +kernel
end p_31_3_1_0_0_v

namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849151879982,20202639198,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1266917961924,93781848776,3202753278,535264345],
![0,0,8644504392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1716636739801,230173956830,76056596084,1467089886],
![6101699898751,196374373251,0,0],
![0,0,0,159057570],
![42442277363392,857874914103,28098204606,0],
![17341332898281,0,24988997667,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![781842733975,92012645353,16933976791,562820428]
  | some i => match i.val with
    | 1 => ![440573235201,129512212342,16963991480,406961275]
    | 3 => ![440573235201,129512212342,16963991480,406961275]
    | 4 => ![440573235201,129512212342,16963991480,406961275]
    | 5 => ![757225826935,92061135242,16958341521,581807978]
    | 7 => ![935028720145,93173794358,18350882641,484867441]
    | 9 => ![778633992662,95934294801,16958225374,565113673]
    | 10 => ![828843012436,100388046435,18684519332,529230380]
    | 12 => ![700473640433,91965318716,18564322566,630895759]
    | 13 => ![1033111351974,92124461722,16933976791,524531977]
    | 15 => ![835422091116,92124461722,16933976791,524531977]
    | 16 => ![687473618842,91950648039,16933976791,643967189]
    | 17 => ![835422091116,94567689731,16958754946,524531977]
    | 18 => ![687473721201,91950648039,17421697616,643967189]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199362, 123599381, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 3095509, 4150417, 2176758, 2176758, 2176758, 2176758, 4150417, 4150417, 4150417, 4150417, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199362, 123599381, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 3095509, 4150417, 2176758, 2176758, 2176758, 2176758, 4150417, 4150417, 4150417, 4150417, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 127199363, 123599381, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 3095509, 4150417, 2176758, 2176758, 2176758, 2176758, 4150417, 4150417, 4150417, 4150417, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586317, 120569943, 108586317, 108586317, 140140775, 103503337, 194226208, 194226208, 194226208, 194226208, 103503337, 103503337, 103503337, 103503337, 71463753, 127199363, 123599381, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3252172, 3632230, 3632230, 2770772, 3812184, 1942880, 1942880, 1942880, 1942880, 3812184, 3812184, 3812184, 3812184, 5617719, 3066590, 3167367, 2396392, 2169861]⟩,
⟨49888,93150658009,14516547905,0,0,0,0,[115407864, 115407864, 115407864, 115407864, 115407864, 120605262, 120605262, 133915303, 120605262, 120605262, 148812851, 108600042, 203991969, 203991969, 202924354, 203991969, 108600042, 108600042, 108600042, 108600042, 74232086, 128918882, 125270234, 160994745, 176590231],[3396678, 3396678, 3396678, 3396678, 3396678, 3251184, 3251184, 2907457, 3251184, 3251184, 2590279, 3631753, 1829053, 1829053, 1837843, 1829053, 3631753, 3631753, 3631753, 3631753, 5397388, 3018455, 3120594, 2387452, 2155847]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 141184939, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 71797074, 127199363, 123599381, 160522453, 175429710],[4124894, 4124894, 4124894, 4124894, 4124894, 3581922, 3581922, 3207191, 3581922, 3581922, 2747846, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5591190, 3066590, 3167367, 2395316, 2169861]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 143633798, 108722511, 199067315, 199067315, 199067315, 199067315, 108722511, 108722511, 108722511, 108722511, 72578809, 129290994, 125631815, 160674078, 176324830],[3862973, 3862973, 3862973, 3862973, 3862973, 3463937, 3463937, 3101696, 3463937, 3463937, 2694080, 3627496, 1884420, 1884420, 1884420, 1884420, 3627496, 3627496, 3627496, 3627496, 5528972, 3008988, 3110472, 2392791, 2159051]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 137372771, 103983274, 190389930, 190389930, 190389930, 190389930, 103983274, 103983274, 103983274, 103983274, 70580140, 127219987, 125521872, 160286418, 176003984],[4605053, 4605053, 4605053, 4605053, 4605053, 3765592, 3765592, 3371416, 3765592, 3765592, 2831546, 3792247, 1989205, 1989205, 1989205, 1989205, 3792247, 3792247, 3792247, 3792247, 5688046, 3066013, 3113550, 2399246, 2162926]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 146945236, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75759205, 127199363, 123599381, 161290943, 175429710],[3168103, 3168103, 3168103, 3168103, 3168103, 3544089, 3544089, 3168103, 3544089, 3544089, 2621374, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5286248, 3066590, 3167367, 2382521, 2169861]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 111121767, 111121767, 123573084, 111121767, 111121767, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 127199362, 123599381, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3544089, 3544089, 3168103, 3544089, 3544089, 2687034, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5520819, 3066591, 3167367, 2392460, 2169861]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 127199362, 123599381, 160247160, 175429710],[4700464, 4700464, 4700464, 4700464, 4700464, 3796633, 3796633, 3398730, 3796633, 3796633, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5704155, 3066591, 3167367, 2399899, 2169861]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 72681245, 127199362, 123599381, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3448476, 3448476, 3168103, 3448476, 3448476, 2687034, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5520819, 3066591, 3167367, 2392460, 2169861]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 127199362, 124174385, 160247160, 175971492],[4700464, 4700464, 4700464, 4700464, 4700464, 3796633, 3796633, 3398730, 3796633, 3796633, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5704155, 3066591, 3151271, 2399899, 2163318]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 141341439, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71847033, 127199362, 123599381, 160532143, 175429710],[4108155, 4108155, 4108155, 4108155, 4108155, 3699721, 3699721, 3200449, 3699721, 3699721, 2744410, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5587214, 3066591, 3167367, 2395154, 2169861]⟩]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 105879492198825101 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 ![5000000000000,1490000000000,0,0] 105879492198825101 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 105879492198825101 ≤ 108225746730250466 := by decide +kernel
end p_31_3_3_0_0_v

namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383097199018,7665587877,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![646443938982,14167854877,1765029902,0],
![0,61203686657,8219882496,619563736],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,253635577927,0,438587429],
![5634206682068,185535322499,71170852851,1143814099],
![0,0,0,159057570],
![43076230816130,646947012914,35411567467,0],
![17341332898281,216440631610,24063075135,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322497110,119601982253,18403723040,473393881]
  | some i => match i.val with
    | 1 => ![440573275634,127914176041,17324639655,406453761]
    | 3 => ![415824746646,128790985098,17324639655,430989331]
    | 4 => ![415824746646,128790985098,17324639655,430989331]
    | 5 => ![1397962934262,104762705838,17294624966,503686946]
    | 7 => ![1405867564178,104762705838,17294624966,503686946]
    | 9 => ![1296191196626,104762705838,17600505759,521305084]
    | 10 => ![1529883263525,105190631269,17621665795,495279228]
    | 12 => ![1354485450004,105571193247,19618495483,498826589]
    | 13 => ![1822113169754,104762705838,17294624966,503686946]
    | 15 => ![1461524159116,104762705838,17294624966,503686946]
    | 16 => ![1603704513233,106509164443,19116456702,452690081]
    | 17 => ![1577940539123,104762705838,17294624966,503686946]
    | 18 => ![1682023240212,108752286172,23725960894,411847199]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 119449474, 116068829, 159667295, 175429710],[5497168, 5497168, 5497168, 5497168, 5497168, 4544038, 4544038, 4076908, 4544038, 4544038, 4183507, 4589340, 2965476, 2965476, 2965476, 2965476, 4589340, 4589340, 4589340, 4589340, 6213965, 3283538, 3378175, 2409554, 2169861]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449475, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 118397947, 98102845, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 119449474, 116068829, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 3312975, 4040436, 2335883, 2335883, 2335883, 2335883, 4040436, 4040436, 4040436, 4040436, 5546732, 3283538, 3378175, 2385142, 2169861]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 118783487, 98102844, 164626363, 164626363, 164626363, 164626363, 98102844, 98102844, 98102844, 98102844, 72478733, 119449474, 116068829, 161157356, 175429710],[3498180, 3498180, 3498180, 3498180, 3498180, 3403244, 3403244, 3094429, 3403244, 3403244, 3302182, 4040436, 2326986, 2326986, 2326986, 2326986, 4040436, 4040436, 4040436, 4040436, 5536937, 3283538, 3378175, 2384745, 2169861]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 113434172, 98102844, 157212552, 157212552, 157212552, 157212552, 98102845, 98102845, 98102845, 98102845, 70771104, 119449474, 116429451, 160826147, 175769496],[3805125, 3805125, 3805125, 3805125, 3805125, 3460897, 3460897, 3098978, 3460897, 3460897, 3463702, 4040436, 2450425, 2450425, 2450425, 2450425, 4040436, 4040436, 4040436, 4040436, 5672847, 3283538, 3368080, 2390259, 2165758]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 124832175, 99183220, 173009460, 173009460, 173009460, 173009460, 99183220, 99183220, 99183220, 99183220, 74409618, 119813970, 116423009, 161531868, 175763426],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3033058, 3307488, 3307488, 3132857, 3994774, 2199087, 2199087, 2199087, 2199087, 3994774, 3994774, 3994774, 3994774, 5383258, 3273335, 3368260, 2378509, 2165831]⟩,
⟨51784,105545082237,12336059490,0,0,0,0,[108332791, 108332791, 108332791, 108332791, 108332791, 117455386, 117455386, 130417805, 117455386, 117455386, 116277393, 106461229, 161153076, 161153076, 161153076, 161153076, 106461229, 106461229, 106461229, 106461229, 71678728, 120586060, 118808960, 161002188, 176596391],[3641044, 3641044, 3641044, 3641044, 3641044, 3339360, 3339360, 2984248, 3339360, 3339360, 3372337, 3706105, 2384816, 2384816, 2384816, 2384816, 3706105, 3706105, 3706105, 3706105, 5600609, 3251721, 3301469, 2387328, 2155772]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 139085259, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102845, 98102845, 78959542, 119449474, 116068829, 162414366, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2793947, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 5064910, 3283538, 3378175, 2363816, 2169861]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 121498049, 98102845, 168388574, 168388574, 168388574, 168388574, 98102845, 98102845, 98102845, 98102845, 73345286, 119449474, 116068829, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 3226191, 4040436, 2264346, 2264346, 2264346, 2264346, 4040436, 4040436, 4040436, 4040436, 5467968, 3283538, 3378175, 2381946, 2169861]⟩,
⟨48940,106482828373,12053375520,0,0,0,0,[128265533, 128265533, 128265533, 128265533, 128265533, 129133696, 129133696, 139502095, 129133696, 129133696, 128432689, 104655768, 177999545, 177999545, 177999545, 177999545, 104655768, 104655768, 104655768, 104655768, 75558988, 121660291, 118217075, 161754799, 177219289],[3036744, 3036744, 3036744, 3036744, 3036744, 3012441, 3012441, 2784795, 3012441, 3012441, 3032065, 3768869, 2138828, 2138828, 2138828, 2138828, 3768869, 3768869, 3768869, 3768869, 5300096, 3221649, 3318038, 2374797, 2148250]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 119449474, 116068829, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3067242, 4040436, 2159859, 2159859, 2159859, 2159859, 4040436, 4040436, 4040436, 4040436, 5327838, 3283538, 3378175, 2376093, 2169861]⟩,
⟨50132,108725411882,11124691033,0,0,0,0,[134529518, 134529518, 134529518, 134529518, 134529518, 139595961, 139595961, 155001821, 139595961, 139595961, 132252566, 118776815, 183293650, 183293650, 183293650, 183293650, 118776815, 118776815, 118776815, 118776815, 76778384, 125058093, 123651507, 161991311, 177415039],[2893972, 2893972, 2893972, 2893972, 2893972, 2782734, 2782734, 2487233, 2782734, 2782734, 2943964, 3302369, 2074898, 2074898, 2074898, 2074898, 3302369, 3302369, 3302369, 3302369, 5215761, 3126533, 3165908, 2370860, 2145886]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 121098024, 101995378, 167834165, 167834165, 167834165, 167834165, 101995378, 101995378, 101995378, 101995378, 73217589, 120762732, 117344919, 161300664, 176632070],[3373443, 3373443, 3373443, 3373443, 3373443, 3152332, 3152332, 2903322, 3152332, 3152332, 3237389, 3875918, 2273577, 2273577, 2273577, 2273577, 3875918, 3875918, 3875918, 3875918, 5478131, 3246775, 3342453, 2382359, 2155341]⟩]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 111763204744406430 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 ![5000000000000,1490000000000,0,0] 111763204744406430 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 111763204744406430 ≤ 114209891015689629 := by decide +kernel
end p_31_8_0_0_0_v

namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383097199018,7665587877,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72259253122,51963673144,0,110971626],
![0,0,8236773109,589056314],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,460291384426,73058947860,448154710],
![4904546064763,0,0,1208923229],
![44066497107542,0,0,0],
![0,865675028911,35271611747,0],
![17341332898281,0,24063075135,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322497110,119601982253,18403723040,473394160]
  | some i => match i.val with
    | 1 => ![440573275634,127914176041,17324639655,406453761]
    | 3 => ![415824746646,127914176041,17324639655,430989331]
    | 4 => ![415824746646,127914176041,17324639655,430989331]
    | 5 => ![1397962934262,104762705838,17294624966,503686572]
    | 7 => ![1405867564178,104762705838,17294624966,503686572]
    | 9 => ![1296191196626,104762705838,17600505759,528417602]
    | 10 => ![1529883263525,105190631269,17621665795,495279179]
    | 12 => ![1364356618516,105158971274,18367099998,504548011]
    | 13 => ![1822113169754,104762705838,17294624966,503686572]
    | 15 => ![1461524159116,104762705838,17294624966,503686572]
    | 16 => ![1677510530527,105891530286,18385910911,473144460]
    | 17 => ![1577940539123,104762705838,17294624966,503686572]
    | 18 => ![1682023240212,108752286172,21377694586,411847199]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 116233832, 159667295, 175429710],[5497168, 5497168, 5497168, 5497168, 5497168, 4544038, 4544038, 4076908, 4544038, 4544038, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3664908, 3373556, 2409554, 2169861]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116233832, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3373556, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116233832, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3373556, 2410798, 2169861]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 113581567, 116233832, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3458578, 3373556, 2385142, 2169861]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 113678200, 116233832, 161157356, 175429710],[3498180, 3498180, 3498180, 3498180, 3498180, 3403244, 3403244, 3094429, 3403244, 3403244, 4382272, 4329874, 3105395, 3105395, 3105395, 3105395, 4329874, 4329874, 4329874, 4329874, 5875926, 3455219, 3373556, 2384745, 2169861]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816083, 91816083, 91816083, 91816083, 66713558, 112337437, 116233832, 160826147, 175769496],[3805125, 3805125, 3805125, 3805125, 3805125, 3460897, 3460897, 3098978, 3460897, 3460897, 4666196, 4329874, 3312935, 3312935, 3312935, 3312935, 4329874, 4329874, 4329874, 4329874, 6030895, 3501828, 3373556, 2390259, 2165758]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 96827154, 92896458, 134196281, 134196281, 134196281, 134196281, 92896458, 92896458, 92896458, 92896458, 70352072, 115194255, 116588011, 161531868, 175763426],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3033058, 3307488, 3307488, 4094353, 4275317, 2901288, 2901288, 2901288, 2901288, 4275317, 4275317, 4275317, 4275317, 5706197, 3402658, 3363641, 2378509, 2165831]⟩,
⟨51784,105132959173,12428012925,0,0,0,0,[109122277, 109122277, 109122277, 109122277, 109122277, 118122633, 118122633, 131158689, 118122633, 118122633, 88753813, 94698049, 123007144, 123007144, 123007144, 123007144, 94698049, 94698049, 94698049, 94698049, 67774869, 113170737, 116790908, 161031997, 176621063],[3613598, 3613598, 3613598, 3613598, 3613598, 3320682, 3320682, 2967981, 3320682, 3320682, 4484514, 4184339, 3183946, 3183946, 3183946, 3183946, 4184339, 4184339, 4184339, 4184339, 5934580, 3472860, 3357961, 2386832, 2155474]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 116233832, 116233832, 162414366, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3545533, 4329874, 2504744, 2504744, 2504744, 2504744, 4329874, 4329874, 4329874, 4329874, 5345534, 3373556, 3373556, 2363816, 2169861]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 114358583, 116233832, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3431567, 3373556, 2381946, 2169861]⟩,
⟨48940,105865342413,12181819402,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 116998951, 117520416, 161977684, 176641959],[2901896, 2901896, 2901896, 2901896, 2901896, 3150649, 3150649, 2901896, 3150649, 3150649, 3790712, 4140275, 2682188, 2682188, 2682188, 2682188, 4140275, 4140275, 4140275, 4140275, 5523260, 3352138, 3337540, 2371086, 2155222]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 115781740, 116233832, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3386212, 3373556, 2376093, 2169861]⟩,
⟨50132,108725411882,11124691033,0,0,0,0,[134529518, 134529518, 134529518, 134529518, 134529518, 139595961, 139595961, 155001821, 139595961, 139595961, 104247545, 106501004, 144480471, 144480471, 144480471, 144480471, 106501004, 106501004, 106501004, 106501004, 72720838, 117054116, 121047992, 161991311, 177415039],[2893972, 2893972, 2893972, 2893972, 2893972, 2782734, 2782734, 2487233, 2782734, 2782734, 3783061, 3704723, 2675490, 2675490, 2675490, 2675490, 3704723, 3704723, 3704723, 3704723, 5517668, 3350593, 3238790, 2370860, 2145886]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 114258320, 117509921, 161300664, 176632070],[3373443, 3373443, 3373443, 3373443, 3373443, 3152332, 3152332, 2903322, 3152332, 3152332, 4265391, 4141628, 3015597, 3015597, 3015597, 3015597, 4141628, 4141628, 4141628, 4141628, 5808874, 3435052, 3337834, 2382359, 2155341]⟩]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 109335729107376893 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 ![5000000000000,1490000000000,0,0] 109335729107376893 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 109335729107376893 ≤ 111782415378660092 := by decide +kernel
end p_31_8_8_0_0_v

namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489506093514,0,0,331287375],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264828727826,11858653243,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722334130087,14480235563,9984912397,0],
![0,60924384785,0,612749684],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,439170900424,71170852851,425949911],
![5634206682068,0,0,1162723410],
![0,0,0,152785778],
![43076230816130,863387644523,35306088996,0],
![17341332898281,0,24168553607,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312828351225,100536561657,17294624966,547561871]
  | some i => match i.val with
    | 1 => ![440573235201,127914176041,17324639655,406453743]
    | 3 => ![440573235201,127914176041,17324639655,406453743]
    | 4 => ![440573235201,127914176041,17324639655,406453743]
    | 5 => ![1397962980393,100536561657,17294624966,517953138]
    | 7 => ![1458441296927,100914648784,17732703379,498239890]
    | 9 => ![1414459354593,100536561657,17294624966,512216583]
    | 10 => ![1529883309656,101338244843,18474232211,478232466]
    | 12 => ![1386994648245,101250757499,19495947038,521767718]
    | 13 => ![1822113215885,100536561657,17294624966,510500672]
    | 15 => ![1461524205247,100536561657,17294624966,510500672]
    | 16 => ![1624720402571,102140229929,18908345944,465328746]
    | 17 => ![1577940585254,100536561657,17294624966,510500672]
    | 18 => ![1739812818123,103682707826,23090155169,425131611]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 116331008, 98102845, 161227384, 161227384, 161227384, 161227384, 98102845, 98102845, 98102845, 98102845, 71695843, 119449474, 116068829, 161005508, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3499663, 3499663, 3133639, 3499663, 3499663, 3370836, 4040436, 2383579, 2383579, 2383579, 2383579, 4040436, 4040436, 4040436, 4040436, 5599247, 3283538, 3378175, 2387273, 2169861]⟩,
⟨49888,100889655076,12839908602,0,0,0,0,[116647266, 116647266, 116647266, 116647266, 116647266, 116487898, 116487898, 129343544, 116487898, 116487898, 119280750, 99678289, 165315539, 165315539, 165315539, 165315539, 99678289, 99678289, 99678289, 99678289, 72637471, 119980996, 116585307, 161188145, 175916347],[3361983, 3361983, 3361983, 3361983, 3361983, 3366444, 3366444, 3007834, 3366444, 3366444, 3288262, 3973850, 2315512, 2315512, 2315512, 2315512, 3973850, 3973850, 3973850, 3973850, 5524303, 3268659, 3363717, 2384232, 2163984]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 117135605, 98102844, 162342504, 162342504, 162342504, 162342504, 98102845, 98102845, 98102845, 98102845, 71952690, 119449474, 116068829, 161055325, 175429710],[3474291, 3474291, 3474291, 3474291, 3474291, 3460897, 3460897, 3098978, 3460897, 3460897, 3348312, 4040436, 2365012, 2365012, 2365012, 2365012, 4040436, 4040436, 4040436, 4040436, 5578805, 3283538, 3378175, 2386444, 2169861]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 122765236, 102249270, 170144814, 170144814, 170144814, 170144814, 102249270, 102249270, 102249270, 102249270, 73749802, 120576494, 117428152, 161403891, 176710495],[3202027, 3202027, 3202027, 3202027, 3202027, 3231255, 3231255, 2892011, 3231255, 3231255, 3190718, 3865187, 2235105, 2235105, 2235105, 2235105, 3865187, 3865187, 3865187, 3865187, 5435773, 3251989, 3340123, 2380640, 2154394]⟩,
⟨51784,101225683144,13299809442,0,0,0,0,[110932903, 110932903, 110932903, 110932903, 110932903, 111658315, 111658315, 123980966, 111658315, 111658315, 115796043, 106020515, 160485956, 160485956, 160485956, 160485956, 106020515, 106020515, 106020515, 106020515, 71525070, 120453503, 118664480, 160972385, 176571724],[3550655, 3550655, 3550655, 3550655, 3550655, 3525437, 3525437, 3156685, 3525437, 3525437, 3385811, 3721426, 2395923, 2395923, 2395923, 2395923, 3721426, 3721426, 3721426, 3721426, 5612839, 3255432, 3305513, 2387825, 2156070]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 137018320, 98102844, 184274262, 184274262, 184274262, 184274262, 98102844, 98102844, 98102844, 98102844, 78299726, 119449474, 116068829, 162286389, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3449285, 3449285, 3094429, 3449285, 3449285, 2839328, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 5110544, 3283538, 3378175, 2365947, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 119431111, 98102844, 165523929, 165523929, 165523929, 165523929, 98102844, 98102844, 98102844, 98102844, 72685470, 119449474, 116068829, 161197455, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3449285, 3449285, 3094429, 3449285, 3449285, 3284052, 4040436, 2312042, 2312042, 2312042, 2312042, 4040436, 4040436, 4040436, 4040436, 5520483, 3283538, 3378175, 2384077, 2169861]⟩,
⟨48940,102114942152,12961943974,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 127390776, 103907347, 176555519, 176555519, 176555519, 176555519, 103907347, 103907347, 103907347, 103907347, 75226385, 121407790, 117971720, 161690287, 177165896],[2994598, 2994598, 2994598, 2994598, 2994598, 3051795, 3051795, 2818139, 3051795, 3051795, 3061232, 3795109, 2156266, 2156266, 2156266, 2156266, 3795109, 3795109, 3795109, 3795109, 5323099, 3228718, 3324906, 2375872, 2148895]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 125109157, 98102844, 173393340, 173393340, 173393340, 173393340, 98102844, 98102844, 98102844, 98102844, 74498038, 119449474, 116068829, 161549018, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3449285, 3449285, 3094429, 3449285, 3449285, 3125103, 4040436, 2194451, 2194451, 2194451, 2194451, 4040436, 4040436, 4040436, 4040436, 5376221, 3283538, 3378175, 2378224, 2169861]⟩,
⟨50132,103657049943,12230143399,0,0,0,0,[139151578, 139151578, 139151578, 139151578, 139151578, 135507769, 135507769, 150462455, 135507769, 135507769, 133004231, 116469278, 184335410, 184335410, 184335410, 184335410, 116469278, 116469278, 116469278, 116469278, 77018333, 123872379, 122901916, 162037852, 177453558],[2792490, 2792490, 2792490, 2792490, 2792490, 2872493, 2872493, 2562813, 2872493, 2872493, 2927461, 3366965, 2062318, 2062318, 2062318, 2062318, 3366965, 3366965, 3366965, 3366965, 5199166, 3159725, 3186892, 2370085, 2145421]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 112178689, 98102844, 155472533, 155472533, 155472533, 155472533, 98102844, 98102844, 98102844, 98102844, 70370324, 119449474, 116068829, 160748412, 175429710],[3756867, 3756867, 3756867, 3756867, 3756867, 3699721, 3699721, 3312518, 3699721, 3699721, 3507347, 4040436, 2479396, 2479396, 2479396, 2479396, 4040436, 4040436, 4040436, 4040436, 5704745, 3283538, 3378175, 2391554, 2169861]⟩]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 109318116761051696 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 ![5000000000000,1490000000000,0,0] 109318116761051696 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 109318116761051696 ≤ 111664371292477061 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307207007912,11975798948,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148149444228,51879606254,0,99243197],
![0,0,8236773109,603568865],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,460708388191,73556190904,431003419],
![4904546064763,0,0,1212158135],
![44066497107542,0,0,0],
![0,865258025146,34774368702,0],
![17341332898281,0,24063075135,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406556665384,100536561657,17569338354,500902409]
  | some i => match i.val with
    | 1 => ![440573235201,127914176041,17324639655,406453841]
    | 3 => ![440573235201,127914176041,17324639655,406453841]
    | 4 => ![440573235201,127914176041,17324639655,406453841]
    | 5 => ![1397962934263,100536561657,17294624966,503911555]
    | 7 => ![1437313560188,100796656555,17457397522,496346660]
    | 9 => ![1372081074507,100536561657,17294624966,512975258]
    | 10 => ![1529883263526,101483711668,18442039145,469534947]
    | 12 => ![1397286747497,100932827093,18441192276,504148924]
    | 13 => ![1822113169755,100536561657,17294624966,500902361]
    | 15 => ![1461524159117,100536561657,17294624966,500902361]
    | 16 => ![1677510530528,102033031270,18385910911,470360249]
    | 17 => ![1577940539124,100536561657,17294624966,500902361]
    | 18 => ![1730538881173,104045338845,21046626486,417860106]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343771, 116820062, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3357145, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116820062, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3357145, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116820062, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3357145, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204921, 115264388, 115264388, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 113581567, 116820062, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3400694, 3400694, 3094429, 3400694, 3400694, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3458578, 3357145, 2385142, 2169861]⟩,
⟨49888,100771691158,12865465265,0,0,0,0,[114957453, 114957453, 114957453, 114957453, 114957453, 117924372, 117924372, 127392752, 117924372, 117924372, 92312194, 92401453, 127938834, 127938834, 127938834, 127938834, 92401453, 92401453, 92401453, 92401453, 68910790, 114062616, 117011964, 161252319, 175610525],[3410748, 3410748, 3410748, 3410748, 3410748, 3326232, 3326232, 3061177, 3326232, 3326232, 4304821, 4300314, 3045890, 3045890, 3045890, 3045890, 4300314, 4300314, 4300314, 4300314, 5831494, 3441855, 3351773, 2383164, 2167677]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816082, 91816082, 91816082, 91816082, 67895144, 113265171, 116820062, 161055325, 175429710],[3592120, 3592120, 3592120, 3592120, 3592120, 3460897, 3460897, 3098978, 3460897, 3460897, 4465487, 4329874, 3169328, 3169328, 3169328, 3169328, 4329874, 4329874, 4329874, 4329874, 5923665, 3469577, 3357145, 2386444, 2169861]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 96827154, 95846733, 134196281, 134196281, 134196281, 134196281, 95846733, 95846733, 95846733, 95846733, 70352072, 115194255, 118141431, 161531868, 176674733],[3202027, 3202027, 3202027, 3202027, 3202027, 3172490, 3172490, 2897169, 3172490, 3172490, 4094353, 4135790, 2901288, 2901288, 2901288, 2901288, 4135790, 4135790, 4135790, 4135790, 5706197, 3402658, 3320155, 2378509, 2154826]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111756067, 111756067, 111756067, 111756067, 111756067, 115218671, 115218671, 127934245, 115218671, 115218671, 90359940, 94698049, 125233133, 125233133, 125233133, 125233133, 94698049, 94698049, 94698049, 94698049, 68287583, 113573299, 117377139, 161131443, 176703368],[3522039, 3522039, 3522039, 3522039, 3522039, 3401974, 3401974, 3046018, 3401974, 3401974, 4403407, 4184339, 3121632, 3121632, 3121632, 3121632, 4184339, 4184339, 4184339, 4184339, 5888051, 3458866, 3341551, 2385176, 2154480]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115845291, 115845291, 126204920, 115845291, 115845291, 111080238, 91816082, 153950150, 153950150, 153950150, 153950150, 91816082, 91816082, 91816082, 91816082, 74901996, 116820062, 116820062, 162414366, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3384433, 3384433, 3094429, 3384433, 3384433, 3545533, 4329874, 2504744, 2504744, 2504744, 2504744, 4329874, 4329874, 4329874, 4329874, 5345534, 3357145, 3357145, 2363816, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204921, 115845292, 115845292, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 114358583, 116820062, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3384433, 3384433, 3094429, 3384433, 3384433, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3431567, 3357145, 2381946, 2169861]⟩,
⟨48940,102007769215,12984237125,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 116998951, 118106647, 161977684, 176641959],[2901896, 2901896, 2901896, 2901896, 2901896, 3150649, 3150649, 2901896, 3150649, 3150649, 3790712, 4140275, 2682188, 2682188, 2682188, 2682188, 4140275, 4140275, 4140275, 4140275, 5523260, 3352138, 3321129, 2371086, 2155222]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 115781740, 116820062, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3384433, 3384433, 3094429, 3384433, 3384433, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3386212, 3357145, 2376093, 2169861]⟩,
⟨50132,104019593952,12151069501,0,0,0,0,[138409838, 138409838, 138409838, 138409838, 138409838, 137745522, 137745522, 152947167, 137745522, 137745522, 106613824, 105310397, 147759984, 147759984, 147759984, 147759984, 105310397, 105310397, 105310397, 105310397, 73476210, 117647205, 121243906, 162137822, 177536299],[2808776, 2808776, 2808776, 2808776, 2808776, 2823362, 2823362, 2521443, 2823362, 2823362, 3700801, 3746112, 2607809, 2607809, 2607809, 2607809, 3746112, 3746112, 3746112, 3746112, 5457548, 3333991, 3233306, 2368420, 2144422]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845292, 128035096, 115845292, 115845292, 90812068, 91816082, 125859754, 125859754, 125859754, 125859754, 91816083, 91816083, 91816083, 91816083, 68431913, 113686622, 116820062, 161159437, 175708303],[3496265, 3496265, 3496265, 3496265, 3496265, 3384433, 3384433, 3043195, 3384433, 3384433, 4380575, 4329874, 3104091, 3104091, 3104091, 3104091, 4329874, 4329874, 4329874, 4329874, 5874953, 3454926, 3357145, 2384710, 2166496]⟩]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 107313695733576162 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 ![5000000000000,1490000000000,0,0] 107313695733576162 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 107313695733576162 ≤ 109688551274017997 := by decide +kernel
end p_31_9_8_0_0_v

namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489506093514,0,0,331287375],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264828727826,11858653243,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148149444228,51996751959,8236773109,103513695],
![0,0,0,589700195],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,460556096356,0,1653758488],
![4904546064763,0,73177554368,0],
![44066497107542,0,0,0],
![0,865410316981,59216080374,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312828351225,100536561657,17294624966,547565355]
  | some i => match i.val with
    | 1 => ![440573235201,127914176041,17324639655,406542661]
    | 3 => ![440573235201,127914176041,17324639655,406542661]
    | 4 => ![440573235201,127914176041,17324639655,406542661]
    | 5 => ![1397962980393,100536561657,17294624966,517953138]
    | 7 => ![1472055102176,100849222760,17380978185,508083673]
    | 9 => ![1414459354593,100536561657,17294624966,512215874]
    | 10 => ![1529883309656,101338244843,18474232211,478231999]
    | 12 => ![1394607588747,100932827093,18339813551,519120102]
    | 13 => ![1822113215885,100536561657,17294624966,510501053]
    | 15 => ![1461524205247,100536561657,17294624966,510501053]
    | 16 => ![1677510576658,102033031270,18385910911,479958941]
    | 17 => ![1577940585254,100536561657,17294624966,510501053]
    | 18 => ![1739812818123,103682707826,20796928275,425131611]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 116373664, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3369642, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 116373664, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3369642, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 116373664, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3369642, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 88325987, 91816082, 122414205, 122414205, 122414205, 122414205, 91816082, 91816082, 91816082, 91816082, 67638297, 113063506, 116373664, 161005508, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3499663, 3499663, 3133639, 3499663, 3499663, 4506118, 4329874, 3200545, 3200545, 3200545, 3200545, 4329874, 4329874, 4329874, 4329874, 5946974, 3476588, 3369642, 2387273, 2169861]⟩,
⟨49888,100824244751,12854079627,0,0,0,0,[117736112, 117736112, 117736112, 117736112, 117736112, 117408153, 117408153, 126835085, 117408153, 117408153, 91939725, 92126631, 127422615, 127422615, 127422615, 127422615, 92126631, 92126631, 92126631, 92126631, 68791888, 113969260, 116475471, 161229257, 175525635],[3331502, 3331502, 3331502, 3331502, 3331502, 3340682, 3340682, 3076788, 3340682, 3340682, 4323630, 4314192, 3060341, 3060341, 3060341, 3060341, 4314192, 4314192, 4314192, 4314192, 5842285, 3445101, 3366792, 2383548, 2168702]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816083, 91816083, 91816083, 91816083, 67895144, 113265171, 116373664, 161055325, 175429710],[3474291, 3474291, 3474291, 3474291, 3474291, 3460897, 3460897, 3098978, 3460897, 3460897, 4465487, 4329874, 3169328, 3169328, 3169328, 3169328, 4329874, 4329874, 4329874, 4329874, 5923665, 3469577, 3369642, 2386444, 2169861]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 94760215, 95962508, 131331635, 131331635, 131331635, 131331635, 95962508, 95962508, 95962508, 95962508, 69692256, 114676193, 117732987, 161403891, 176710495],[3202027, 3202027, 3202027, 3202027, 3202027, 3231255, 3231255, 2892011, 3231255, 3231255, 4181712, 4130897, 2964184, 2964184, 2964184, 2964184, 4130897, 4130897, 4130897, 4130897, 5760576, 3420525, 3331589, 2380640, 2154394]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111541802, 111541802, 111541802, 111541802, 111541802, 112172935, 112172935, 124552381, 112172935, 112172935, 88162338, 94698049, 122187398, 122187398, 122187398, 122187398, 94698049, 94698049, 94698049, 94698049, 67586057, 113022488, 117163044, 160995375, 176590752],[3529487, 3529487, 3529487, 3529487, 3529487, 3507547, 3507547, 3140689, 3507547, 3507547, 4514382, 4184339, 3206894, 3206894, 3206894, 3206894, 4184339, 4184339, 4184339, 4184339, 5951715, 3478014, 3347544, 2387442, 2155840]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 113848898, 113848898, 126204921, 113848898, 113848898, 109013300, 91816083, 151085505, 151085505, 151085505, 151085505, 91816083, 91816083, 91816083, 91816083, 74242180, 116605968, 116373664, 162286389, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3449285, 3449285, 3094429, 3449285, 3449285, 3617387, 4329874, 2552439, 2552439, 2552439, 2552439, 4329874, 4329874, 4329874, 4329874, 5396584, 3363139, 3369642, 2365947, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 91426090, 91816082, 126710750, 126710750, 126710750, 126710750, 91816082, 91816082, 91816082, 91816082, 68627924, 113840521, 116373664, 161197455, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3449285, 3449285, 3094429, 3449285, 3449285, 4349568, 4329874, 3080269, 3080269, 3080269, 3080269, 4329874, 4329874, 4329874, 4329874, 5857165, 3449576, 3369642, 2384077, 2169861]⟩,
⟨48940,102007769215,12984237125,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 101960512, 95740629, 141310789, 141310789, 141310789, 141310789, 95740629, 95740629, 95740629, 95740629, 71990762, 116480889, 117660249, 161849707, 176641959],[2901896, 2901896, 2901896, 2901896, 2901896, 3150649, 3150649, 2901896, 3150649, 3150649, 3877391, 4140275, 2745083, 2745083, 2745083, 2745083, 4140275, 4140275, 4140275, 4140275, 5575774, 3366640, 3333625, 2373217, 2155222]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 97104137, 91816082, 134580161, 134580161, 134580161, 134580161, 91816082, 91816083, 91816082, 91816082, 70440492, 115263678, 116373664, 161549018, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3449285, 3449285, 3094429, 3449285, 3449285, 4082646, 4329874, 2892860, 2892860, 2892860, 2892860, 4329874, 4329874, 4329874, 4329874, 5699160, 3400714, 3369642, 2378224, 2169861]⟩,
⟨50132,103657049943,12230143399,0,0,0,0,[139151578, 139151578, 139151578, 139151578, 139151578, 135507769, 135507769, 150462455, 135507769, 135507769, 104999210, 104412418, 145522231, 145522231, 145522231, 145522231, 104412418, 104412418, 104412418, 104412418, 72960787, 117242515, 120503123, 162037852, 177453558],[2792490, 2792490, 2792490, 2792490, 2792490, 2872493, 2872493, 2562813, 2872493, 2872493, 3756930, 3777329, 2652618, 2652618, 2652618, 2652618, 3777329, 3777329, 3777329, 3777329, 5498570, 3345319, 3254043, 2370085, 2145421]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 84173668, 91816082, 116659354, 116659354, 116659354, 116659354, 91816082, 91816083, 91816083, 91816083, 66312778, 112022760, 116373664, 160748412, 175429710],[3756867, 3756867, 3756867, 3756867, 3756867, 3699721, 3699721, 3312518, 3699721, 3699721, 4740852, 4329874, 3361644, 3361644, 3361644, 3361644, 4329874, 4329874, 4329874, 4329874, 6067266, 3512768, 3369642, 2391554, 2169861]⟩]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 106947287024846388 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 ![5000000000000,1490000000000,0,0] 106947287024846388 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 106947287024846388 ≤ 109293541556271753 := by decide +kernel
end p_31_9_9_0_0_v

namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23240935290,481412546,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1649831591171,11936590695,8691267655,487757327],
![0,91534169324,4733838807,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,184047784067,0,454708155],
![9771123378535,287463020183,86791397363,820686944],
![0,0,0,125593026],
![40830829859250,791599318983,20376225239,0],
![18056788425802,0,25737613076,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039141240,100536561657,18196896892,460302066]
  | some i => match i.val with
    | 1 => ![440573356397,125518460068,17865309847,406453841]
    | 3 => ![440573356397,125518460068,17865309847,406453841]
    | 4 => ![440573356397,125518460068,17865309847,406453841]
    | 5 => ![1397963076840,100536561657,17835295428,482264553]
    | 7 => ![1468299414930,100552565546,18450055635,457571137]
    | 9 => ![1418053307538,100536561657,17851910715,474611815]
    | 10 => ![1529883406102,100632502912,18630419001,451370229]
    | 12 => ![1391099556449,100536561657,20900704924,484879004]
    | 13 => ![1577940681701,100536561657,17835295428,468238707]
    | 15 => ![1461523970554,100536561657,17835295428,468238707]
    | 16 => ![1605142794461,102082222689,19389177170,434130747]
    | 17 => ![1577940681701,100536561657,17835295428,468238707]
    | 18 => ![1750016875937,103283713734,22876828280,403167432]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815983, 139745719, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 188310127, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 143815982, 139745719, 167994968, 182896826],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 2014321, 3438806, 1744178, 1744178, 1744178, 1744178, 3438806, 3438806, 3438806, 3438806, 5111815, 2690080, 2779446, 2270900, 2079690]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 170456466, 116361187, 218204570, 218204570, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 143835503, 140470498, 168207375, 183579729],[3339910, 3339910, 3339910, 3339910, 3339910, 3082521, 3082521, 2814485, 3082521, 3082521, 2229916, 3369991, 1712035, 1712035, 1712035, 1712035, 3369991, 3369991, 3369991, 3369991, 5036075, 2689651, 2763533, 2267363, 2071443]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 170456466, 114210102, 170456466, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 143815983, 139765308, 168055638, 182915283],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 2229916, 3436728, 2229916, 1742291, 1742291, 1742291, 3436728, 3436728, 3436728, 3436728, 5090181, 2690080, 2779016, 2269889, 2079467]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 170456466, 219608864, 170456466, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 143933007, 140651751, 168393351, 183750509],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 1936623, 3354514, 2229916, 1700472, 2229916, 2229916, 3354514, 3354514, 3354514, 3354514, 4969761, 2687510, 2759553, 2264267, 2069381]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 170456466, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 143815982, 143360076, 167974240, 184155020],[3539242, 3539242, 3539242, 3539242, 3539242, 3202474, 3202474, 2470020, 3202474, 3202474, 2229916, 3373191, 1747315, 1747315, 2229916, 1747315, 3373191, 3373191, 3373191, 3373191, 5119205, 2690080, 2700089, 2271245, 2064496]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150348, 114150348, 81083546, 143815983, 139745719, 168538478, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 2229916, 1743215, 1743215, 2229916, 3438805, 3438805, 3438806, 3438806, 4924602, 2690080, 2779446, 2261850, 2079690]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 143815982, 139745719, 168186914, 182896826],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 1976885, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5043371, 2690080, 2779446, 2267704, 2079690]⟩,
⟨48940,102056948831,12974007224,0,0,0,0,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 170456466, 119738509, 224914226, 170456466, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 145701309, 141577687, 168620625, 184622947],[3033524, 3033524, 3033524, 3033524, 3033524, 2900640, 2900640, 2664016, 2900640, 2900640, 2229916, 3275447, 1656791, 2229916, 1656791, 1656791, 3275447, 3275447, 3275447, 3275447, 4899417, 2648686, 2739223, 2260483, 2058846]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 143815983, 139745719, 168538478, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2690080, 2779446, 2261850, 2079690]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 170456466, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 147080120, 145689851, 169058126, 185052098],[2774572, 2774572, 2774572, 2774572, 2774572, 2724087, 2724087, 2229916, 2724087, 2724087, 2229916, 3070138, 1583290, 1583290, 1583290, 1583290, 3070138, 3070138, 3070138, 3070138, 4765289, 2619128, 2648937, 2253198, 2053664]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171801, 191337800, 115450762, 216860215, 170456466, 170456466, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 143815982, 140172034, 168182430, 183298509],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 1977759, 3395477, 1723103, 2229916, 2229916, 1723103, 3395477, 3395477, 3395477, 3395477, 5044970, 2690080, 2770086, 2267778, 2074839]⟩]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 119072716770489038 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 ![5000000000000,1490000000000,0,0] 119072716770489038 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 119072716770489038 ≤ 121447572310930873 := by decide +kernel
end p_3_1_0_0_0_v

namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![835028373784,6940473823,5107206986,576740978],
![0,75219487080,5560386124,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,236572812150,0,1513812977],
![8995101789320,247982408387,80518954213,0],
![41820983067241,0,0,0],
![0,799769760556,29556251970,0],
![18056788425802,0,24771481879,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302865927,111502783733,19932413319,429764513]
  | some i => match i.val with
    | 1 => ![440573356397,119769339691,19162783360,406453821]
    | 3 => ![440573356397,119769339691,19162783360,406453821]
    | 4 => ![440573356397,119769339691,19162783360,406453821]
    | 5 => ![1844331396600,110319886143,19132768942,446731128]
    | 7 => ![1867170747049,110319886143,19132768942,446731128]
    | 9 => ![1699940461789,110319886143,21264071778,477165971]
    | 10 => ![2018200471945,110319886143,19132768942,446731128]
    | 12 => ![1927502699943,111515335112,22294660260,421997551]
    | 13 => ![2260481634012,110319886143,19132768942,446731128]
    | 15 => ![1948989014581,110319886143,19132768942,446731128]
    | 16 => ![2219804799293,114262016023,22604615031,373793484]
    | 17 => ![2102605932035,110319886143,19132768942,446731128]
    | 18 => ![2449379884093,117310447066,26724329350,342393374]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 156591633, 107168382, 170456466, 170456466, 178204269, 178204269, 107168382, 107168382, 107168382, 107168382, 77313856, 133850054, 130061845, 168453964, 182896826],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 2460763, 3681522, 2229916, 2229916, 2136356, 2136356, 3681522, 3681522, 3681522, 3681522, 5178727, 2908890, 2992063, 2263257, 2079690]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985281, 123985280, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 157705592, 107168382, 170456466, 179471976, 179471976, 179471976, 107168382, 107168382, 107168382, 107168382, 77669459, 133850054, 130061845, 168522936, 182896826],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 2442216, 3681522, 2229916, 2121047, 2121047, 2121047, 3681522, 3681522, 3681522, 3681522, 5154134, 2908890, 2992063, 2262109, 2079690]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 149549167, 107168382, 170189808, 170189808, 170189808, 170189808, 107168382, 107168382, 107168382, 107168382, 75065733, 133850055, 132574926, 168017921, 184191172],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 2578019, 3681522, 2234356, 2234356, 2234356, 2234356, 3681522, 3681522, 3681522, 3681522, 5334209, 2908890, 2936886, 2270517, 2064060]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 165071844, 107168382, 170456466, 170456466, 170456466, 170456466, 107168382, 107168382, 107168382, 107168382, 80020942, 133850054, 130061845, 168979027, 182896826],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2319569, 3681522, 2229916, 2229916, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 4991503, 2908890, 2992063, 2254515, 2079690]⟩,
⟨51784,111487797850,11010113042,0,0,0,0,[127991470, 127991470, 127991470, 127991470, 127991470, 136472263, 136472263, 162694964, 136472263, 136472263, 160648181, 118540445, 182820698, 182820698, 170456466, 182820698, 118540445, 118540445, 118540445, 118540445, 78608803, 135308208, 133789951, 168705131, 184759941],[3044416, 3044416, 3044416, 3044416, 3044416, 2851317, 2851317, 2359144, 2851317, 2851317, 2393222, 3308985, 2080609, 2080609, 2229916, 2080609, 3308985, 3308985, 3308985, 3308985, 5089168, 2876875, 2910209, 2259076, 2057192]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 176888747, 107168382, 201302772, 170456466, 201302772, 201302772, 107168382, 107168382, 107168382, 107168382, 83793178, 133850054, 130061845, 169710686, 182896826],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2152242, 3681522, 1857425, 2229916, 1857425, 1857425, 3681522, 3681522, 3681522, 3681522, 4763477, 2908890, 2992063, 2242333, 2079690]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 161696154, 107168382, 170456466, 184013311, 184013311, 170456466, 107168382, 107168382, 107168382, 107168382, 78943341, 133850054, 130061845, 168770017, 182896826],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 2375774, 3681522, 2229916, 2066208, 2066208, 2229916, 3681522, 3681522, 3681522, 3681522, 5066031, 2908890, 2992063, 2257995, 2079690]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 174904794, 119655124, 170456466, 170456466, 199044996, 199044996, 119655124, 119655124, 119655124, 119655124, 83159853, 138062814, 134155376, 169587847, 185490521],[2613783, 2613783, 2613783, 2613783, 2613783, 2525616, 2525616, 2321484, 2525616, 2525616, 2176199, 3277781, 2229916, 2229916, 1884689, 1884689, 3277781, 3277781, 3277781, 3277781, 4801137, 2816395, 2902186, 2244378, 2048369]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 169188586, 107168382, 192539842, 192539842, 170456466, 192539842, 107168383, 107168382, 107168383, 107168383, 81335104, 133850054, 130061845, 169233921, 182896826],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2251026, 3681522, 1963244, 1963244, 2229916, 1963244, 3681522, 3681522, 3681522, 3681522, 4909643, 2908890, 2992063, 2250271, 2079690]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 170456466, 134470684, 211787616, 170456466, 211787616, 211787616, 134470684, 134470684, 134470684, 134470684, 86734264, 142376818, 139012364, 170281135, 186064321],[2359966, 2359966, 2359966, 2359966, 2359966, 2313453, 2313453, 1933287, 2313453, 2313453, 2229916, 2895263, 1764868, 2229916, 1764868, 1764868, 2895263, 2895263, 2895263, 2895263, 4588589, 2721678, 2795547, 2232835, 2041440]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 158882589, 109948041, 180811421, 180811421, 180811421, 180811421, 109948041, 109948041, 109948041, 109948041, 78045184, 134787852, 130973101, 168595812, 183755431],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 2422619, 3584892, 2104873, 2104873, 2104873, 2104873, 3584892, 3584892, 3584892, 3584892, 5128148, 2888300, 2972056, 2260896, 2069322]⟩]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 121537438028475452 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 ![5000000000000,1490000000000,0,0] 121537438028475452 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 121537438028475452 ≤ 123984124299758651 := by decide +kernel
end p_9_0_0_0_0_v

namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![818098972924,0,0,247888745],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![366744802578,13395519848,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![922915339631,5546804163,4273334585,0],
![0,76779884988,6441820033,556330112],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,484555220537,0,1374929166],
![8995101789320,0,80518954213,0],
![41820983067241,0,0,139492815],
![0,799769760556,29798991636,0],
![18056788425802,0,24528742212,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1740650290977,110311190104,19085207434,496233515]
  | some i => match i.val with
    | 1 => ![440573356397,119980085292,19115221852,406453752]
    | 3 => ![440573356397,119980085292,19115221852,406453752]
    | 4 => ![440573356397,119980085292,19115221852,406453752]
    | 5 => ![1844331378707,110311190104,19085207434,472390618]
    | 7 => ![1867170729156,110311190104,19085207434,467139101]
    | 9 => ![1864421940545,110311190104,19266780101,467770578]
    | 10 => ![2018200454053,110477918353,19085207434,467139101]
    | 12 => ![1931334129416,111476865959,22211743933,452383321]
    | 13 => ![2434602026311,110311190104,19085207434,467139101]
    | 15 => ![1948988996689,110311190104,19085207434,467139101]
    | 16 => ![2293002509000,113207929576,21854559965,405737156]
    | 17 => ![2102605914143,110319886143,19132768546,465488853]
    | 18 => ![2428080565896,118143296294,26958667513,367803523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[83579282, 83579282, 83579282, 83579282, 83579282, 90219102, 90219102, 107932151, 90219102, 90219102, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[4776196, 4776196, 4776196, 4776196, 4776196, 4410519, 4410519, 3654971, 4410519, 4410519, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,110283941767,12905731940,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 122726252, 122726252, 139271728, 122726252, 122726252, 152855847, 107168382, 173952873, 170456466, 173952873, 173952873, 107168382, 107168382, 107168383, 107168383, 76121304, 133850054, 130061845, 168222658, 182896826],[3199020, 3199020, 3199020, 3199020, 3199020, 3191809, 3191809, 2789852, 3191809, 3191809, 2522964, 3681522, 2187695, 2229916, 2187695, 2187695, 3681522, 3681522, 3681522, 3681522, 5261205, 2908890, 2992063, 2267109, 2079690]⟩,
⟨49888,110283941767,10804653884,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 123993959, 123993959, 139271728, 123993959, 123993959, 153969806, 107168382, 175220580, 175220580, 175220580, 175220580, 107168382, 107168382, 107168382, 107168382, 76476907, 133850054, 130061845, 168291630, 182896826],[3156564, 3156564, 3156564, 3156564, 3156564, 3156322, 3156322, 2789852, 3156322, 3156322, 2504416, 3681522, 2172386, 2172386, 2172386, 2172386, 3681522, 3681522, 3681522, 3681522, 5236611, 2908890, 2992063, 2265960, 2079690]⟩,
⟨53272,110283941767,13923015806,0,0,0,0,[123802736, 123802736, 123802736, 123802736, 123802736, 123841372, 123841372, 140596761, 123841372, 123841372, 153835725, 107168383, 175067993, 175067993, 170456466, 170456466, 107168382, 107168383, 107168383, 107168383, 76434105, 133850054, 130275913, 168283329, 183098525],[3161675, 3161675, 3161675, 3161675, 3161675, 3160593, 3160593, 2760760, 3160593, 3160593, 2506649, 3681522, 2174229, 2174229, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5239572, 2908890, 2987363, 2266098, 2077254]⟩,
⟨58946,110450630011,16446549679,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 161336058, 107168382, 170456466, 183603515, 183603515, 183603515, 107168382, 107168382, 107168382, 107168382, 78828390, 133850054, 130061845, 168747721, 182896826],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 2381769, 3681522, 2229916, 2071156, 2071156, 2071156, 3681522, 3681522, 3681522, 3681522, 5073981, 2908890, 2992063, 2258366, 2079690]⟩,
⟨51784,111449337927,11018694270,0,0,0,0,[128245895, 128245895, 128245895, 128245895, 128245895, 127555352, 127555352, 152598764, 127555352, 127555352, 157099273, 118413299, 178781972, 170456466, 170456466, 178781972, 118413299, 118413299, 118413299, 118413299, 77475907, 135271892, 133748269, 168485395, 184578077],[3037294, 3037294, 3037294, 3037294, 3037294, 3056625, 3056625, 2527244, 3056625, 3056625, 2452311, 3312545, 2129380, 2229916, 2229916, 2129380, 3312545, 3312545, 3312545, 3312545, 5167520, 2877672, 2911125, 2262734, 2059388]⟩,
⟨46746,110283941767,8755326128,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 124143804, 124143804, 139271728, 124143804, 124143804, 170456466, 107168382, 201302772, 201302772, 201302772, 170456466, 107168382, 107168382, 107168383, 107168382, 85311626, 133850054, 130061845, 170005202, 182896826],[2789852, 2789852, 2789852, 2789852, 2789852, 3152127, 3152127, 2789852, 3152127, 3152127, 2229916, 3681522, 1857425, 1857425, 1857425, 2229916, 3681522, 3681522, 3681522, 3681522, 4673185, 2908890, 2992063, 2237430, 2079690]⟩,
⟨49416,110283941767,10638195006,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 124143804, 124143804, 139271728, 124143804, 124143804, 157960367, 107168383, 170456466, 179761915, 170456466, 179761915, 107168383, 107168383, 107168383, 107168383, 77750789, 133850054, 130061845, 168538711, 182896826],[3006194, 3006194, 3006194, 3006194, 3006194, 3152127, 3152127, 2789852, 3152127, 3152127, 2437974, 3681522, 2229916, 2117546, 2229916, 2117546, 3681522, 3681522, 3681522, 3681522, 5148509, 2908890, 2992063, 2261846, 2079690]⟩,
⟨48940,113179986189,10660292912,0,0,0,0,[152261674, 152261674, 152261674, 152261674, 152261674, 147629834, 147629834, 159483324, 147629834, 147629834, 174739119, 117128774, 198856454, 198856454, 170456466, 198856454, 117128774, 117128774, 117128774, 117128774, 83106966, 137210478, 133327162, 169577589, 185482031],[2532856, 2532856, 2532856, 2532856, 2532856, 2609976, 2609976, 2412617, 2609976, 2609976, 2178200, 3348503, 1886966, 1886966, 2229916, 1886966, 3348503, 3348503, 3348503, 3348503, 4804282, 2835109, 2920370, 2244549, 2048472]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 124392940, 124392940, 139618808, 124392940, 124392940, 165452799, 107339426, 188288445, 188288445, 188288445, 188288445, 107339426, 107339426, 107339426, 107339426, 80142552, 133860662, 130117919, 169002615, 182949659],[2782232, 2782232, 2782232, 2782232, 2782232, 3145153, 3145153, 2782232, 3145153, 3145153, 2313226, 3675576, 2014582, 2014582, 2014582, 2014582, 3675576, 3675576, 3675576, 3675576, 4983092, 2908657, 2990832, 2254122, 2079052]⟩,
⟨50132,118114168703,9076924208,0,0,0,0,[161231230, 161231230, 161231230, 161231230, 161231230, 155127371, 155127371, 185584100, 155127371, 155127371, 181327354, 135484467, 206353992, 206353992, 206353992, 170456466, 135484467, 135484467, 135484467, 135484467, 85210088, 143403297, 139344713, 169985508, 185819645],[2383515, 2383515, 2383515, 2383515, 2383515, 2485143, 2485143, 2047239, 2485143, 2485143, 2098642, 2873005, 1809606, 1809606, 1809606, 2229916, 2873005, 2873005, 2873005, 2873005, 4679223, 2699140, 2788250, 2237757, 2044395]⟩,
⟨45067,110283941767,10752507906,0,0,0,0,[115583958, 115583958, 115583958, 115583958, 115583958, 116971401, 116971401, 139271728, 116971401, 116971401, 147798945, 107168382, 168198022, 168198022, 168198022, 168198022, 107168382, 107168382, 107168382, 107168382, 74507021, 133850054, 130061845, 167909554, 182896826],[3391748, 3391748, 3391748, 3391748, 3391748, 3352909, 3352909, 2789852, 3352909, 3352909, 2607160, 3681522, 2267519, 2267519, 2267519, 2267519, 3681522, 3681522, 3681522, 3681522, 5375506, 2908890, 2992063, 2272322, 2079690]⟩]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 120282683082763221 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 ![5000000000000,1490000000000,0,0] 120282683082763221 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 120282683082763221 ≤ 122628937614188586 := by decide +kernel
end p_9_1_1_0_0_v

namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41131595872,7417756723,707323748],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2163045605124,521353440510,0,453564023],
![7449438404693,0,79449078809,1045810117],
![1090369184100,0,0,0],
![42549315632876,803999905612,33925833049,0],
![18009515347122,0,24268686186,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302880605,111502783733,19932413319,460123894]
  | some i => match i.val with
    | 1 => ![440573279557,119769339691,19162783360,406454544]
    | 3 => ![440573279557,119769339691,19162783360,406454544]
    | 4 => ![440573279557,119769339691,19162783360,406454544]
    | 5 => ![1844331411277,110319886143,19132768770,471029678]
    | 7 => ![1867170761726,110319886143,19132768770,465726790]
    | 9 => ![1699940384949,110319886143,21264071342,504552274]
    | 10 => ![2018200486623,110319886143,19132768770,446730856]
    | 12 => ![1923808100309,111669627323,22339342337,452577539]
    | 13 => ![2434545102895,110319886143,19132768770,446730856]
    | 15 => ![1948989029259,110319886143,19132768770,446730856]
    | 16 => ![2313387176853,113085863534,21678215031,389618778]
    | 17 => ![2102605615573,110319886143,19132768770,446730856]
    | 18 => ![2449379819313,117310447066,26724329762,342393374]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 124969068, 165988896, 182393695],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3129025, 2304300, 2085766]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 124969068, 165988896, 182393695],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3129025, 2304300, 2085766]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 83563877, 95481129, 95097288, 95097288, 95097288, 95097288, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 124969068, 165988896, 182393695],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 4777112, 4151242, 4167465, 4167465, 4167465, 4167465, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3129025, 2304300, 2085766]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 115864342, 95481128, 131855834, 131855834, 131855834, 131855834, 95481129, 95481128, 95481128, 95481128, 70664578, 120660071, 124969068, 167988820, 182393695],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 3383899, 4151242, 2952675, 2952675, 2952675, 2952675, 4151242, 4151242, 4151242, 4151242, 5681325, 3249649, 3129025, 2271002, 2085766]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618809, 128920450, 128920450, 116978301, 95481128, 133123541, 133123541, 133123541, 133123541, 95481128, 95481128, 95481128, 95481128, 71020181, 120889951, 124969068, 168057792, 182393695],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 3352716, 4151242, 2924841, 2924841, 2924841, 2924841, 4151242, 4151242, 4151242, 4151242, 5653023, 3243214, 3129025, 2269854, 2085766]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68416455, 119206769, 127482148, 167552777, 183688041],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5876355, 3290333, 3058674, 2278262, 2070135]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920450, 124344553, 95481128, 141506476, 141506476, 141506476, 141506476, 95481128, 95481129, 95481129, 95481128, 73371664, 122410070, 124969068, 168513883, 182393695],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 3146507, 4151242, 2740787, 2740787, 2740787, 2740787, 4151242, 4151242, 4151242, 4151242, 5465869, 3200660, 3129025, 2262260, 2085766]⟩,
⟨51784,111642053040,10975695423,0,0,0,0,[127746136, 127746136, 127746136, 127746136, 127746136, 136267191, 136267191, 163021031, 136267191, 136267191, 119740689, 100356340, 136267191, 136267191, 136267191, 136267191, 100356340, 100356340, 100356340, 100356340, 71902001, 121460005, 128749852, 168228829, 184247576],[3051284, 3051284, 3051284, 3051284, 3051284, 2855820, 2855820, 2353715, 2855820, 2855820, 3275386, 3945192, 2855820, 2855820, 2855820, 2855820, 3945192, 3945192, 3945192, 3945192, 5582839, 3227256, 3023187, 2267006, 2063379]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 144651155, 95481128, 164615777, 164615777, 164615777, 164615777, 95481128, 95481128, 95481128, 95481128, 79854015, 126600594, 124969068, 169771192, 182393695],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2671743, 4151242, 2327163, 2327163, 2327163, 2327163, 4151242, 4151242, 4151242, 4151242, 5003048, 3083352, 3129025, 2241326, 2085766]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 120968862, 95481128, 137664876, 137664876, 137664876, 137664876, 95481128, 95481128, 95481128, 95481128, 72294063, 121713454, 124969068, 168304873, 182393695],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 3241005, 4151242, 2825132, 2825132, 2825132, 2825132, 4151242, 4151242, 4151242, 4151242, 5551635, 3220161, 3129025, 2265740, 2085766]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282, 153615282, 153615282, 153615282, 153615282, 146436572, 146436572, 158194253, 146436572, 146436572, 138741853, 104635214, 157890879, 157890879, 157890879, 157890879, 104635214, 104635214, 104635214, 104635214, 77967625, 125381135, 127970054, 169405310, 185221290],[2510319, 2510319, 2510319, 2510319, 2510319, 2632542, 2632542, 2434080, 2632542, 2632542, 2801486, 3769584, 2439131, 2439131, 2439131, 2439131, 3769584, 3769584, 3769584, 3769584, 5133512, 3117489, 3045016, 2247418, 2051620]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 128461294, 95481128, 146191406, 146191406, 146191406, 146191406, 95481128, 95481128, 95481128, 95481128, 74685826, 123259612, 124969068, 168768776, 182393695],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 3031264, 4151242, 2637925, 2637925, 2637925, 2637925, 4151242, 4151242, 4151242, 4151242, 5361275, 3176879, 3129025, 2258016, 2085766]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570, 162645570, 162645570, 162645570, 162645570, 165439181, 165439181, 195020559, 165439181, 165439181, 145374696, 115389175, 165439181, 165439181, 165439181, 165439181, 115389175, 115389175, 115389175, 115389175, 80084986, 126749906, 133919587, 169815991, 185561190],[2359966, 2359966, 2359966, 2359966, 2359966, 2313453, 2313453, 1933287, 2313453, 2313453, 2655857, 3397201, 2313453, 2313453, 2313453, 2313453, 3397201, 3397201, 3397201, 3397201, 4987074, 3079172, 2907363, 2240580, 2047516]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 98260787, 134462985, 134462985, 134462985, 134462985, 98260787, 98260787, 98260787, 98260787, 71395906, 121132839, 125880324, 168130668, 183252301],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 3319767, 4033760, 2895432, 2895432, 2895432, 2895432, 4033760, 4033760, 4033760, 4033760, 5623119, 3236415, 3103515, 2268640, 2075397]⟩]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 116997528345043380 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 ![5000000000000,1490000000000,0,0] 116997528345043380 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 116997528345043380 ≤ 119444214616326579 := by decide +kernel
end p_9_8_8_0_0_v

namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327325,13560995357,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360444920457,3527890788,9213457521,0],
![0,60663060537,0,632329873],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324622,498085859017,0,1472732539],
![8391580899205,0,75633210980,0],
![42590964193411,0,0,159057570],
![0,569135468727,60715174177,0],
![18056788425802,235168604183,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829812918361,110216501589,19085207435,458115405]
  | some i => match i.val with
    | 1 => ![440573356397,119980085292,19115221852,406453821]
    | 3 => ![440573356397,119980085292,19115221852,406453821]
    | 4 => ![440573356397,119980085292,19115221852,406453821]
    | 5 => ![1844331396600,110216501589,19085207435,458115405]
    | 7 => ![1867170747049,110288878722,19085207435,449524459]
    | 9 => ![1787827415798,110216501589,20183326921,467770578]
    | 10 => ![2018200471945,110312442844,19085207435,447854384]
    | 12 => ![1903342466557,112518566065,22550267767,442206768]
    | 13 => ![2434602044204,110302954610,19085207435,447854384]
    | 15 => ![1948989014581,110302954610,19085207435,447854384]
    | 16 => ![2301801273725,112901651586,21767431644,387729252]
    | 17 => ![2102605932035,110319886143,19132768547,445847493]
    | 18 => ![2471801664029,116433717197,26477645096,351347303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100167, 122531294, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 90219102, 90219102, 107932151, 90219102, 90219102, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 129157959, 101767890, 146984224, 146984224, 146984224, 146984224, 101767890, 101767890, 101767890, 101767890, 74722124, 126100166, 122531294, 168453964, 182896826],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 3011909, 3885533, 2620725, 2620725, 2620725, 2620725, 3885533, 3885533, 3885533, 3885533, 5358386, 3097361, 3197267, 2263257, 2079690]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128245355, 128245355, 139271728, 128245355, 128245355, 130271918, 101767890, 148251930, 148251930, 148251930, 148251930, 101767890, 101767890, 101767890, 101767890, 75077727, 126100166, 122531294, 168522936, 182896826],[3156564, 3156564, 3156564, 3156564, 3156564, 3037309, 3037309, 2789852, 3037309, 3037309, 2987451, 3885533, 2599618, 2599618, 2599618, 2599618, 3885533, 3885533, 3885533, 3885533, 5333380, 3097361, 3197267, 2262109, 2079690]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 126402051, 101767890, 143847948, 143847948, 143847948, 143847948, 101767891, 101767891, 101767891, 101767891, 73842373, 126100166, 123825935, 168283329, 184116666],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 3088910, 3885533, 2689378, 2689378, 2689378, 2689378, 3885533, 3885533, 3885533, 3885533, 5428405, 3097361, 3161025, 2266098, 2064960]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139271728, 128920451, 128920451, 137638170, 101767891, 156634866, 156634866, 156634866, 156634866, 101767891, 101767891, 101767891, 101767891, 77429210, 126100166, 122531294, 168979027, 182896826],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 2825719, 3885533, 2460044, 2460044, 2460044, 2460044, 3885533, 3885533, 3885533, 3885533, 5170749, 3097361, 3197267, 2254515, 2079690]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169, 126387169, 126387169, 126387169, 126387169, 130253063, 130253063, 155826127, 130253063, 130253063, 132036131, 114230227, 150259638, 150259638, 150259638, 150259638, 114230227, 114230227, 114230227, 114230227, 75640905, 130304693, 126616824, 168632170, 184699555],[3089327, 3089327, 3089327, 3089327, 3089327, 2987865, 2987865, 2473509, 2987865, 2987865, 2948716, 3436029, 2566190, 2566190, 2566190, 2566190, 3436029, 3436029, 3436029, 3436029, 5294430, 2986731, 3082898, 2260290, 2057921]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128648619, 128648619, 139271728, 128648619, 128648619, 157947545, 101767891, 179747323, 179747323, 179747323, 179747323, 101767891, 101767891, 101767891, 101767891, 83912446, 126100167, 122531294, 170236508, 182896826],[2789852, 2789852, 2789852, 2789852, 2789852, 3026020, 3026020, 2789852, 3026020, 3026020, 2438188, 3885533, 2117722, 2117722, 2117722, 2117722, 3885533, 3885533, 3885533, 3885533, 4756385, 3097361, 3197267, 2233578, 2079690]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128648619, 128648619, 139271728, 128648619, 128648619, 134262479, 101767890, 152793265, 152793265, 152793265, 152793265, 101767890, 101767890, 101767890, 101767890, 76351609, 126100166, 122531294, 168770017, 182896826],[3006194, 3006194, 3006194, 3006194, 3006194, 3026020, 3026020, 2789852, 3026020, 3026020, 2899835, 3885533, 2524006, 2524006, 2524006, 2524006, 3885533, 3885533, 3885533, 3885533, 5245277, 3097361, 3197267, 2257995, 2079690]⟩,
⟨48940,112873781688,10723986822,0,0,0,0,[152845925, 152845925, 152845925, 152845925, 152845925, 147041271, 147041271, 158847504, 147041271, 147041271, 151470370, 111414946, 172376174, 172376174, 172376174, 172376174, 111414946, 111414946, 111414946, 111414946, 81844777, 129354877, 125693890, 169835465, 185695463],[2523129, 2523129, 2523129, 2523129, 2523129, 2619775, 2619775, 2423203, 2619775, 2619775, 2546032, 3533897, 2206734, 2206734, 2206734, 2206734, 3533897, 3533897, 3533897, 3533897, 4879336, 3007585, 3108734, 2240256, 2045894]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129133696, 129133696, 139618808, 129133696, 129133696, 141754911, 101938934, 161319796, 161319796, 161319796, 161319796, 101938934, 101938934, 101938934, 101938934, 78743372, 126157873, 122587367, 169233921, 182949659],[2782232, 2782232, 2782232, 2782232, 2782232, 3012441, 3012441, 2782232, 3012441, 3012441, 2735332, 3878303, 2382040, 2382040, 2382040, 2382040, 3878303, 3878303, 3878303, 3878303, 5079861, 3095746, 3195697, 2250271, 2079052]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427, 164134427, 164134427, 164134427, 164134427, 161805512, 161805512, 193220375, 161805512, 161805512, 159761895, 125332671, 181812087, 181812087, 170456466, 181812087, 125332671, 125332671, 125332671, 125332671, 84491630, 135069784, 131247054, 170348846, 186120362],[2335177, 2335177, 2335177, 2335177, 2335177, 2373953, 2373953, 1955026, 2373953, 2373953, 2407979, 3118846, 2092789, 2092789, 2229916, 2092789, 3118846, 3118846, 3118846, 3118846, 4721945, 2882110, 2966041, 2231708, 2040763]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171801, 139271728, 126171802, 126171801, 128449845, 101767890, 146178377, 146178377, 146178377, 146178377, 101767891, 101767891, 101767891, 101767891, 74496078, 126100166, 122531294, 168410120, 182896826],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 3031585, 3885533, 2638211, 2638211, 2638211, 2638211, 3885533, 3885533, 3885533, 3885533, 5376377, 3097361, 3197267, 2263987, 2079690]⟩]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 118501500628681116 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 ![5000000000000,1490000000000,0,0] 118501500628681116 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 118501500628681116 ≤ 120876356169122951 := by decide +kernel
end p_9_9_0_0_0_v

namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443339327326,13576516174,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8669885791,7465318232,706548600],
![0,32557651338,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,314537286209,0,454339171],
![7449438404693,1010816059913,77794273054,1045034968],
![1093209347119,0,1679052793,0],
![42546475469858,0,33901727552,0],
![18009515347122,0,24268544646,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1829812933036,110200980773,19085207260,475174972]
  | some i => match i.val with
    | 1 => ![440573279556,119980085292,19115221852,406454544]
    | 3 => ![440573279556,119980085292,19115221852,406454544]
    | 4 => ![440573279556,119980085292,19115221852,406454544]
    | 5 => ![1844331411275,110200980773,19085207260,471804827]
    | 7 => ![1867170761724,110200980773,19085207260,466501939]
    | 9 => ![1787827430474,110200980773,20183326746,484922759]
    | 10 => ![2018200486621,110296922028,19085207260,447503247]
    | 12 => ![1944389171096,110792472180,21726902438,448573989]
    | 13 => ![2434602058879,110290391514,19085207260,447503247]
    | 15 => ![1948989029257,110290391514,19085207260,447505829]
    | 16 => ![2315226018067,113115099156,21634790913,390571978]
    | 17 => ![2102605615571,110319886143,19132768372,445496611]
    | 18 => ![2472098058323,116422130938,26474384904,351306889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 124997654, 165988896, 182393695],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3128224, 2304300, 2085766]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219102, 90219102, 107932151, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 124997654, 165988896, 182393695],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3128224, 2304300, 2085766]⟩,
⟨66736,119950516977,19109559587,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 90219103, 90219103, 107932151, 90219103, 90219103, 79277319, 95481129, 90219103, 90219103, 90219103, 90219103, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 124997654, 165988896, 182393695],[5097163, 5097163, 5097163, 5097163, 5097163, 4410519, 4410519, 3654971, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3128224, 2304300, 2085766]⟩,
⟨53888,110173758880,12930174289,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 126171802, 126171802, 139271728, 126171802, 126171802, 111577784, 95481128, 126977649, 126977649, 126977649, 126977649, 95481128, 95481128, 95481128, 95481128, 70664578, 120660071, 124997654, 167988820, 182393695],[3199020, 3199020, 3199020, 3199020, 3199020, 3095356, 3095356, 2789852, 3095356, 3095356, 3528237, 4151242, 3072797, 3072797, 3072797, 3072797, 4151242, 4151242, 4151242, 4151242, 5681325, 3249649, 3128224, 2271002, 2085766]⟩,
⟨49888,110173758880,10828524801,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 126171801, 126171801, 139271728, 126171801, 126171801, 112691742, 95481128, 128245355, 128245355, 128245355, 128245355, 95481128, 95481128, 95481128, 95481128, 71020181, 120889951, 124997654, 168057792, 182393695],[3156564, 3156564, 3156564, 3156564, 3156564, 3095356, 3095356, 2789852, 3095356, 3095356, 3489512, 4151242, 3037309, 3037309, 3037309, 3037309, 4151242, 4151242, 4151242, 4151242, 5653023, 3243214, 3128224, 2269854, 2085766]⟩,
⟨53272,110173758880,13946243781,0,0,0,0,[118716648, 118716648, 118716648, 118716648, 118716648, 123841372, 123841372, 147285275, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 69784827, 120091355, 126292296, 167818185, 183613535],[3304053, 3304053, 3304053, 3304053, 3304053, 3160593, 3160593, 2615713, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5752175, 3265570, 3091983, 2273843, 2071035]⟩,
⟨58946,110269677115,16486596119,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920450, 139271728, 128920451, 128920451, 120057994, 95481128, 136628290, 136628290, 136628290, 136628290, 95481128, 95481128, 95481128, 95481128, 73371664, 122410070, 124997654, 168513883, 182393695],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2789852, 3018411, 3018411, 3266504, 4151242, 2847891, 2847891, 2847891, 2847891, 4151242, 4151242, 4151242, 4151242, 5465869, 3200660, 3128224, 2262260, 2085766]⟩,
⟨51784,110765108363,11171360461,0,0,0,0,[129112783, 129112783, 129112783, 129112783, 129112783, 132531369, 132531369, 158551741, 132531369, 132531369, 116457948, 97617572, 132531369, 132531369, 132531369, 132531369, 97617572, 97617572, 97617572, 97617572, 72222443, 121667155, 128112468, 168290982, 184299016],[3013027, 3013027, 3013027, 3013027, 3013027, 2937843, 2937843, 2428128, 2937843, 2937843, 3367282, 4060946, 2937843, 2937843, 2937843, 2937843, 4060946, 4060946, 4060946, 4060946, 5557335, 3221457, 3041029, 2265971, 2062758]⟩,
⟨46746,110263148168,8759809025,0,0,0,0,[139271728, 139271728, 139271728, 139271728, 139271728, 128733356, 128733356, 139271728, 128733356, 128733356, 140367370, 95481128, 159740748, 159740748, 159740748, 159740748, 95481128, 95481128, 95481128, 95481128, 79854900, 126601166, 124997654, 169771364, 182393695],[2789852, 2789852, 2789852, 2789852, 2789852, 3023648, 3023648, 2789852, 3023648, 3023648, 2765797, 4151242, 2408331, 2408331, 2408331, 2408331, 4151242, 4151242, 4151242, 4151242, 5002987, 3083336, 3128224, 2241323, 2085766]⟩,
⟨49416,110263148168,10642673929,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128733356, 128733356, 139271728, 128733356, 128733356, 116682304, 95481128, 132786690, 132786690, 132786690, 132786690, 95481128, 95481128, 95481128, 95481128, 72294063, 121713454, 124997654, 168304873, 182393695],[3006194, 3006194, 3006194, 3006194, 3006194, 3023648, 3023648, 2789852, 3023648, 3023648, 3361002, 4151242, 2932237, 2932237, 2932237, 2932237, 4151242, 4151242, 4151242, 4151242, 5551635, 3220161, 3128224, 2265740, 2085766]⟩,
⟨48940,113087178043,10679598029,0,0,0,0,[153737383, 153737383, 153737383, 153737383, 153737383, 146143235, 146143235, 157877364, 146143235, 146143235, 134544980, 104650093, 153114757, 153114757, 153114757, 153114757, 104650093, 104650093, 104650093, 104650093, 77996255, 125399642, 128003518, 169410863, 185225886],[2508286, 2508286, 2508286, 2508286, 2508286, 2638983, 2638983, 2439356, 2638983, 2638983, 2893632, 3769067, 2518653, 2518653, 2518653, 2518653, 3769067, 3769067, 3769067, 3769067, 5131532, 3116971, 3044079, 2247325, 2051565]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 129241735, 129241735, 139618808, 129241735, 129241735, 124174736, 95652172, 141313221, 141313221, 141313221, 141313221, 95652172, 95652172, 95652172, 95652172, 74685826, 123259612, 125053728, 168768776, 182446528],[2782232, 2782232, 2782232, 2782232, 2782232, 3010069, 3010069, 2782232, 3010069, 3010069, 3151261, 4144013, 2745030, 2745030, 2745030, 2745030, 4144013, 4144013, 4144013, 4144013, 5361275, 3176879, 3126655, 2258016, 2085128]⟩,
⟨50132,116393416327,9452234774,0,0,0,0,[164154103, 164154103, 164154103, 164154103, 164154103, 161821959, 161821959, 193196585, 161821959, 161821959, 142196171, 113545146, 161821959, 161821959, 161821959, 161821959, 113545146, 113545146, 113545146, 113545146, 80438697, 126978562, 133709571, 169884597, 185617972],[2334849, 2334849, 2334849, 2334849, 2334849, 2373679, 2373679, 1955313, 2373679, 2373679, 2725644, 3459844, 2373679, 2373679, 2373679, 2373679, 3459844, 3459844, 3459844, 3459844, 4962947, 3072772, 2911974, 2239438, 2046830]⟩,
⟨51867,110173758880,15732140808,0,0,0,0,[121504618, 121504618, 121504618, 121504618, 121504618, 126171801, 126171802, 139271728, 126171802, 126171802, 110869670, 95481128, 126171801, 126171801, 126171801, 126171801, 95481128, 95481128, 95481128, 95481128, 70438532, 120513943, 124997654, 167944976, 182393695],[3226007, 3226007, 3226007, 3226007, 3226007, 3095356, 3095356, 2789852, 3095356, 3095356, 3552853, 4151242, 3095356, 3095356, 3095356, 3095356, 4151242, 4151242, 4151242, 4151242, 5699316, 3253740, 3128224, 2271732, 2085766]⟩]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 115853937649642996 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 ![5000000000000,1490000000000,0,0] 115853937649642996 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 115853937649642996 ≤ 118228793190084831 := by decide +kernel
end p_9_9_8_0_0_v

namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,0,0,22802862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![207262760740,64286917398,0,478192543],
![0,0,9965341474,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324622,274769847674,0,1617099510],
![8391580899205,223316011344,76133870087,0],
![0,0,0,0],
![42590964193411,804304072908,34505675045,0],
![18056788425802,0,26209499132,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448725001136,129556580629,26289935731,382227243]
  | some i => match i.val with
    | 1 => ![440573087070,125530118305,17862678792,406453582]
    | 3 => ![415824867842,126406928356,17862678792,432160014]
    | 4 => ![415824867842,126406927364,17862678792,432160014]
    | 5 => ![1106994153893,123681530872,18333323104,579191888]
    | 7 => ![1284764383151,123681530872,18333323104,579191888]
    | 9 => ![1127084715731,123696153607,18333323104,579191888]
    | 10 => ![1173270722273,123785634528,18712821762,568570684]
    | 12 => ![1008681830137,123681530872,20151050835,579188852]
    | 13 => ![1376316826085,123681530872,18333323104,579191888]
    | 15 => ![1108946552116,123681530872,18333323104,579191888]
    | 16 => ![1109215768492,123815227614,18333323104,579191888]
    | 17 => ![1198202874073,123681530872,18333323104,579191888]
    | 18 => ![976057308810,123698942681,21394834645,579269444]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125499218302,17857317065,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 130131271, 100095183, 100095183, 98064565, 89785933, 111599348, 111599348, 111599348, 111599348, 89785933, 89785933, 89785933, 89785933, 64796372, 126100166, 122531294, 166528777, 182896826],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2990539, 3956230, 3956230, 4042054, 4432393, 3527487, 3527487, 3527487, 3527487, 4432393, 4432393, 4432393, 4432393, 6213965, 3097361, 3197267, 2295311, 2079690]⟩,
⟨66736,125499218302,17857317065,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 126100166, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2990539, 4014288, 4014288, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,125499218302,17857317065,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 130131271, 98721512, 98721512, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2990539, 4014288, 4014288, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,123651074423,9940442772,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133784840, 122726252, 122726252, 117950936, 101767890, 134230418, 134230418, 134230418, 134230418, 101767890, 101767890, 101767890, 101767890, 71144576, 126100166, 123121552, 167760067, 183452980],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2910322, 3191809, 3191809, 3325488, 3885533, 2900539, 2900539, 2900539, 2900539, 3885533, 3885533, 3885533, 3885533, 5643122, 3097361, 3180743, 2274811, 2072974]⟩,
⟨49888,123651074423,7908689486,0,0,0,0,[123505358, 123505358, 123505358, 123505358, 123505358, 123422442, 123422442, 133784840, 123422442, 123422442, 126621422, 101767890, 144097596, 144097596, 144097596, 144097596, 101767890, 101767890, 101767890, 101767890, 73912401, 126100166, 123121552, 168296911, 183452980],[3169999, 3169999, 3169999, 3169999, 3169999, 3172320, 3172320, 2910322, 3172320, 3172320, 3082769, 3885533, 2683897, 2683897, 2683897, 2683897, 3885533, 3885533, 3885533, 3885533, 5422831, 3097361, 3180743, 2265872, 2072974]⟩,
⟨53272,123665693650,11101969790,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 133784840, 123841372, 123841372, 118930814, 101767890, 135345538, 135345538, 135345538, 135345538, 101767890, 101767890, 101767890, 101767890, 71457376, 126166605, 123121552, 167820738, 183452980],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2910322, 3160593, 3160593, 3298058, 3885533, 2876055, 2876055, 2876055, 2876055, 3885533, 3885533, 3885533, 3885533, 5618226, 3095501, 3180743, 2273801, 2072974]⟩,
⟨58946,123755153101,13502143712,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 121183470, 103132666, 137909103, 137909103, 137909103, 137909103, 103132666, 103132666, 103132666, 103132666, 72176477, 126573161, 123568967, 167960214, 183874544],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 3234997, 3827850, 2819770, 2819770, 2819770, 2819770, 3827850, 3827850, 3827850, 3827850, 5560993, 3084120, 3168219, 2271478, 2067883]⟩,
⟨51784,123651074423,8296226929,0,0,0,0,[96965310, 96965310, 96965310, 96965310, 96965310, 117269396, 117269396, 147051938, 117269396, 117269396, 113155888, 101767890, 128773562, 128773562, 128773562, 128773562, 101767891, 101767891, 101767891, 101767891, 69613882, 126100166, 125264939, 167463176, 183732037],[4088513, 4088513, 4088513, 4088513, 4088513, 3344567, 3344567, 2619598, 3344567, 3344567, 3473376, 3885533, 3022523, 3022523, 3022523, 3022523, 3885533, 3885533, 3885533, 3885533, 5767688, 3097361, 3120742, 2279754, 2069604]⟩,
⟨46746,123651074423,5873502825,0,0,0,0,[132306361, 132306361, 132306361, 132306361, 132306361, 123422441, 123422441, 133784840, 123422441, 123422441, 131086756, 101767890, 149179232, 149179232, 149179232, 149179232, 101767890, 101767890, 101767890, 101767890, 75337842, 126100166, 123121552, 168573388, 183452980],[2942783, 2942783, 2942783, 2942783, 2942783, 3172320, 3172320, 2910322, 3172320, 3172320, 2969560, 3885533, 2584179, 2584179, 2584179, 2584179, 3885533, 3885533, 3885533, 3885533, 5315390, 3097361, 3180743, 2261269, 2072974]⟩,
⟨49416,123651074423,7758926658,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133784840, 122834610, 122834610, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767890, 101767890, 101767890, 101767890, 71174971, 126100166, 123121552, 167765963, 183452980],[3701148, 3701148, 3701148, 3701148, 3701148, 3188776, 3188776, 2910322, 3188776, 3188776, 3322823, 3885533, 2898160, 2898160, 2898160, 2898160, 3885533, 3885533, 3885533, 3885533, 5640703, 3097361, 3180743, 2274713, 2072974]⟩,
⟨48940,123784739086,8454387479,0,0,0,0,[106629731, 106629731, 106629731, 106629731, 106629731, 122849564, 122849564, 133784840, 122849564, 122849564, 118059292, 101767890, 134353729, 134353729, 134353729, 134353729, 101767890, 101767890, 101767890, 101767890, 71179166, 126707617, 123121552, 167766776, 183452980],[3700248, 3700248, 3700248, 3700248, 3700248, 3188357, 3188357, 2910322, 3188357, 3188357, 3322455, 3885533, 2897831, 2897831, 2897831, 2897831, 3885533, 3885533, 3885533, 3885533, 5640369, 3080356, 3180743, 2274699, 2072974]⟩,
⟨54848,123651074423,10469285896,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133784840, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767890, 101767890, 101767891, 72564664, 126100166, 123121552, 168035506, 183452980],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2910322, 3172320, 3172320, 3200956, 3885533, 2789386, 2789386, 2789386, 2789386, 3885533, 3885533, 3885533, 3885533, 5530098, 3097361, 3180743, 2270225, 2072974]⟩,
⟨50132,123668482055,7865481753,0,0,0,0,[93829092, 93829092, 93829092, 93829092, 93829092, 115458567, 115458567, 156129107, 115458567, 115458567, 111564676, 102146361, 126962732, 126962732, 126962732, 126962732, 102146361, 102146361, 102146361, 102146361, 69105929, 126179277, 126179277, 167364654, 183650495],[4228220, 4228220, 4228220, 4228220, 4228220, 3395259, 3395259, 2468464, 3395259, 3395259, 3528692, 3869537, 3073215, 3073215, 3073215, 3073215, 3869537, 3869537, 3869537, 3869537, 5813785, 3095146, 3095146, 2281394, 2070589]⟩,
⟨72374,129524714507,26282469223,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 134618342, 123253832, 153198245, 153198245, 153198245, 153198245, 123253832, 123253832, 123253832, 123253832, 76465209, 133892594, 132462964, 168792051, 184831881],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 1974519, 2736668, 2736668, 2892021, 3177040, 2517263, 2517263, 2517263, 2517263, 3177040, 3177040, 3177040, 3177040, 5237421, 2907956, 2939345, 2257628, 2056323]⟩]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 123449785365599258 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 ![5000000000000,1490000000000,0,0] 123449785365599258 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 123449785365599258 ≤ 125991616696152257 := by decide +kernel
end pk1_10_10_0_0_v

namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12017260817,0,0],
![1426237646216,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189076658218,3579883829,0,493492375],
![0,60864441091,10181563486,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2050932041217,498085859017,75633210981,1495945670],
![8391580899205,0,0,0],
![0,0,0,135165834],
![42590964193411,804304072908,60715174177,0],
![18056788425802,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548245566,113807606902,22608978369,461791734]
  | some i => match i.val with
    | 1 => ![440573087072,124269774199,18147115886,406453582]
    | 3 => ![415824867844,124269774199,18147115886,431497043]
    | 4 => ![415824867844,124269774199,18147115886,431497043]
    | 5 => ![757225638373,111506862533,18117101469,586694398]
    | 7 => ![990923334642,111506862533,18117101469,586694398]
    | 9 => ![742206808419,111557374916,18117101469,594632611]
    | 10 => ![828842823873,111627910413,18117101469,586694398]
    | 12 => ![663612517054,111506862533,18594210272,667959727]
    | 13 => ![1054498798493,111506862533,18117101469,586694398]
    | 15 => ![853506421577,111506862533,18117101469,586694398]
    | 16 => ![663612514614,111506862533,18117101469,667959727]
    | 17 => ![835422233693,111523806757,18117101469,586694398]
    | 18 => ![663612517054,111506862533,21015684583,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 102949786, 94258742, 117158822, 117158822, 117158822, 117158822, 94258742, 94258742, 94258742, 94258742, 64796372, 126100166, 122531294, 166528777, 182896826],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 3835580, 4206523, 3347662, 3347662, 3347662, 3347662, 4206523, 4206523, 4206523, 4206523, 6213965, 3097361, 3197267, 2295311, 2079690]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098202, 58098202, 58098202, 58098202, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 126100166, 122531294, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 3886597, 4262333, 3386116, 3386116, 3386116, 3386116, 4262333, 4262333, 4262333, 4262333, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 101742714, 93153572, 115785152, 115785152, 115785152, 115785152, 93153572, 93153572, 93153572, 93153572, 64411046, 126100166, 122531294, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 3886597, 4262333, 3386116, 3386116, 3386116, 3386116, 4262333, 4262333, 4262333, 4262333, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,111479327304,12640554368,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 115717154, 101767890, 131688332, 131688332, 131688332, 131688332, 101767890, 101767890, 101767890, 101767890, 68872021, 126100166, 122531294, 167319285, 182896826],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 3388020, 3885533, 2956352, 2956352, 2956352, 2956352, 3885533, 3885533, 3885533, 3885533, 5835013, 3097361, 3197267, 2282150, 2079690]⟩,
⟨49888,111479327304,10545675833,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912828, 118912828, 132206956, 118912828, 118912828, 127115414, 101767891, 144659769, 144659769, 144659769, 144659769, 101767890, 101767890, 101767891, 101767891, 72510617, 126100166, 122531294, 168025023, 182896826],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 3068941, 3885533, 2671554, 2671554, 2671554, 2671554, 3885533, 3885533, 3885533, 3885533, 5534399, 3097361, 3197267, 2270399, 2079690]⟩,
⟨53272,111529827567,13660366999,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359972, 120359972, 114984637, 101767890, 130854713, 130854713, 130854713, 130854713, 101767890, 101767890, 101767890, 101767890, 68638184, 126100166, 122531294, 167273930, 182896826],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 3409803, 3885533, 2974655, 2974655, 2974655, 2974655, 3885533, 3885533, 3885533, 3885533, 5856233, 3097361, 3197267, 2282905, 2079690]⟩,
⟨58946,111600346139,16192107561,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 119210177, 101767890, 135663458, 135663458, 135663458, 135663458, 101767890, 101767890, 101767890, 101767890, 69987077, 126100167, 122531294, 167535560, 182896826],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 3290237, 3885533, 2869075, 2869075, 2869075, 2869075, 3885533, 3885533, 3885533, 3885533, 5735247, 3097361, 3197267, 2278549, 2079690]⟩,
⟨51784,111479327304,11012003001,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767890, 101767890, 101767890, 67414494, 126100166, 123094142, 167036585, 183378969],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3097361, 3181511, 2286857, 2073868]⟩,
⟨46746,111479327304,8497612676,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 130216219, 101767890, 148188544, 148188544, 148188544, 148188544, 101767890, 101767890, 101767891, 101767891, 73500467, 126100166, 122531294, 168217013, 182896826],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 2988674, 3885533, 2600673, 2600673, 2600673, 2600673, 3885533, 3885533, 3885533, 3885533, 5455617, 3097361, 3197267, 2267203, 2079690]⟩,
⟨49416,111479327304,10380710037,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 120413106, 101767890, 137032414, 137032414, 137032414, 137032414, 101767890, 101767891, 101767891, 101767891, 70371080, 126100166, 122531294, 167610041, 182896826],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 3256563, 3885533, 2839018, 2839018, 2839018, 2839018, 3885533, 3885533, 3885533, 3885533, 5704685, 3097361, 3197267, 2277309, 2079690]⟩,
⟨48940,111479327304,11014048696,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67414494, 126100166, 122531294, 167036585, 182896826],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3097361, 3197267, 2286857, 2079690]⟩,
⟨54848,111496267462,13177112266,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 119531070, 101767890, 136028640, 136028640, 136028640, 136028640, 101767890, 101767890, 101767890, 101767890, 70089513, 126100166, 122531294, 167555429, 182896826],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 3281254, 3885533, 2861057, 2861057, 2861057, 2861057, 3885533, 3885533, 3885533, 3885533, 5727095, 3097361, 3197267, 2278218, 2079690]⟩,
⟨50132,111479327304,10524038919,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767891, 101767891, 67414494, 126100166, 125948969, 167036585, 183378969],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2514543, 3380170, 3380170, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5967284, 3097361, 3101594, 2286857, 2073868]⟩,
⟨63174,113779519627,22602445679,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 164774907, 131479951, 131479951, 124755985, 114224057, 141974693, 141974693, 141974693, 141974693, 114224057, 114224057, 114224057, 114224057, 71757431, 130849246, 127792861, 167878936, 184076141],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2324513, 2960927, 2960927, 3134990, 3436243, 2730507, 2730507, 2730507, 2730507, 3436243, 3436243, 3436243, 3436243, 5594345, 2974775, 3049976, 2272832, 2065449]⟩]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 115477318527750508 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 ![5000000000000,1490000000000,0,0] 115477318527750508 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 115477318527750508 ≤ 117911309988241407 := by decide +kernel
end pk1_10_10_2_0_v

namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071404737274,3105782857,0,28696640],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11786149648,0,25631189],
![0,29702247439,8107875449,452364766],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2130427729738,321899980988,0,1762812371],
![7449438404693,1003453365134,71990505710,0],
![43639684816976,0,0,0],
![0,0,40013482682,0],
![18009515347122,0,25639609652,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724924296,131099053049,25994943226,382229917]
  | some i => match i.val with
    | 1 => ![440573101748,122827263871,18472664634,406453582]
    | 3 => ![415824791002,122827263871,18472664634,432160014]
    | 4 => ![415824791002,122827263871,18472664634,432160014]
    | 5 => ![1139671672209,120551447625,18442650043,647359253]
    | 7 => ![1311892997630,120410854130,18442650043,647359253]
    | 9 => ![1159761902908,120590370751,18442650043,647359253]
    | 10 => ![1205947909450,120679851672,18712821969,635943224]
    | 12 => ![1041359179976,120410854130,20256023659,647359253]
    | 13 => ![1376186040678,120410854130,18442650043,647359253]
    | 15 => ![1108946566794,120410854130,18442650043,647359253]
    | 16 => ![1104028814756,120482393096,18442650043,647359253]
    | 17 => ![1198202888751,120575748016,18442650043,647359253]
    | 18 => ![1007337416712,120410854130,20136429507,647359253]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 98281421, 98281421, 132901272, 98281421, 98281421, 86361838, 95481129, 98281421, 98281421, 98281421, 98281421, 95481129, 95481129, 95481129, 95481129, 60738826, 114243557, 116175691, 166063633, 182393695],[5984854, 5984854, 5984854, 5984854, 5984854, 4032888, 4032888, 2929721, 4032888, 4032888, 4610735, 4151242, 4032888, 4032888, 4032888, 4032888, 4151242, 4151242, 4151242, 4151242, 6643332, 3435565, 3375184, 2303056, 2085766]⟩,
⟨66736,122797012397,18467156546,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481129, 96907750, 96907750, 96907750, 96907750, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 116175691, 165988896, 182393695],[6209301, 6209301, 6209301, 6209301, 6209301, 4090946, 4090946, 2970505, 4090946, 4090946, 4682512, 4151242, 4090946, 4090946, 4090946, 4090946, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3375184, 2304300, 2085766]⟩,
⟨66736,122797012397,18467156546,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 96907750, 96907750, 131043724, 96907750, 96907750, 85154766, 95481129, 96907750, 96907750, 96907750, 96907750, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 116175691, 165988896, 182393695],[6209301, 6209301, 6209301, 6209301, 6209301, 4090946, 4090946, 2970505, 4090946, 4090946, 4682512, 4151242, 4090946, 4090946, 4090946, 4090946, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3375184, 2304300, 2085766]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461, 109557461, 109557461, 109557461, 109557461, 122726252, 122726253, 134582654, 122726253, 122726253, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 67595805, 118676259, 116175691, 167393605, 182393695],[3598470, 3598470, 3598470, 3598470, 3598470, 3191809, 3191809, 2892805, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5950830, 3305184, 3375184, 2280912, 2085766]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253, 126113253, 126113253, 126113253, 126113253, 118698348, 118698349, 134582654, 118698349, 118698349, 116241853, 95481129, 132285448, 132285448, 132285448, 132285448, 95481128, 95481128, 95481128, 95481128, 70277239, 119559449, 116175691, 167913692, 182393695],[3096995, 3096995, 3096995, 3096995, 3096995, 3304565, 3304565, 2892805, 3304565, 3304565, 3373332, 4151242, 2943242, 2943242, 2943242, 2943242, 4151242, 4151242, 4151242, 4151242, 5712153, 3280460, 3375184, 2272253, 2085766]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763, 111488763, 111488763, 111488763, 111488763, 123841372, 123841373, 134582654, 123841372, 123841372, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 67908605, 118878469, 116175691, 167454275, 182393695],[3531331, 3531331, 3531331, 3531331, 3531331, 3160593, 3160593, 2892805, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5922443, 3299523, 3375184, 2279902, 2085766]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660, 115928660, 115928660, 115928660, 115928660, 126404937, 126404937, 136554239, 126404937, 126404937, 111074531, 96452737, 126404937, 126404937, 126404937, 126404937, 96452737, 96452737, 96452737, 96452737, 68627707, 119343333, 116494214, 167593751, 182693814],[3382099, 3382099, 3382099, 3382099, 3382099, 3088829, 3088829, 2849517, 3088829, 3088829, 3545731, 4110177, 3088829, 3088829, 3088829, 3088829, 4110177, 4110177, 4110177, 4110177, 5857184, 3286510, 3366267, 2277580, 2082141]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606, 100106606, 100106606, 100106606, 100106606, 117269396, 117269396, 147817977, 117269396, 117269396, 103046950, 95481128, 117269396, 117269396, 117269396, 117269396, 95481128, 95481128, 95481128, 95481128, 66065112, 117686740, 118313945, 167096713, 183310580],[3955747, 3955747, 3955747, 3955747, 3955747, 3344567, 3344567, 2606843, 3344567, 3344567, 3831473, 4151242, 3344567, 3344567, 3344567, 3344567, 4151242, 4151242, 4151242, 4151242, 6089742, 3332884, 3315326, 2285855, 2074694]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795, 132293795, 132293795, 132293795, 132293795, 118698348, 118698348, 134582654, 118698348, 118698348, 119377653, 95481128, 135854049, 135854049, 135854049, 135854049, 95481128, 95481128, 95481128, 95481128, 71278261, 119559449, 116175691, 168107849, 182393695],[2943059, 2943059, 2943059, 2943059, 2943059, 3304565, 3304565, 2892805, 3304565, 3304565, 3285549, 4151242, 2864890, 2864890, 2864890, 2864890, 4151242, 4151242, 4151242, 4151242, 5632482, 3280460, 3375184, 2269020, 2085766]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 118698348, 118698348, 134582654, 118698348, 118698348, 106343425, 95481128, 121020849, 121020849, 121020849, 121020849, 95481128, 95481128, 95481128, 95481128, 67117425, 118367010, 116175691, 167300819, 182393695],[3701148, 3701148, 3701148, 3701148, 3701148, 3304565, 3304565, 2892805, 3304565, 3304565, 3710201, 4151242, 3239550, 3239550, 3239550, 3239550, 4151242, 4151242, 4151242, 4151242, 5994243, 3313841, 3375184, 2282457, 2085766]⟩,
⟨48940,120452704256,9147487432,0,0,0,0,[106131088, 106131088, 106131088, 106131088, 106131088, 120747889, 120747889, 134582654, 120747889, 120747889, 106103570, 95481128, 120747889, 120747889, 120747889, 120747889, 95481128, 95481128, 95481128, 95481128, 67040858, 118317513, 116175691, 167285968, 182393695],[3717582, 3717582, 3717582, 3717582, 3717582, 3247191, 3247191, 2892805, 3247191, 3247191, 3718539, 4151242, 3247191, 3247191, 3247191, 3247191, 4151242, 4151242, 4151242, 4151242, 6001192, 3315226, 3375184, 2282704, 2085766]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 134582654, 123422442, 123422442, 110696776, 95481128, 125975045, 125975045, 125975045, 125975045, 95481128, 95481128, 95481128, 95481128, 68507118, 119265379, 116175691, 167570362, 182393695],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2892805, 3172320, 3172320, 3558863, 4151242, 3100864, 3100864, 3100864, 3100864, 4151242, 4151242, 4151242, 4151242, 5868128, 3288692, 3375184, 2277969, 2085766]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056, 96836056, 96836056, 96836056, 96836056, 115381004, 115381004, 146945236, 115381004, 115381004, 101387582, 95481128, 115381004, 115381004, 115381004, 115381004, 95481128, 95481128, 95481128, 95481128, 65535402, 117344309, 118172948, 166993971, 183225546],[4093976, 4093976, 4093976, 4093976, 4093976, 3397430, 3397430, 2621374, 3397430, 3397430, 3901606, 4151242, 3397430, 3397430, 3397430, 3397430, 4151242, 4151242, 4151242, 4151242, 6138108, 3342470, 3319273, 2287566, 2075720]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 139880317, 139880317, 189153474, 139880317, 139880317, 122915615, 122521760, 139880317, 139880317, 139880317, 139880317, 122521760, 122521760, 122521760, 122521760, 72407663, 121786890, 125040426, 168326907, 184328750],[2789957, 2789957, 2789957, 2789957, 2789957, 2776490, 2776490, 2004136, 2776490, 2776490, 3186508, 3197534, 2776490, 2776490, 2776490, 2776490, 3197534, 3197534, 3197534, 3197534, 5542593, 3218106, 3127027, 2265373, 2062398]⟩]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 120854880950856448 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 ![5000000000000,1490000000000,0,0] 120854880950856448 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 120854880950856448 ≤ 123396712281409447 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,22802862],
![1104082055759,3899989485,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![788186488281,82376168621,1942985420,477480596],
![0,0,9144554473,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736629833136,484555220537,80518954213,523669526],
![8995101789320,0,0,990143452],
![41820983067241,0,0,0],
![0,567322345564,28617764455,0],
![18056788425802,232447414993,25709969394,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448725001136,126145765736,26942242261,382227242]
  | some i => match i.val with
    | 1 => ![440573087070,121630128820,18742836577,406453582]
    | 3 => ![415824867842,121630128820,18742836577,432160014]
    | 4 => ![415824867842,121630128820,18742836577,432160014]
    | 5 => ![1106994153893,119757240996,18712822159,523188649]
    | 7 => ![1293861446242,119757240996,18712822159,523188649]
    | 9 => ![1127084715731,119796164122,18712822159,523188649]
    | 10 => ![1173270722273,119885645044,18712822159,523188649]
    | 12 => ![1010548263952,119757240996,20128477873,559090530]
    | 13 => ![1375863165032,119757240996,18712822159,523188649]
    | 15 => ![1108946552116,119757240996,18712822159,523188649]
    | 16 => ![1091210060659,119757240996,18712822159,523188649]
    | 17 => ![1198202874073,119781541387,18712822159,523188649]
    | 18 => ![1010548263952,119757240996,21749671314,559090530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 126398273, 95676211, 143843649, 143843649, 143843649, 143843649, 95676211, 95676211, 95676211, 95676211, 67388104, 133850054, 130061845, 166528777, 182896826],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2875871, 3956230, 3956230, 3089016, 4142997, 2689472, 2689472, 2689472, 2689472, 4142997, 4142997, 4142997, 4142997, 5969679, 2908890, 2992063, 2295311, 2079690]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841801, 64841802, 64841801, 64841801, 64841801, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 133850054, 130061845, 166454040, 182896826],[6209302, 6209301, 6209302, 6209302, 6209302, 4014288, 4014288, 2916655, 4014288, 4014288, 3122806, 4181614, 2719632, 2719632, 2719632, 2719632, 4181614, 4181614, 4181614, 4181614, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 125191202, 94762528, 142469978, 142469978, 142469978, 142469978, 94762528, 94762528, 94762528, 94762528, 67002779, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 3122806, 4181614, 2719632, 2719632, 2719632, 2719632, 4181614, 4181614, 4181614, 4181614, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726252, 122726252, 146284644, 107168382, 166474718, 166474718, 166474718, 166474718, 107168382, 107168382, 107168382, 107168382, 73736308, 133850054, 130061845, 167760067, 182896826],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2849517, 3191809, 3191809, 2635878, 3681522, 2296212, 2296212, 2296212, 2296212, 3681522, 3681522, 3681522, 3681522, 5436847, 2908890, 2992063, 2274811, 2079690]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726252, 122726252, 136554239, 122726252, 122726252, 150733211, 107168382, 176846817, 176846817, 176846817, 176846817, 107168382, 107168382, 107168382, 107168382, 76645768, 133850054, 130061845, 168324383, 182896826],[3145519, 3145519, 3145519, 3145519, 3145519, 3191809, 3191809, 2849517, 3191809, 3191809, 2558305, 3681522, 2152748, 2152748, 2152748, 2152748, 3681522, 3681522, 3681522, 3681522, 5224933, 2908890, 2992063, 2265415, 2079690]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841372, 123841372, 147264522, 107168382, 167589838, 167589838, 167589838, 167589838, 107168382, 107168382, 107168382, 107168382, 74049108, 133850054, 130061845, 167820738, 182896826],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2849517, 3160593, 3160593, 2616058, 3681522, 2277645, 2277645, 2277645, 2277645, 3681522, 3681522, 3681522, 3681522, 5411951, 2908890, 2992063, 2273801, 2079690]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 149517178, 107168382, 170153403, 170153403, 170153403, 170153403, 107168382, 107168382, 107168382, 107168382, 74768209, 133850054, 130061845, 167960214, 182896826],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 2578552, 3681522, 2234962, 2234962, 2234962, 2234962, 3681522, 3681522, 3681522, 3681522, 5354786, 2908890, 2992063, 2271478, 2079690]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72234675, 133850054, 131731205, 167468812, 183736702],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2622648, 3341667, 3341667, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5556361, 2908890, 2955411, 2279660, 2069548]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 150733211, 107168382, 170456466, 181398347, 181398347, 170456466, 107168382, 107168382, 107168382, 107168382, 77922510, 133850054, 130061845, 168572018, 182896826],[2943741, 2943741, 2943741, 2943741, 2943741, 3191809, 3191809, 2849517, 3191809, 3191809, 2558305, 3681522, 2229916, 2097785, 2097785, 2229916, 3681522, 3681522, 3681522, 3681522, 5136632, 2908890, 2992063, 2261292, 2079690]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 146379860, 107168382, 166583076, 166583076, 166583076, 166583076, 107168382, 107168382, 107168383, 107168383, 73766703, 133850054, 130061845, 167765963, 182896826],[3701148, 3701148, 3701148, 3701148, 3701148, 3191809, 3191809, 2849517, 3191809, 3191809, 2633788, 3681522, 2294407, 2294407, 2294407, 2294407, 3681522, 3681522, 3681522, 3681522, 5434427, 2908890, 2992063, 2274713, 2079690]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 145514796, 107168382, 165598617, 165598617, 165598617, 165598617, 107168382, 107168382, 107168382, 107168382, 73490554, 133850054, 130061845, 167712401, 182896826],[3760420, 3760420, 3760420, 3760420, 3760420, 3216335, 3216335, 2849517, 3216335, 3216335, 2652781, 3681522, 2310798, 2310798, 2310798, 2310798, 3681522, 3681522, 3681522, 3681522, 5456406, 2908890, 2992063, 2275604, 2079690]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 150733211, 107168382, 171537273, 171537273, 171537273, 171537273, 107168382, 107168382, 107168382, 107168382, 75156396, 133850054, 130061845, 168035506, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2849517, 3172320, 3172320, 2558305, 3681522, 2216865, 2216865, 2216865, 2216865, 3681522, 3681522, 3681522, 3681522, 5327939, 2908890, 2992063, 2270225, 2079690]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168383, 107168383, 107168383, 72234675, 133850054, 133642531, 167468812, 183736702],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2425361, 3341667, 3341667, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5556361, 2908890, 2913446, 2279660, 2069548]⟩,
⟨72374,126114718013,26934619237,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 191606137, 141694079, 141694079, 162952050, 123345315, 185442545, 185442545, 185442545, 170456466, 123345315, 123345315, 123345315, 123345315, 79056941, 141642482, 139724888, 168792051, 184831881],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 1974519, 2736668, 2736668, 2354863, 3174479, 2048949, 2048949, 2048949, 2229916, 3174479, 3174479, 3174479, 3174479, 5058174, 2737801, 2779903, 2257628, 2056323]⟩]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 125399442397383774 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 ![5000000000000,1490000000000,0,0] 125399442397383774 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 125399442397383774 ≤ 127941273727936773 := by decide +kernel
end pk1_10_2_0_0_v

namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,0,0,45535466],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698783207512,14646040209,10095405754,0],
![0,60794774862,0,479307083],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,260742294908,0,548941158],
![8391580899205,237512177134,76652338300,1039107103],
![0,0,0,0],
![42590964193411,570917325682,35009754087,0],
![18056788425802,233386747227,25705420091,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448725001136,133553036928,25525627312,382230078]
  | some i => match i.val with
    | 1 => ![440573087070,128403773400,17214146299,406453582]
    | 3 => ![415824867842,129280582458,17214146299,432160014]
    | 4 => ![415824867842,129280582458,17214146299,432160014]
    | 5 => ![1118849939779,112359020177,17184131882,598407468]
    | 7 => ![1263414166828,112359020177,17184131882,598407468]
    | 9 => ![1135346313979,112386871893,17184131882,598407468]
    | 10 => ![1173270722273,112541526133,17184131882,598407468]
    | 12 => ![1045321007408,112359020177,18018440368,598405067]
    | 13 => ![1377691054821,112359020177,17184131882,598407468]
    | 15 => ![1108946552116,112359020177,17184131882,598407468]
    | 16 => ![1163740528775,112460935846,17184131882,598407468]
    | 17 => ![1198202874073,112376408492,17184131882,598407468]
    | 18 => ![1067860424311,112592673998,19316045040,538732957]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 84037095, 84037095, 93311459, 84037095, 84037095, 94717737, 86721645, 131272764, 131272764, 131272764, 131272764, 86721645, 86721645, 86721645, 86721645, 64796372, 126100166, 122531294, 166528777, 182896826],[5984854, 5984854, 5984854, 5984854, 5984854, 4748973, 4748973, 4254360, 4748973, 4748973, 4183507, 4589340, 2965476, 2965476, 2965476, 2965476, 4589340, 4589340, 4589340, 4589340, 6213965, 3097361, 3197267, 2295311, 2079690]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100167, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,128372183885,17208940183,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 124804219, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 126100166, 122531294, 167795870, 182896826],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3133639, 3499663, 3499663, 3402991, 4040436, 2410085, 2410085, 2410085, 2410085, 4040436, 4040436, 4040436, 4040436, 5628431, 3097361, 3197267, 2274215, 2079690]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922, 121452922, 121452922, 121452922, 121452922, 112399742, 112399742, 125398593, 112399742, 112399742, 122233256, 98102844, 169407524, 169407524, 169407524, 169407524, 98102844, 98102844, 98102844, 98102844, 73579981, 126100166, 122531294, 168232436, 182896826],[3227455, 3227455, 3227455, 3227455, 3227455, 3499663, 3499663, 3117001, 3499663, 3499663, 3205610, 4040436, 2247381, 2247381, 2247381, 2247381, 4040436, 4040436, 4040436, 4040436, 5449289, 3097361, 3197267, 2266946, 2079690]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 125398593, 113514862, 113514862, 115986943, 98102844, 160750531, 160750531, 160750531, 160750531, 98102844, 98102844, 98102844, 98102844, 71586010, 126100166, 122531294, 167845687, 182896826],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3117001, 3460897, 3460897, 3380467, 4040436, 2391518, 2391518, 2391518, 2391518, 4040436, 4040436, 4040436, 4040436, 5607989, 3097361, 3197267, 2273385, 2079690]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 125398593, 116078427, 116078427, 117836642, 98102844, 163314096, 163314096, 163314096, 163314096, 98102844, 98102844, 98102844, 98102844, 72176477, 126100166, 122531294, 167960214, 182896826],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3117001, 3377906, 3377906, 3328688, 4040436, 2348835, 2348835, 2348835, 2348835, 4040436, 4040436, 4040436, 4040436, 5560993, 3097361, 3197267, 2271478, 2079690]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102845, 98102845, 98102845, 98102845, 70184342, 126100166, 123514912, 167573821, 183823613],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 3527600, 4040436, 2492840, 2492840, 2492840, 2492840, 4040436, 4040436, 4040436, 4040436, 5719547, 3097361, 3169732, 2277912, 2068498]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593, 125398593, 125398593, 125398593, 125398593, 112399742, 112399742, 125398593, 112399742, 112399742, 127806945, 98102844, 177132302, 177132302, 177132302, 177132302, 98102844, 98102844, 98102845, 98102844, 75359236, 126100166, 122531294, 168577538, 182896826],[3117001, 3117001, 3117001, 3117001, 3117001, 3499663, 3499663, 3117001, 3499663, 3499663, 3049582, 4040436, 2149301, 2149301, 2149301, 2149301, 4040436, 4040436, 4040436, 4040436, 5313911, 3097361, 3197267, 2261200, 2079690]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 124060902, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 126100166, 122531294, 167765963, 182896826],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3154448, 3522934, 3522934, 3419721, 4040436, 2421231, 2421231, 2421231, 2421231, 4040436, 4040436, 4040436, 4040436, 5640703, 3097361, 3197267, 2274713, 2079690]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235, 111871235, 111871235, 111871235, 111871235, 115434225, 115434225, 125398593, 115434225, 115434225, 117371828, 98102845, 162669894, 162669894, 162669894, 162669894, 98102845, 98102845, 98102845, 98102845, 72028098, 126100166, 122531294, 167931434, 182896826],[3518035, 3518035, 3518035, 3518035, 3518035, 3395940, 3395940, 3117001, 3395940, 3395940, 3341699, 4040436, 2359561, 2359561, 2359561, 2359561, 4040436, 4040436, 4040436, 4040436, 5572803, 3097361, 3197267, 2271957, 2079690]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 125398593, 113095932, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 126100166, 122531294, 168035506, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3117001, 3475461, 3475461, 3294646, 4040436, 2320775, 2320775, 2320775, 2320775, 4040436, 4040436, 4040436, 4040436, 5530098, 3097361, 3197267, 2270225, 2079690]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210, 102654210, 102654210, 102654210, 102654210, 108953018, 108953018, 120977112, 108953018, 108953018, 112695418, 103181646, 156188687, 156188687, 156188687, 156188687, 103181646, 103181646, 103181646, 103181646, 70535276, 127161771, 125045094, 167641888, 183879948],[3848072, 3848072, 3848072, 3848072, 3848072, 3619482, 3619482, 3240774, 3619482, 3619482, 3489384, 3825780, 2467472, 2467472, 2467472, 2467472, 3825780, 3825780, 3825780, 3825780, 5691616, 3067643, 3126896, 2276778, 2067818]⟩,
⟨72374,133520211886,25518344194,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 134698307, 134698307, 149563661, 134698307, 134698307, 131271514, 120189544, 181933976, 181933976, 181933976, 181933976, 120189544, 120189544, 120189544, 120189544, 76465209, 133892594, 132326469, 168792051, 184831881],[2789957, 2789957, 2789957, 2789957, 2789957, 2890266, 2890266, 2577778, 2890266, 2890266, 2965504, 3262821, 2091317, 2091317, 2091317, 2091317, 3262821, 3262821, 3262821, 3262821, 5237421, 2907956, 2942341, 2257628, 2056323]⟩]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 121580685594786138 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 ![5000000000000,1490000000000,0,0] 121580685594786138 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 121580685594786138 ≤ 124122516925339137 := by decide +kernel
end pk1_14_10_0_0_v

namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849741835399,0,0,17118688],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22606755242,33003646503,8942987155,544259743],
![0,19171299394,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,306103060127,72545496574,1698765436],
![7449438404694,788817493475,0,0],
![43639684816976,0,0,0],
![0,0,40093741704,0],
![18009515347122,231045859737,26023487086,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548179842,116488722529,22092322638,461792018]
  | some i => match i.val with
    | 1 => ![440573101747,131043418778,16618425609,406453582]
    | 3 => ![415824791001,131043418778,16618425609,431497043]
    | 4 => ![415824791001,131043418778,16618425609,431497043]
    | 5 => ![757225653047,112263774439,16588411018,642333352]
    | 7 => ![981157715667,112217020960,16588411018,642333352]
    | 9 => ![778044059406,112299918928,16588411018,642333352]
    | 10 => ![828842838548,112350391096,16588411018,642333352]
    | 12 => ![699883558287,112217020960,16980166117,642333352]
    | 13 => ![1018146655003,112217020960,16588411018,642333352]
    | 15 => ![823225719983,112217020960,16588411018,642333352]
    | 16 => ![682104018701,112433259874,16588411018,649366558]
    | 17 => ![835421917228,112275898996,16588411018,642333352]
    | 18 => ![686884024050,112217020960,19743253613,644560404]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 114243557, 115628492, 166063633, 182393695],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3435565, 3390502, 2303056, 2085766]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 115628492, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3390502, 2304300, 2085766]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 115628492, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3390502, 2304300, 2085766]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 79480085, 91816082, 110154346, 110154346, 110154346, 110154346, 91816082, 91816082, 91816082, 91816082, 64814475, 116878265, 115628492, 166854141, 182393695],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 5028909, 4329874, 3577720, 3577720, 3577720, 3577720, 4329874, 4329874, 4329874, 4329874, 6212106, 3355516, 3390502, 2289894, 2085766]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 90402036, 91816082, 125291476, 125291476, 125291476, 125291476, 91816082, 91816082, 91816082, 91816082, 68301022, 118996312, 115628492, 167530388, 182393695],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 4401281, 4329874, 3119999, 3119999, 3119999, 3119999, 4329874, 4329874, 4329874, 4329874, 5886831, 3296224, 3390502, 2278635, 2085766]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 80495474, 91816083, 111561611, 111561611, 111561611, 111561611, 91816083, 91816083, 91816083, 91816083, 65138611, 117087803, 115628492, 166917010, 182393695],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 4959571, 4329874, 3528799, 3528799, 3528799, 3528799, 4329874, 4329874, 4329874, 4329874, 6178836, 3349650, 3390502, 2288847, 2085766]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 82973108, 91816082, 114995454, 114995454, 114995454, 114995454, 91816082, 91816082, 91816082, 91816082, 65929531, 117599094, 115628492, 167070416, 182393695],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 4812242, 4329874, 3409427, 3409427, 3409427, 3409427, 4329874, 4329874, 4329874, 4329874, 6102046, 3335337, 3390502, 2286293, 2085766]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 76683307, 91816082, 106278189, 106278189, 106278189, 106278189, 91816083, 91816083, 91816083, 91816083, 63921676, 116301114, 116090356, 166680975, 182828874],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 5222337, 4329874, 3712468, 3712468, 3712468, 3712468, 4329874, 4329874, 4329874, 4329874, 6303746, 3371673, 3377572, 2292777, 2080511]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714414, 106714414, 121051310, 106714414, 106714414, 92206133, 91816082, 127791839, 127791839, 127791839, 127791839, 91816082, 91816082, 91816082, 91816082, 68876932, 118996312, 115628492, 167642090, 182393695],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 4310177, 4329874, 3050005, 3050005, 3050005, 3050005, 4329874, 4329874, 4329874, 4329874, 5834567, 3296224, 3390502, 2276775, 2085766]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375, 101608375, 101608375, 101608375, 101608375, 106714414, 106714414, 121051310, 106714414, 106714414, 82699147, 91816082, 114615762, 114615762, 114615762, 114615762, 91816083, 91816082, 91816082, 91816082, 65842076, 117542559, 115628492, 167053453, 182393695],[3892274, 3892274, 3892274, 3892274, 3892274, 3697304, 3697304, 3238697, 3697304, 3697304, 4828532, 4329874, 3422626, 3422626, 3422626, 3422626, 4329874, 4329874, 4329874, 4329874, 6109982, 3336920, 3390502, 2286576, 2085766]⟩,
⟨48940,112405502363,10821394080,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103548187, 103548187, 114975802, 103548187, 103548187, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816083, 91816083, 91816083, 63644853, 116122161, 115628492, 166627283, 182393695],[4739875, 4739875, 4739875, 4739875, 4739875, 3810288, 3810288, 3410110, 3810288, 3810288, 5282311, 4329874, 3754249, 3754249, 3754249, 3754249, 4329874, 4329874, 4329874, 4329874, 6332160, 3376682, 3390502, 2293671, 2085766]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 115628492, 167090284, 182393695],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 4793160, 4329874, 3395773, 3395773, 3395773, 3395773, 4329874, 4329874, 4329874, 4329874, 6092750, 3333484, 3390502, 2285962, 2085766]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052, 84780052, 84780052, 84780052, 84780052, 103871289, 103871289, 115334562, 103871289, 103871289, 76049259, 91816082, 105399439, 105399439, 105399439, 105399439, 91816083, 91816083, 91816083, 91816083, 63719273, 116170270, 119348287, 166641717, 182934003],[4704794, 4704794, 4704794, 4704794, 4704794, 3796633, 3796633, 3398730, 3796633, 3796633, 5266188, 4329874, 3743017, 3743017, 3743017, 3743017, 4329874, 4329874, 4329874, 4329874, 6324522, 3375335, 3286371, 2293431, 2079241]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 88518916, 107199618, 122681591, 122681591, 122681591, 122681591, 107199618, 107199618, 107199618, 107199618, 67699885, 118743542, 122083210, 167413792, 183573010],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 4496375, 3680436, 3193060, 3193060, 3193060, 3193060, 3680436, 3680436, 3680436, 3680436, 5941385, 3303300, 3209810, 2280576, 2071525]⟩]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 110805698342433144 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 ![5000000000000,1490000000000,0,0] 110805698342433144 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 110805698342433144 ≤ 113239689802924043 := by decide +kernel
end pk1_14_10_10_0_v

namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228742720925,0,0,39962810],
![0,0,0,2897438],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![960845922126,84972103312,0,0],
![0,0,8165930732,500448591],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2272849498068,255041695445,0,1470631614],
![8391580899205,243310619153,77717295464,0],
![42590964193411,0,0,71443926],
![0,804304072908,60715174177,0],
![18056788425802,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448725001137,109606110911,30105393937,382229620]
  | some i => match i.val with
    | 1 => ![440573087071,124573084619,18078664156,406453582]
    | 3 => ![415824867843,125449893679,18078664156,432160014]
    | 4 => ![415824867843,125449893679,18078664156,432160014]
    | 5 => ![1072010595094,102729889378,18048649740,625913899]
    | 7 => ![1234206673533,102729889378,18048649740,625913899]
    | 9 => ![1068772713509,102854499860,18048649740,625913899]
    | 10 => ![1173270722274,103140968647,18075273850,625913899]
    | 12 => ![998574991057,102729889378,18798124328,604930192]
    | 13 => ![1376657237445,102729889378,18048649740,625913899]
    | 15 => ![1108946552117,102729889378,18048649740,625913899]
    | 16 => ![1122722615699,103344758319,18048649740,625913899]
    | 17 => ![1198202874074,102807685891,18048649740,625913899]
    | 18 => ![1138091667025,103484421919,22143082765,511314818]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 92126086, 84348781, 153603424, 153603424, 153603424, 153603424, 84348781, 84348781, 84348781, 84348781, 64796372, 126100166, 122531294, 166528777, 182896826],[5984854, 5984854, 5984854, 5984854, 5984854, 5306492, 5306492, 5764089, 5306492, 5306492, 4314219, 4730439, 2510517, 2510517, 2510517, 2510517, 4730439, 4730439, 4730439, 4730439, 6213965, 3097361, 3197267, 2295311, 2079690]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 90919014, 83243610, 151590853, 151590853, 151590853, 151590853, 83243610, 83243610, 83243610, 83243610, 64411046, 126100166, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 4375174, 4796157, 2544026, 2544026, 2544026, 2544026, 4796157, 4796157, 4796157, 4796157, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 110306180, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70599892, 126100166, 122531294, 167654421, 182896826],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4060391, 3777759, 3777759, 3572442, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5686474, 3097361, 3197267, 2276570, 2079690]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 118217065, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 73125235, 126100166, 122531294, 168144233, 182896826],[3306053, 3306053, 3306053, 3306053, 3306053, 3777759, 3777759, 3589877, 3777759, 3777759, 3318038, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5485482, 3097361, 3197267, 2268414, 2079690]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515182, 105515182, 110148260, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 70549480, 126100166, 122531294, 167644643, 182896826],[3844366, 3844366, 3844366, 3844366, 3844366, 3738993, 3738993, 4070663, 3738993, 3738993, 3577932, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5690486, 3097361, 3197267, 2276732, 2079690]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 115244990, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72176477, 126100166, 122531294, 167960214, 182896826],[3486187, 3486187, 3486187, 3486187, 3486187, 3649875, 3649875, 3748874, 3649875, 3649875, 3401237, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5560993, 3097361, 3197267, 2271478, 2079690]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 106724462, 95976096, 177943551, 177943551, 177943551, 177943551, 95976096, 95976096, 95976096, 95976096, 69456522, 126100166, 123415251, 167432654, 183706776],[4129577, 4129577, 4129577, 4129577, 4129577, 3968425, 3968425, 4314586, 3968425, 3968425, 3696955, 4130323, 2139504, 2139504, 2139504, 2139504, 4130323, 4130323, 4130323, 4130323, 5781969, 3097361, 3172522, 2280262, 2069909]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 125164877, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 75343142, 126100166, 122531294, 168574416, 182896826],[2955933, 2955933, 2955933, 2955933, 2955933, 3777759, 3777759, 3254226, 3777759, 3777759, 3123543, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5315024, 3097361, 3197267, 2261252, 2079690]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 112107673, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 71174971, 126100166, 122531294, 167765963, 182896826],[3701148, 3701148, 3701148, 3701148, 3701148, 3777759, 3777759, 3943220, 3777759, 3777759, 3509816, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5640703, 3097361, 3197267, 2274713, 2079690]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 112779581, 94272983, 177080332, 177080332, 177080332, 177080332, 94272983, 94272983, 94272983, 94272983, 71389460, 126100166, 122531294, 167807565, 182896826],[3655111, 3655111, 3655111, 3655111, 3655111, 3586478, 3586478, 3899519, 3586478, 3586478, 3486458, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5623632, 3097361, 3197267, 2274020, 2079690]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 116461024, 94272982, 177080332, 177080332, 177080332, 177080332, 94272982, 94272982, 94272982, 94272982, 72564664, 126100166, 122531294, 168035506, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3683819, 3753557, 3753557, 3367196, 4205804, 2149928, 2149928, 2149928, 2149928, 4205804, 4205804, 4205804, 4205804, 5530098, 3097361, 3197267, 2270225, 2079690]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579, 109405579, 109405579, 109405579, 109405579, 111152258, 111152258, 102590530, 111152258, 111152258, 113529185, 103945026, 189289184, 189289184, 189289184, 189289184, 103945026, 103945026, 103945026, 103945026, 71628752, 129239653, 127358831, 167853977, 184055484],[3603750, 3603750, 3603750, 3603750, 3603750, 3543029, 3543029, 3850764, 3543029, 3543029, 3460399, 3793577, 2002498, 2002498, 2002498, 2002498, 3793577, 3793577, 3793577, 3793577, 5604587, 3010115, 3062126, 2273247, 2065698]⟩,
⟨72374,109579031753,30097011939,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 128679863, 117816680, 214550172, 214550172, 214550172, 202924354, 117816680, 117816680, 117816680, 117816680, 76465209, 133892594, 136706607, 168792051, 184831881],[2789957, 2789957, 2789957, 2789957, 2789957, 2852613, 2852613, 3102804, 2852613, 2852613, 3025146, 3329246, 1742123, 1742123, 1742123, 1837843, 3329246, 3329246, 3329246, 3329246, 5237421, 2907956, 2846172, 2257628, 2056323]⟩]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 120191559544971828 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 ![5000000000000,1490000000000,0,0] 120191559544971828 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 120191559544971828 ≤ 122733390875524827 := by decide +kernel
end pk1_14_14_0_0_v

namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![479683715747,0,0,39889923],
![0,0,0,4693128],
![0,591511230,0,0],
![0,0,0,0],
![0,0,0,0],
![352492139685,60661127360,6318271962,580070957],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,304833660997,0,565270942],
![7449438404693,1021659351745,73022886266,1070218919],
![43639684816976,0,0,0],
![0,0,66704796261,0],
![18009515347122,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548179844,105345464846,24239648138,461792018]
  | some i => match i.val with
    | 1 => ![440573101749,124132112629,18178183638,406453582]
    | 3 => ![415824791003,124132112629,18178183638,431497043]
    | 4 => ![415824791003,124132112629,18178183638,431497043]
    | 5 => ![757225653049,102612728862,18148169047,632826881]
    | 7 => ![1016278697342,102612728862,18148169047,632826881]
    | 9 => ![775021087329,102640979281,18148169047,632826881]
    | 10 => ![828842838550,102691282276,18174793331,632826881]
    | 12 => ![714685823040,102612728862,18148169047,632826881]
    | 13 => ![1061612682068,102612728862,18148169047,632826881]
    | 15 => ![859177861689,102612728862,18148169047,632826881]
    | 16 => ![672259905003,104525182750,18148169047,659264580]
    | 17 => ![835421917230,102622205378,18148169047,632826881]
    | 18 => ![705015574580,102612728862,18675358942,632823645]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 79299382, 79299382, 73191187, 79299382, 79299382, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 114935772, 166063633, 182393695],[6595610, 6595610, 6595610, 6595610, 6595610, 5041407, 5041407, 5480233, 5041407, 5041407, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3435565, 3411502, 2303056, 2085766]⟩,
⟨66736,124101548067,18172746208,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 114935772, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 5180598, 5180598, 5628075, 5180598, 5180598, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3444225, 3411502, 2304300, 2085766]⟩,
⟨66736,124101548067,18172746208,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 77286811, 77286811, 71333638, 77286811, 77286811, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 113994462, 114935772, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 5180598, 5180598, 5628075, 5180598, 5180598, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3444225, 3411502, 2304300, 2085766]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 92838748, 100586637, 100586637, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 116878265, 114935772, 166854141, 182393695],[4246750, 4246750, 4246750, 4246750, 4246750, 3935458, 3935458, 4278231, 3935458, 3935458, 5164421, 4523276, 3009852, 3009852, 3009852, 3009852, 4523276, 4523276, 4523276, 4523276, 6212106, 3355516, 3411502, 2289894, 2085766]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334, 125436334, 125436334, 125436334, 125436334, 100586637, 100586637, 112282502, 108644954, 108644954, 90155649, 87986220, 150318081, 150318081, 150318081, 150318081, 87986220, 87986220, 87986220, 87986220, 68847845, 118283416, 114935772, 167636449, 182393695],[3115944, 3115944, 3115944, 3115944, 3115944, 3935458, 3935458, 3503738, 3630192, 3630192, 4413723, 4523276, 2565217, 2565217, 2565217, 2565217, 4523276, 4523276, 4523276, 4523276, 5837207, 3316181, 3411502, 2276869, 2085766]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604, 95658604, 95658604, 95658604, 95658604, 102033781, 102033781, 94174423, 102033781, 102033781, 78388666, 87986220, 130698786, 130698786, 130698786, 130698786, 87986220, 87986220, 87986220, 87986220, 65091544, 117057377, 114935772, 166907881, 182393695],[4143741, 4143741, 4143741, 4143741, 4143741, 3874295, 3874295, 4210781, 3874295, 3874295, 5104393, 4523276, 2978079, 2978079, 2978079, 2978079, 4523276, 4523276, 4523276, 4523276, 6183667, 3350502, 3411502, 2288999, 2085766]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104054573, 104054574, 98214122, 106410615, 106410615, 81013741, 87986220, 135075619, 135075619, 135075619, 135075619, 87986220, 87986220, 87986220, 87986220, 65929531, 117599094, 114935772, 167070416, 182393695],[3862973, 3862973, 3862973, 3862973, 3862973, 3789769, 3789769, 4035732, 3707865, 3707865, 4928753, 4523276, 2881982, 2881982, 2881982, 2881982, 4523276, 4523276, 4523276, 4523276, 6102046, 3335337, 3411502, 2286293, 2085766]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587, 88211587, 88211587, 88211587, 88211587, 97127255, 97127255, 89645832, 97127255, 97127255, 75445899, 87986220, 125792260, 125792260, 125792260, 125792260, 87986220, 87986220, 87986220, 87986220, 64152143, 116450100, 114935772, 166725676, 182393695],[4511895, 4511895, 4511895, 4511895, 4511895, 4081669, 4081669, 4439468, 4081669, 4081669, 5307917, 4523276, 3105980, 3105980, 3105980, 3105980, 4523276, 4523276, 4523276, 4523276, 6280090, 3367502, 3411502, 2292033, 2085766]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796, 131031796, 131031796, 131031796, 131031796, 100586637, 100586637, 115685148, 108644954, 108644954, 92366755, 87986220, 154004696, 154004696, 154004696, 154004696, 87986220, 87986220, 87986220, 87986220, 69553683, 118283416, 114935772, 167773352, 182393695],[2970767, 2970767, 2970767, 2970767, 2970767, 3935458, 3935458, 3388916, 3630192, 3630192, 4302066, 4523276, 2503835, 2503835, 2503835, 2503835, 4523276, 4523276, 4523276, 4523276, 5773151, 3316181, 3411502, 2274590, 2085766]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839, 106045839, 106045839, 106045839, 106045839, 100586638, 100586638, 100490985, 108644954, 108644954, 82493291, 87986220, 137542498, 137542498, 137542498, 137542498, 87986220, 87986220, 87986220, 87986220, 66401838, 117904418, 114935772, 167162024, 182393695],[3720546, 3720546, 3720546, 3720546, 3720546, 3935458, 3935458, 3939501, 3630192, 3630192, 4840773, 4523276, 2827819, 2827819, 2827819, 2827819, 4523276, 4523276, 4523276, 4523276, 6059183, 3326790, 3411502, 2284768, 2085766]⟩,
⟨48940,103096387827,12757792461,0,0,0,0,[82975087, 82975087, 82975087, 82975087, 82975087, 93677145, 93677145, 86461474, 93677145, 93677145, 73376641, 87986220, 122342150, 122342150, 122342150, 122342150, 87986220, 87986220, 87986220, 87986220, 63491586, 116023082, 114935772, 166597555, 182393695],[4812124, 4812124, 4812124, 4812124, 4812124, 4235893, 4235893, 4604811, 4235893, 4235893, 5465472, 4523276, 3202562, 3202562, 3202562, 3202562, 4523276, 4523276, 4523276, 4523276, 6347892, 3379456, 3411502, 2294166, 2085766]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 101072077, 101072078, 98707940, 106945645, 106945645, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 117665314, 114935772, 167090284, 182393695],[3828651, 3828651, 3828651, 3828651, 3828651, 3914941, 3914941, 4014861, 3689265, 3689265, 4909671, 4523276, 2870235, 2870235, 2870235, 2870235, 4523276, 4523276, 4523276, 4523276, 6092750, 3333484, 3411502, 2285962, 2085766]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010, 87018010, 87018010, 87018010, 87018010, 96340857, 96340857, 88920008, 96340857, 96340857, 74974245, 87986220, 125005862, 125005862, 125005862, 125005862, 87986220, 87986220, 87986220, 87986220, 64001579, 116352768, 115557309, 166696473, 182979321],[4572169, 4572169, 4572169, 4572169, 4572169, 4114906, 4114906, 4476121, 4114906, 4114906, 5340537, 4523276, 3127995, 3127995, 3127995, 3127995, 4523276, 4523276, 4523276, 4523276, 6295545, 3370227, 3392494, 2292519, 2078694]⟩,
⟨63174,105319407997,24232724181,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 115657237, 115657237, 106748504, 115657237, 115657237, 86559549, 101235231, 144322241, 144322241, 144322241, 144322241, 101235231, 101235231, 101235231, 101235231, 67699885, 118743542, 122083210, 167413792, 183573010],[3370697, 3370697, 3370697, 3370697, 3370697, 3389697, 3389697, 3696119, 3389697, 3389697, 4598979, 3908045, 2678964, 2678964, 2678964, 2678964, 3908045, 3908045, 3908045, 3908045, 5941385, 3303300, 3209810, 2280576, 2071525]⟩]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 109457357327198236 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 ![5000000000000,1490000000000,0,0] 109457357327198236 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 109457357327198236 ≤ 111891348787689135 := by decide +kernel
end pk1_14_14_10_0_v

namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10541033362,16432523046,0,228124365],
![0,0,0,0],
![0,0,0,0],
![570499373469,36914087187,0,0],
![0,19905000126,1119849517,617006228],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,1326090233445,77324214563,1424374369],
![7449438404693,0,0,0],
![722272552260,0,0,0],
![42917412264717,0,65212224907,0],
![18009515347122,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724924295,104636659187,31055784361,382229879]
  | some i => match i.val with
    | 1 => ![440573101747,113543476719,20567849139,406453582]
    | 3 => ![415824791001,113777932566,20567849139,433408958]
    | 4 => ![415824791001,113777932566,20567849139,433408958]
    | 5 => ![1072010609770,91016536392,20537834549,583578320]
    | 7 => ![1243625287710,91016536392,20537834549,583578320]
    | 9 => ![1001774606934,91016536392,20537834549,583578320]
    | 10 => ![1173270736949,91536363306,20643473324,578117432]
    | 12 => ![985523382599,91542389479,21895483605,573020196]
    | 13 => ![1373680970704,91016536392,20537834549,583578320]
    | 15 => ![1108946566793,91016536392,20537834549,583578320]
    | 16 => ![1004620419405,92259560079,20537834549,583578320]
    | 17 => ![1198202888750,91845292084,20537834549,583578320]
    | 18 => ![1232548654439,92502265314,23431464824,537972870]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113515452820,20561838327,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 74737790, 74737790, 53275960, 75864421, 75864421, 62445033, 75623200, 136839670, 136839670, 136839670, 136839670, 75623200, 75623200, 75623200, 75623200, 60738826, 114243557, 116695457, 166063633, 182393695],[5984854, 5984854, 5984854, 5984854, 5984854, 5357139, 5357139, 7600796, 5278972, 5278972, 6455314, 5295655, 2843250, 2843250, 2843250, 2843250, 5295655, 5295655, 5295655, 5295655, 6643332, 3435565, 3360633, 2303056, 2085766]⟩,
⟨66736,113515452820,20561838327,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 116695457, 165988896, 182393695],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3360633, 2304300, 2085766]⟩,
⟨66736,113515452820,20561838327,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 72092659, 72092659, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 116695457, 165988896, 182393695],[6209301, 6209301, 6209301, 6209301, 6209301, 5567664, 5567664, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3360633, 2304300, 2085766]⟩,
⟨53888,90993917661,17184921875,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 100406547, 100406547, 81253106, 115703589, 115703589, 80625128, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66542346, 117995249, 116695457, 167189277, 182393695],[3831211, 3831211, 3831211, 3831211, 3831211, 3943070, 3943070, 4914519, 3388400, 3388400, 4951861, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6046432, 3324248, 3360633, 2284314, 2085766]⟩,
⟨49888,90993917661,14983801686,0,0,0,0,[108744431, 108744431, 108744431, 108744431, 108744431, 100406547, 100406547, 94134004, 134045855, 134045855, 88995386, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69214332, 119722558, 116695457, 167707532, 182393695],[3626734, 3626734, 3626734, 3626734, 3626734, 3943070, 3943070, 4212823, 2904591, 2904591, 4472315, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5803948, 3275894, 3360633, 2275685, 2085766]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 100406547, 100406547, 75981388, 108196717, 108196717, 77199463, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65448792, 117288320, 116695457, 166977173, 182393695],[4116578, 4116578, 4116578, 4116578, 4116578, 3943070, 3943070, 5270882, 3645774, 3645774, 5186639, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6146998, 3344037, 3360633, 2287846, 2085766]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 103994052, 103994052, 88853386, 126526309, 126526309, 85563937, 78169359, 146831634, 146831634, 146831634, 146831634, 78169359, 78169359, 78169359, 78169359, 68118931, 119014435, 116788612, 167495070, 182481468],[3486187, 3486187, 3486187, 3486187, 3486187, 3791873, 3791873, 4479485, 3085432, 3085432, 4658181, 5119560, 2623868, 2623868, 2623868, 2623868, 5119560, 5119560, 5119560, 5119560, 5903356, 3295717, 3358026, 2279223, 2084706]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065, 94739065, 94739065, 94739065, 94739065, 104022218, 104022218, 74761620, 106459780, 106459780, 76406834, 82768741, 155471013, 155471013, 155471013, 155471013, 82768741, 82768741, 82768741, 82768741, 65195766, 117124751, 118296429, 166928096, 183171024],[4182606, 4182606, 4182606, 4182606, 4182606, 3790894, 3790894, 5355242, 3706156, 3706156, 5241458, 4824394, 2479421, 2479421, 2479421, 2479421, 4824394, 4824394, 4824394, 4824394, 6172969, 3348616, 3315816, 2288663, 2076379]⟩,
⟨46746,90993917661,12914067005,0,0,0,0,[108744431, 108744431, 108744431, 108744431, 108744431, 100406547, 100406547, 103895605, 138733145, 138733145, 95338665, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 71239257, 120094354, 116695457, 168100284, 182393695],[3626734, 3626734, 3626734, 3626734, 3626734, 3943070, 3943070, 3795605, 2801678, 2801678, 4157264, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5635587, 3265486, 3360633, 2269146, 2085766]⟩,
⟨49416,90993917661,14793248844,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 100406547, 100406547, 84025403, 119651311, 119651311, 82426620, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 67117425, 118367010, 116695457, 167300819, 182393695],[3701148, 3701148, 3701148, 3701148, 3701148, 3943070, 3943070, 4749668, 3277888, 3277888, 4844738, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5994243, 3313841, 3360633, 2282457, 2085766]⟩,
⟨48940,92236643094,15016739006,0,0,0,0,[96574877, 96574877, 96574877, 96574877, 96574877, 107374248, 107374248, 76194987, 108500879, 108500879, 77338263, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 65493100, 117316963, 116695457, 166985767, 182393695],[4105015, 4105015, 4105015, 4105015, 4105015, 3674366, 3674366, 5256109, 3635200, 3635200, 5177039, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6142450, 3343235, 3360633, 2287703, 2085766]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105437974, 105437974, 90724727, 129191079, 129191079, 86779971, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 68507118, 119265379, 116695457, 167570362, 182393695],[3402941, 3402941, 3402941, 3402941, 3402941, 3741677, 3741677, 4384986, 3011181, 3011181, 4585872, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5868128, 3288692, 3360633, 2277969, 2085766]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 108508644, 108508644, 93302609, 132861957, 132861957, 88455129, 88292530, 165846779, 165846779, 165846779, 165846779, 88292530, 88292530, 88292530, 88292530, 69041869, 119611069, 120107293, 167674081, 183788439],[3310515, 3310515, 3310515, 3310515, 3310515, 3634930, 3634930, 4254807, 2930584, 2930584, 4499597, 4507808, 2306667, 2306667, 2306667, 2306667, 4507808, 4507808, 4507808, 4507808, 5819599, 3279015, 3265124, 2276242, 2068923]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 149274338, 149274338, 109528162, 155966978, 155966978, 98998810, 115591104, 202924354, 216942228, 216942228, 216942228, 115591104, 115591104, 115591104, 115591104, 72407663, 121786890, 129056590, 168326907, 184328750],[2789957, 2789957, 2789957, 2789957, 2789957, 2582595, 2582595, 3599488, 2471164, 2471164, 4002568, 3391548, 1837843, 1722428, 1722428, 1722428, 3391548, 3391548, 3391548, 3391548, 5542593, 3218106, 3014600, 2265373, 2062398]⟩]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 116249413635149128 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 ![5000000000000,1490000000000,0,0] 116249413635149128 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 116249413635149128 ≤ 118791244965702127 := by decide +kernel
end pk1_14_14_12_0_v

namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228742720925,0,0,39962810],
![0,0,0,2897438],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![399624929975,39427580979,6417791443,554188884],
![0,21707897096,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,303612862108,71959276724,561572996],
![7449438404694,216845791695,0,1110882838],
![324962530733,0,0,0],
![43314722286245,806034358940,42129968677,0],
![18009515347122,0,25638437127,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724924295,122022171025,27730865462,382229877]
  | some i => match i.val with
    | 1 => ![440573101747,124573084619,18078664156,406453582]
    | 3 => ![415824791001,124573084619,18078664156,432160014]
    | 4 => ![415824791001,124573084619,18078664156,432160014]
    | 5 => ![1072010609770,102729889378,18048649566,660431341]
    | 7 => ![1234206688208,102729889378,18048649566,660431341]
    | 9 => ![1068772728185,102854499860,18048649566,660431341]
    | 10 => ![1173270736949,103140968647,18075273850,660431341]
    | 12 => ![998574914215,102729889378,19762475388,660428520]
    | 13 => ![1376657252121,102729889378,18048649566,660431341]
    | 15 => ![1108946566793,102729889378,18048649566,660431341]
    | 16 => ![1122722630374,103344758319,18048649566,660431341]
    | 17 => ![1198202888750,102807685891,18048649566,660431341]
    | 18 => ![1133786661825,103652754220,22863035007,566203666]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 75466498, 75466498, 69653538, 75466498, 75466498, 64753350, 78418656, 107964386, 107964386, 107964386, 107964386, 78418656, 78418656, 78418656, 78418656, 60738826, 114243557, 113681816, 166063633, 182393695],[5984854, 5984854, 5984854, 5984854, 5984854, 5306492, 5306492, 5764089, 5306492, 5306492, 6218380, 5102318, 3653851, 3653851, 3653851, 3653851, 5102318, 5102318, 5102318, 5102318, 6643332, 3435565, 3455093, 2303056, 2085766]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994463, 113681816, 165988896, 182393695],[6209301, 6209301, 6209301, 6209301, 6209301, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3444225, 3455093, 2304300, 2085766]⟩,
⟨66736,124542414249,18073250605,128310011,3035499,94698049,4184339,[64841801, 64841801, 64841801, 64841802, 64841801, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 113994462, 113681816, 165988896, 182393695],[6209302, 6209302, 6209302, 6209301, 6209302, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3444225, 3455093, 2304300, 2085766]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 104400062, 104400062, 97630684, 104400062, 104400062, 82933445, 87986220, 138276375, 138276375, 138276375, 138276375, 87986220, 87986220, 87986221, 87986220, 66542346, 116992937, 113681816, 167189277, 182393695],[3831211, 3831211, 3831211, 3831211, 3831211, 3777759, 3777759, 4060391, 3777759, 3777759, 4814600, 4523276, 2811706, 2811706, 2811706, 2811706, 4523276, 4523276, 4523276, 4523276, 6046432, 3352306, 3455093, 2284314, 2085766]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210, 118645210, 118645210, 118645210, 118645210, 104400062, 104400062, 109804656, 104400062, 104400062, 90844330, 87986221, 151466330, 151466330, 151466330, 151466330, 87986220, 87986220, 87986220, 87986220, 69067689, 116992937, 113681816, 167679089, 182393695],[3306053, 3306053, 3306053, 3306053, 3306053, 3777759, 3777759, 3589877, 3777759, 3777759, 4378946, 4523276, 2546099, 2546099, 2546099, 2546099, 4523276, 4523276, 4523276, 4523276, 5817256, 3352306, 3455093, 2276159, 2085766]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905, 102741905, 102741905, 102741905, 102741905, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 87986220, 138013071, 138013071, 138013071, 138013071, 87986220, 87986220, 87986220, 87986220, 66491934, 116992937, 113681816, 167179499, 182393695],[3844366, 3844366, 3844366, 3844366, 3844366, 3738993, 3738993, 4070663, 3738993, 3738993, 4823991, 4523276, 2817487, 2817487, 2817487, 2817487, 4523276, 4523276, 4523276, 4523276, 6051007, 3352306, 3455093, 2284477, 2085766]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 108078747, 108078748, 105230963, 108078748, 108078748, 87872255, 87986220, 146510938, 146510938, 146510938, 146510938, 87986220, 87986220, 87986220, 87986220, 68118931, 116992937, 113681816, 167495070, 182393695],[3486187, 3486187, 3486187, 3486187, 3486187, 3649875, 3649875, 3748874, 3649875, 3649875, 4529031, 4523276, 2630910, 2630910, 2630910, 2630910, 4523276, 4523276, 4523276, 4523276, 5903356, 3352306, 3455093, 2279223, 2085766]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731, 95993731, 95993731, 95993731, 95993731, 99806624, 99806624, 92118817, 99806624, 99806624, 79351726, 87986220, 132304513, 132304513, 132304513, 132304513, 87986220, 87986220, 87986220, 87986220, 65398976, 117256116, 115702707, 166967510, 183203645],[4129577, 4129577, 4129577, 4129577, 4129577, 3968425, 3968425, 4314586, 3968425, 3968425, 5037787, 4523276, 2942823, 2942823, 2942823, 2942823, 4523276, 4523276, 4523276, 4523276, 6152111, 3344939, 3388424, 2288007, 2075985]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428, 131707428, 131707428, 131707428, 131707428, 104400062, 104400062, 120496567, 104400062, 104400062, 97792142, 87986221, 163050538, 163050538, 163050538, 163050538, 87986221, 87986221, 87986221, 87986221, 71285596, 116992937, 113681816, 168109272, 182393695],[2955933, 2955933, 2955933, 2955933, 2955933, 3777759, 3777759, 3254226, 3777759, 3777759, 4053567, 4523276, 2353224, 2353224, 2353224, 2353224, 4523276, 4523276, 4523276, 4523276, 5631898, 3352306, 3455093, 2268997, 2085766]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 104400062, 104400062, 100402980, 104400062, 104400062, 84734937, 87986221, 141280034, 141280034, 141280034, 141280034, 87986221, 87986221, 87986221, 87986221, 67117425, 116992937, 113681816, 167300819, 182393695],[3701148, 3701148, 3701148, 3701148, 3701148, 3777759, 3777759, 3943220, 3777759, 3777759, 4707477, 4523276, 2745758, 2745758, 2745758, 2745758, 4523276, 4523276, 4523276, 4523276, 5994243, 3352306, 3455093, 2282457, 2085766]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138, 107928138, 107928138, 107928138, 107928138, 109902430, 109902430, 101436972, 109902430, 109902430, 85406846, 87986221, 142400318, 142400318, 142400318, 142400318, 87986221, 87986221, 87986221, 87986221, 67331914, 116992937, 113681816, 167342421, 182393695],[3655111, 3655111, 3655111, 3655111, 3655111, 3586478, 3586478, 3899519, 3586478, 3586478, 4667523, 4523276, 2721162, 2721162, 2721162, 2721162, 4523276, 4523276, 4523276, 4523276, 5974778, 3352306, 3455093, 2281764, 2085766]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 105096251, 105096252, 107102304, 105096252, 105096252, 89088288, 87986221, 148538452, 148538452, 148538452, 148538452, 87986221, 87986221, 87986221, 87986221, 68507118, 116992937, 113681816, 167570362, 182393695],[3402941, 3402941, 3402941, 3402941, 3402941, 3753557, 3753557, 3683819, 3753557, 3753557, 4467623, 4523276, 2594847, 2594847, 2594847, 2594847, 4523276, 4523276, 4523276, 4523276, 5868128, 3352306, 3455093, 2277969, 2085766]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740, 108991740, 108991740, 108991740, 108991740, 110802175, 110802175, 102267413, 110802175, 110802175, 85946482, 94698049, 143300063, 143300063, 143300063, 143300063, 94698049, 94698049, 94698049, 94698049, 67504179, 118617027, 119358150, 167375833, 183541593],[3618136, 3618136, 3618136, 3618136, 3618136, 3555199, 3555199, 3864420, 3555199, 3555199, 4635434, 4184339, 2701407, 2701407, 2701407, 2701407, 4184339, 4184339, 4184339, 4184339, 5959145, 3306842, 3286095, 2281208, 2071904]⟩,
⟨72374,121992112727,27723053214,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 136413246, 136413246, 125905739, 136413246, 136413246, 101307127, 122686606, 168911134, 168911134, 168911134, 168911134, 122686606, 122686606, 122686606, 122686606, 72407663, 121786890, 125057650, 168326907, 184328750],[2789957, 2789957, 2789957, 2789957, 2789957, 2852613, 2852613, 3102804, 2852613, 2852613, 3905007, 3192919, 2255646, 2255646, 2255646, 2255646, 3192919, 3192919, 3192919, 3192919, 5542593, 3218106, 3126545, 2265373, 2062398]⟩]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 117510632197851831 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 ![5000000000000,1490000000000,0,0] 117510632197851831 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 117510632197851831 ≤ 120052463528404830 := by decide +kernel
end pk1_14_14_8_0_v

namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849741835399,0,0,17118688],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1253918130213,14419770057,12192823541,0],
![0,79298344995,0,493400638],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1729046616096,484653483626,81538081533,1338710181],
![8995101789320,0,0,0],
![41820983067241,0,0,138778677],
![0,799769760556,28265956851,0],
![18056788425802,0,26061776997,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548245564,124217667424,20602941261,461791871]
  | some i => match i.val with
    | 1 => ![440573087070,131043418778,16618425609,406453582]
    | 3 => ![415824867842,131043418778,16618425609,431497043]
    | 4 => ![415824867842,131043418778,16618425609,431497043]
    | 5 => ![757225638371,112263774439,16588411191,581807978]
    | 7 => ![981157700991,112217020960,16588411191,549276900]
    | 9 => ![778044044730,112299918928,16588411191,565535323]
    | 10 => ![828842823871,112350391096,16588411191,549276900]
    | 12 => ![699883543610,112217020960,16980166290,631488974]
    | 13 => ![1030708415529,112217020960,16588411191,549276900]
    | 15 => ![833188698071,112217020960,16588411191,549276900]
    | 16 => ![699883543610,112217020960,16588411191,631488974]
    | 17 => ![835422233691,112275898996,16588411191,549276900]
    | 18 => ![699883620028,112217020960,17104054016,631488974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 90931436, 90931436, 100966662, 90931436, 90931436, 126768133, 95956174, 175692576, 175692576, 175692576, 175692576, 95956174, 95956174, 95956174, 95956174, 67388104, 133850054, 130061845, 166528777, 182896826],[6595610, 6595610, 6595610, 6595610, 6595610, 4374547, 4374547, 3919396, 4374547, 4374547, 3078662, 4131165, 2166686, 2166686, 2166686, 2166686, 4131165, 4131165, 4131165, 4131165, 5969679, 2908890, 2992063, 2295311, 2079690]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 133850054, 130061845, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 3112453, 4169781, 2186888, 2186888, 2186888, 2186888, 4169781, 4169781, 4169781, 4169781, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,131011195900,16613362431,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 89258511, 89258511, 99109113, 89258511, 89258511, 125561062, 95042491, 174019651, 174019651, 174019651, 174019651, 95042491, 95042491, 95042491, 95042491, 67002779, 133850054, 130061845, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 4459027, 4459027, 3997906, 4459027, 4459027, 3112453, 4169781, 2186888, 2186888, 2186888, 2186888, 4169781, 4169781, 4169781, 4169781, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120614223, 108586318, 108586318, 139535502, 103503336, 193387337, 193387337, 193387337, 193387337, 103503336, 103503336, 103503336, 103503336, 71463753, 133850054, 130061845, 167319285, 182896826],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3250933, 3632230, 3632230, 2784061, 3812184, 1953010, 1953010, 1953010, 1953010, 3812184, 3812184, 3812184, 3812184, 5617719, 2908890, 2992063, 2282150, 2079690]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 150457453, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74950300, 133850054, 130061845, 167995532, 182896826],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 2562896, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342193, 2908890, 2992063, 2270890, 2079690]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722, 96031722, 96031722, 96031722, 96031722, 110033461, 110033461, 121051310, 110033461, 110033461, 140550891, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 71787889, 133850054, 130061845, 167382154, 182896826],[4127972, 4127972, 4127972, 4127972, 4127972, 3581922, 3581922, 3238697, 3581922, 3581922, 2761767, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5591921, 2908890, 2992063, 2281103, 2079690]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112054253, 112054253, 121051310, 112054253, 112054253, 143028525, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72578809, 133850054, 130061845, 167535560, 182896826],[3862973, 3862973, 3862973, 3862973, 3862973, 3511673, 3511673, 3238697, 3511673, 3511673, 2707369, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5528972, 2908890, 2992063, 2278549, 2079690]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130523710, 167146119, 183332005],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 2908890, 2981922, 2285033, 2074435]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310, 121051310, 121051310, 121051310, 121051310, 106714413, 106714413, 121051310, 106714413, 106714413, 152874229, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75721792, 133850055, 130061845, 168145169, 182896826],[3238697, 3238697, 3238697, 3238697, 3238697, 3697304, 3697304, 3238697, 3697304, 3697304, 2522657, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5288836, 2908890, 2992063, 2268399, 2079690]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049, 102838049, 102838049, 102838049, 102838049, 106714413, 106714413, 121051310, 106714413, 106714413, 143240483, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72646471, 133850054, 130061845, 167548684, 182896826],[3840302, 3840302, 3840302, 3840302, 3840302, 3697304, 3697304, 3238697, 3697304, 3697304, 2702715, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5523587, 2908890, 2992063, 2278330, 2079690]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130061845, 167146119, 182896826],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 2908890, 2992063, 2285033, 2079690]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 121051310, 109071757, 109071757, 143349417, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 133850054, 130061845, 167555429, 182896826],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3238697, 3615355, 3615355, 2700323, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5520819, 2908890, 2992063, 2278218, 2079690]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585, 86384585, 86384585, 86384585, 86384585, 104750039, 104750039, 116310292, 104750039, 104750039, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70570954, 133850054, 130669769, 167146119, 183469625],[4609383, 4609383, 4609383, 4609383, 4609383, 3765592, 3765592, 3371416, 3765592, 3765592, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5688777, 2908890, 2978716, 2285033, 2072773]⟩,
⟨63174,124187082334,20596889904,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 121153441, 121153441, 134523979, 121153441, 121153441, 148574332, 112462211, 202924354, 205914582, 205914582, 205914582, 112462211, 112462211, 112462211, 112462211, 74349163, 138599134, 134760639, 167878936, 184076141],[3370697, 3370697, 3370697, 3370697, 3370697, 3235838, 3235838, 2894093, 3235838, 3235838, 2594250, 3497491, 1837843, 1813224, 1813224, 1813224, 3497491, 3497491, 3497491, 3497491, 5388070, 2804620, 2888897, 2272832, 2065449]⟩]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 115487661945744115 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 ![5000000000000,1490000000000,0,0] 115487661945744115 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 115487661945744115 ≤ 117921653406235014 := by decide +kernel
end pk1_14_2_2_0_v

namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258692368015,0,0,418518808],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,3899989485,0,22802862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1669905700365,12375886660,13028992277,0],
![0,91215139823,0,446184553],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1069042239829,207156794653,0,1593415928],
![4975917666357,173585525739,78025018992,0],
![0,0,0,0],
![41617322543063,680322940624,19192661550,0],
![16794677047302,202044862218,23828200219,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1448724826798,132065196821,25810171577,382227251]
  | some i => match i.val with
    | 1 => ![440573141266,121630128820,18742836577,406453582]
    | 3 => ![415824980402,121630128820,18742836577,432160014]
    | 4 => ![415824980402,121630128820,18742836577,432160014]
    | 5 => ![1106994208089,119757240996,18712822412,507953970]
    | 7 => ![1293861169299,119757240996,18712822412,487009356]
    | 9 => ![1127084438787,119796164122,18712822412,498756049]
    | 10 => ![1173270445329,119885645044,18712822412,487009356]
    | 12 => ![1010548376512,119757240996,20128447004,559090530]
    | 13 => ![1375863219228,119757240996,18712822412,487009356]
    | 15 => ![1108946275173,119757240996,18712822412,507060242]
    | 16 => ![1091210114855,119757240996,18712822412,515180536]
    | 17 => ![1198202928269,119781541387,18712822412,487009356]
    | 18 => ![1010548376512,119757240996,21749640445,559090530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2862858,100334165,3946129,[67220893, 67220893, 67220893, 67220893, 67220893, 100095183, 100095183, 135353936, 100095183, 100095183, 169402842, 104761342, 192783669, 192783669, 192783669, 192783669, 104761342, 104761342, 104761342, 104761342, 70722064, 133179726, 129410489, 154422962, 169722927],[5984854, 5984854, 5984854, 5984854, 5984854, 3956230, 3956230, 2875871, 3956230, 3956230, 2247459, 3765199, 1960299, 1960299, 1960299, 1960299, 3765199, 3765199, 3765199, 3765199, 5676750, 2923607, 3006364, 2496871, 2242129]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 133179726, 129410489, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 2267556, 3791149, 1976887, 1976887, 1976887, 1976887, 3791149, 3791149, 3791149, 3791149, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,121600164590,18737263663,128310011,3035499,94698049,4184339,[64841801, 64841801, 64841801, 64841801, 64841802, 98721512, 98721512, 133496387, 98721512, 98721512, 168195770, 104014871, 191409999, 191409999, 191409999, 191409999, 104014871, 104014871, 104014871, 104014871, 70336738, 133179726, 129410489, 154348225, 169722927],[6209302, 6209302, 6209302, 6209302, 6209301, 4014288, 4014288, 2916655, 4014288, 4014288, 2267556, 3791149, 1976887, 1976887, 1976887, 1976887, 3791149, 3791149, 3791149, 3791149, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 136554239, 122726253, 122726253, 170456466, 114150349, 214417546, 170456466, 170456466, 214417546, 114150349, 114150349, 114150349, 114150349, 77070268, 133179726, 129410489, 155654252, 169722927],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2849517, 3191809, 3191809, 2229916, 3438805, 1743215, 2229916, 2229916, 1743215, 3438805, 3438805, 3438805, 3438805, 5195574, 2923607, 3006364, 2476371, 2242129]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841, 124379841, 124379841, 124379841, 124379841, 122726253, 122726253, 136554239, 122726253, 122726253, 198403381, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79979728, 133179727, 129410489, 156218567, 169722927],[3145519, 3145519, 3145519, 3145519, 3145519, 3191809, 3191809, 2849517, 3191809, 3191809, 1892437, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4994353, 2923607, 3006364, 2466975, 2242129]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 136554239, 123841373, 123841373, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77383068, 133179726, 129410489, 155714922, 169722927],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2849517, 3160593, 3160593, 2229916, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5173941, 2923607, 3006364, 2475360, 2242129]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 136554239, 126404937, 126404937, 192521746, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78102169, 133179726, 129410489, 155854398, 169722927],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2849517, 3088829, 3088829, 1963462, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5124207, 2923607, 3006364, 2473038, 2242129]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 146887212, 117372997, 117372997, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 133179727, 131079849, 155362997, 170562803],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2622648, 3341667, 3341667, 2229916, 3438806, 1779080, 1779080, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5299428, 2923607, 2969712, 2481220, 2228632]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741, 132262741, 132262741, 132262741, 132262741, 122726253, 122726253, 136554239, 122726253, 122726253, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81256470, 133179726, 129410489, 156466203, 169722927],[2943741, 2943741, 2943741, 2943741, 2943741, 3191809, 3191809, 2849517, 3191809, 3191809, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4914319, 2923607, 3006364, 2462852, 2242129]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122726252, 122726252, 136554239, 122726252, 122726252, 189384429, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3191809, 3191809, 2849517, 3191809, 3191809, 2001348, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 5193472, 2923607, 3006364, 2476272, 2242129]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824, 104898824, 104898824, 104898824, 104898824, 121850151, 121850151, 136554239, 121850151, 121850151, 188519365, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 76824514, 133179726, 129410489, 155606586, 169722927],[3760420, 3760420, 3760420, 3760420, 3760420, 3216335, 3216335, 2849517, 3216335, 3216335, 2011794, 3438806, 1743215, 1743215, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5212571, 2923607, 3006364, 2477164, 2242129]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 136554239, 123422442, 123422442, 170456466, 114150348, 214417546, 170456466, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2849517, 3172320, 3172320, 2229916, 3438806, 1743215, 2229916, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5097360, 2923607, 3006364, 2471785, 2242129]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739, 97144739, 97144739, 97144739, 97144739, 117372997, 117372997, 158717900, 117372997, 117372997, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 75568635, 133179726, 132991175, 155362997, 170562803],[4080930, 4080930, 4080930, 4080930, 4080930, 3341667, 3341667, 2425361, 3341667, 3341667, 2059302, 3438806, 1779080, 1779080, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5299428, 2923607, 2927747, 2481220, 2228632]⟩,
⟨72374,132032728775,25802820185,0,0,0,0,[139266981, 139266981, 139266981, 139266981, 139266981, 141694079, 141694079, 188105049, 141694079, 141694079, 205956619, 127366765, 234382566, 234382566, 170456466, 234382566, 127366765, 127366765, 127366765, 127366765, 82390901, 141750674, 137738863, 156686236, 171657981],[2789957, 2789957, 2789957, 2789957, 2789957, 2736668, 2736668, 2016797, 2736668, 2736668, 1812877, 3061904, 1578834, 1578834, 2229916, 1578834, 3061904, 3061904, 3061904, 3061904, 4846862, 2735425, 2823508, 2459188, 2215407]⟩]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 123152302197831999 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 ![5000000000000,1490000000000,0,0] 123152302197831999 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 123152302197831999 ≤ 125694133528384998 := by decide +kernel
end pk1_18_18_0_0_v

namespace pk1_18_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3184919878,0,0],
![1426237646216,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1694685831206,103724133612,9790061210,426804553],
![0,0,3834651758,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![925914723063,205099111751,0,1511730018],
![4975917666356,175643208641,78025018992,0],
![0,0,0,81685910],
![39529346870543,882367802841,13703148556,0],
![16137207159945,0,23140460702,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548369170,121033022740,21216627934,461791931]
  | some i => match i.val with
    | 1 => ![440573157249,124269774199,18147115886,406453582]
    | 3 => ![415824991449,124269774199,18147115886,431497043]
    | 4 => ![415824991449,124269774199,18147115886,431497043]
    | 5 => ![757225708550,120339203472,18117101748,581807978]
    | 7 => ![990923404819,120339203472,18117101748,529192217]
    | 9 => ![742206878596,120389715856,18117101748,594632611]
    | 10 => ![828842894050,120460251352,18117101748,529230380]
    | 12 => ![663612640658,120339203472,18594162802,667959727]
    | 13 => ![1054498868669,120339203472,18117101748,529192217]
    | 15 => ![853506491753,120339203472,18117101748,529192217]
    | 16 => ![663612584791,120339203472,18117101748,667959727]
    | 17 => ![835421972730,120356147696,18117101748,529192217]
    | 18 => ![663612640658,120339203472,21015637112,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 133179726, 129410489, 148117535, 162860960],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 2158341, 3615124, 1864366, 1864366, 1864366, 1864366, 3615124, 3615124, 3615124, 3615124, 5676750, 2923607, 3006364, 2601856, 2356380]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2172917, 3641074, 1880954, 1880954, 1880954, 1880954, 3641074, 3641074, 3641074, 3641074, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2172917, 3641074, 1880954, 1880954, 1880954, 1880954, 3641074, 3641074, 3641074, 3641074, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 189151046, 114150349, 214417546, 214417546, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 74797713, 133179726, 129410489, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 2004166, 3438805, 1743215, 1743215, 2229916, 2229916, 3438805, 3438805, 3438805, 3438805, 5352746, 2923607, 3006364, 2588694, 2356380]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78436309, 133179726, 129410489, 149613781, 162860960],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 1866524, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5101098, 2923607, 3006364, 2576943, 2356380]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 170456466, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 74563876, 133179726, 129410489, 148862688, 162860960],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 2229916, 3438805, 1743215, 1743215, 1743215, 1743215, 3438805, 3438805, 3438805, 3438805, 5370981, 2923607, 3006364, 2589449, 2356380]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380764, 132206956, 122380764, 122380764, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 133179726, 129410489, 149124318, 162860960],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 2229916, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5275628, 2923607, 3006364, 2585093, 2356380]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129973337, 148625343, 163343103],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 2059302, 3438806, 1779080, 1779080, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5468374, 2923607, 2994006, 2593401, 2348352]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912827, 118912827, 132206956, 118912827, 118912827, 203650111, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 79426159, 133179726, 129410489, 149805771, 162860960],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 1831868, 3438806, 1743215, 2229916, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5032639, 2923607, 3006364, 2573747, 2356380]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912827, 118912827, 132206956, 118912827, 118912827, 193846997, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76296772, 133179726, 129410489, 149198799, 162860960],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 1947459, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5249070, 2923607, 3006364, 2583853, 2356380]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 170456466, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179726, 129410489, 148625343, 162860960],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 2229916, 3438806, 1779080, 1779080, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2923607, 3006364, 2593401, 2356380]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 133179726, 129410489, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5268543, 2923607, 3006364, 2584762, 2356380]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 153361619, 115997570, 115997570, 184585201, 114150348, 170456466, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 132828164, 148625343, 163343103],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2514543, 3380170, 3380170, 2059302, 3438806, 2229916, 1779080, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2923607, 2931326, 2593401, 2348352]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 170456466, 170456466, 225543865, 170456466, 122563691, 122563691, 122563691, 122563691, 77683123, 133662885, 133030528, 149467694, 164040275],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2493687, 2960927, 2960927, 2229916, 3196360, 2229916, 2229916, 1651607, 2229916, 3196360, 3196360, 3196360, 3196360, 5153189, 2912999, 2926883, 2579376, 2336745]⟩]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 113254685553808514 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 ![5000000000000,1490000000000,0,0] 113254685553808514 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 113254685553808514 ≤ 115688677014299413 := by decide +kernel
end pk1_18_18_18_0_v

namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54884163482,0,0,520851954],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426237646216,3184919878,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1694685831206,103724133612,13624712968,0],
![0,0,0,426804553],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![925914723063,380742320391,0,1593415928],
![4975917666356,0,78025018992,0],
![41617322543063,0,0,0],
![0,882367802841,18900067405,0],
![16794677047302,0,24120794363,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942548358126,121033022740,21216627934,461791421]
  | some i => match i.val with
    | 1 => ![440573141268,124269774199,18147115886,406453582]
    | 3 => ![415824980404,124269774199,18147115886,431497043]
    | 4 => ![415824980404,124269774199,18147115886,431497043]
    | 5 => ![757225692569,120339203472,18117101723,581807978]
    | 7 => ![990923388838,120339203472,18117101723,529192217]
    | 9 => ![742206862615,120389715856,18117101723,594632611]
    | 10 => ![828842878069,120460251352,18117101723,529230380]
    | 12 => ![663612629614,120339203472,18594178940,667959727]
    | 13 => ![1054498852689,120339203472,18117101723,529192217]
    | 15 => ![853506475773,120339203472,18117101723,529192217]
    | 16 => ![663612568810,120339203472,18117101723,667959727]
    | 17 => ![835421956749,120356147696,18117101723,529192217]
    | 18 => ![663612629614,120339203472,18551134566,667959727]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2862858,100334165,3946129,[61152837, 61152837, 61152837, 61152837, 61152837, 106664081, 106664081, 132206956, 106664081, 106664081, 176383678, 109078400, 200727994, 200727994, 200727994, 200727994, 109078400, 109078400, 109078400, 109078400, 70722064, 133179726, 129410489, 154422962, 169722927],[6595610, 6595610, 6595610, 6595610, 6595610, 3699054, 3699054, 2944965, 3699054, 3699054, 2158341, 3615124, 1864366, 1864366, 1864366, 1864366, 3615124, 3615124, 3615124, 3615124, 5676750, 2923607, 3006364, 2496871, 2242129]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 170456466, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2172917, 3641074, 1880954, 2229916, 1880954, 1880954, 3641074, 3641074, 3641074, 3641074, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,124239176606,18141685911,128310011,3035499,94698049,4184339,[58098201, 58098201, 58098201, 58098201, 58098201, 105290410, 105290410, 132206956, 105290410, 105290410, 175176606, 108331928, 199354323, 199354323, 199354323, 199354323, 108331928, 108331928, 108331928, 108331928, 70336738, 133179726, 129410489, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3746807, 3746807, 2944965, 3746807, 3746807, 2172917, 3641074, 1880954, 1880954, 1880954, 1880954, 3641074, 3641074, 3641074, 3641074, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912828, 132206956, 118912828, 118912828, 170456466, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 74797713, 133179726, 129410489, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2944965, 3298561, 3298561, 2229916, 3438806, 1743215, 2229916, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 5352746, 2923607, 3006364, 2483710, 2242129]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794, 122306794, 122306794, 122306794, 122306794, 118912827, 118912827, 132206956, 118912827, 118912827, 200549306, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78436309, 133179726, 129410489, 155919208, 169722927],[3203551, 3203551, 3203551, 3203551, 3203551, 3298561, 3298561, 2944965, 3298561, 3298561, 1866524, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5101098, 2923607, 3006364, 2471959, 2242129]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441, 91608441, 91608441, 91608441, 91608441, 120359971, 120359971, 132206956, 120359971, 120359971, 188418529, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 74563876, 133179727, 129410489, 155168115, 169722927],[4340359, 4340359, 4340359, 4340359, 4340359, 3258050, 3258050, 2944965, 3258050, 3258050, 2013011, 3438806, 1743215, 1743215, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5370981, 2923607, 3006364, 2484465, 2242129]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 132206956, 122380763, 122380763, 192644069, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 75912769, 133179727, 129410489, 155429745, 169722927],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2944965, 3201481, 3201481, 1961985, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5275628, 2923607, 3006364, 2480109, 2242129]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135690864, 115997570, 115997570, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129973337, 154930770, 170205070],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2868473, 3380170, 3380170, 2059302, 3438806, 1779080, 2229916, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2923607, 2994006, 2488416, 2234102]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744, 130153744, 130153744, 130153744, 130153744, 118912828, 118912828, 132206956, 118912828, 118912828, 203650111, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79426159, 133179726, 129410489, 156111198, 169722927],[2990045, 2990045, 2990045, 2990045, 2990045, 3298561, 3298561, 2944965, 3298561, 3298561, 1831868, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5032639, 2923607, 3006364, 2468762, 2242129]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816, 105345816, 105345816, 105345816, 105345816, 118912828, 118912828, 132206956, 118912828, 118912828, 193846997, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76296772, 133179727, 129410489, 155504226, 169722927],[3744881, 3744881, 3744881, 3744881, 3744881, 3298561, 3298561, 2944965, 3298561, 3298561, 1947459, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5249070, 2923607, 3006364, 2478868, 2242129]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 132206956, 115997570, 115997570, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129410489, 154930770, 169722927],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2944965, 3380170, 3380170, 2059302, 3438806, 1779080, 1779080, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2923607, 3006364, 2488416, 2242129]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 132206956, 119398268, 119398268, 192964961, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76015205, 133179726, 129410489, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 2944965, 3284972, 3284972, 1958110, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5268543, 2923607, 3006364, 2479778, 2242129]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 115997570, 115997570, 135374322, 115997570, 115997570, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 73340186, 133179727, 129922198, 154930770, 170205070],[4875592, 4875592, 4875592, 4875592, 4875592, 3380170, 3380170, 2875423, 3380170, 3380170, 2059302, 3438806, 2229916, 2229916, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5468374, 2923607, 2995129, 2488416, 2234102]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981, 116335981, 116335981, 116335981, 116335981, 131479951, 131479951, 154614204, 131479951, 131479951, 170456466, 122563691, 225543865, 225543865, 225543865, 225543865, 122563691, 122563691, 122563691, 122563691, 77683123, 133662885, 133030528, 155773121, 170902242],[3370697, 3370697, 3370697, 3370697, 3370697, 2960927, 2960927, 2493687, 2960927, 2960927, 2229916, 3196360, 1651607, 1651607, 1651607, 1651607, 3196360, 3196360, 3196360, 3196360, 5153189, 2912999, 2926883, 2474391, 2224533]⟩]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 115212875461464265 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 ![5000000000000,1490000000000,0,0] 115212875461464265 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 115212875461464265 ≤ 117646866921955164 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80
