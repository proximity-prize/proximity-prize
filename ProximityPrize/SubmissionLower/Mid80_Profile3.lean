import ProximityPrize.Benchmark.TargetLower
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
private def p_31_25_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML254).getD i (fun _ => 0)
private theorem p_31_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 0) i k = p_31_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_seedLimit_eq : p_31_25_0_0_0.seedLimit = (960716732771484004419 / 770214526445 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0.history p_31_25_0_0_0_seedTab p_31_25_0_0_0_seedRun]; decide +kernel
private def p_31_25_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML255).getD i (fun _ => 0)
private theorem p_31_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 2) i k = p_31_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 2) p_31_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_pointLimit_eq : p_31_25_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 2) (fun _ => p_31_25_0_0_0.initialMass) p_31_25_0_0_0_pointTab p_31_25_0_0_0_pointRun]; decide +kernel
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
private def p_31_25_25_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML200).getD i (fun _ => 0)
private theorem p_31_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 0) i k = p_31_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_seedLimit_eq : p_31_25_25_0_0.seedLimit = (740417835529133171000567 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0.history p_31_25_25_0_0_seedTab p_31_25_25_0_0_seedRun]; decide +kernel
private def p_31_25_25_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML201).getD i (fun _ => 0)
private theorem p_31_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 2) i k = p_31_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 2) p_31_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_pointLimit_eq : p_31_25_25_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 2) (fun _ => p_31_25_25_0_0.initialMass) p_31_25_25_0_0_pointTab p_31_25_25_0_0_pointRun]; decide +kernel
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
private def p_31_25_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML203).getD i (fun _ => 0)
private theorem p_31_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 0) i k = p_31_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_seedLimit_eq : p_31_25_8_0_0.seedLimit = (742268690982121294182167 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0.history p_31_25_8_0_0_seedTab p_31_25_8_0_0_seedRun]; decide +kernel
private def p_31_25_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML204).getD i (fun _ => 0)
private theorem p_31_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 2) i k = p_31_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 2) p_31_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_pointLimit_eq : p_31_25_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 2) (fun _ => p_31_25_8_0_0.initialMass) p_31_25_8_0_0_pointTab p_31_25_8_0_0_pointRun]; decide +kernel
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
def p_31_27_24_0_0 : Profile := ⟨HS135, ML263, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_27_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML261).getD i (fun _ => 0)
private theorem p_31_27_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 0) i k = p_31_27_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_seedLimit_eq : p_31_27_24_0_0.seedLimit = (694282148522113146186167 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0.history p_31_27_24_0_0_seedTab p_31_27_24_0_0_seedRun]; decide +kernel
private def p_31_27_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML262).getD i (fun _ => 0)
private theorem p_31_27_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 2) i k = p_31_27_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 2) p_31_27_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_pointLimit_eq : p_31_27_24_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 2) (fun _ => p_31_27_24_0_0.initialMass) p_31_27_24_0_0_pointTab p_31_27_24_0_0_pointRun]; decide +kernel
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
def p_31_27_3_0_0 : Profile := ⟨HS136, ML266, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_27_3_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML264).getD i (fun _ => 0)
private theorem p_31_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 0) i k = p_31_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_seedLimit_eq : p_31_27_3_0_0.seedLimit = (17156197219152790431 / 15718663805 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0.history p_31_27_3_0_0_seedTab p_31_27_3_0_0_seedRun]; decide +kernel
private def p_31_27_3_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML265).getD i (fun _ => 0)
private theorem p_31_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 2) i k = p_31_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 2) p_31_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_pointLimit_eq : p_31_27_3_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 2) (fun _ => p_31_27_3_0_0.initialMass) p_31_27_3_0_0_pointTab p_31_27_3_0_0_pointRun]; decide +kernel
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
def p_31_27_9_0_0 : Profile := ⟨HS137, ML269, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_27_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML267).getD i (fun _ => 0)
private theorem p_31_27_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 0) i k = p_31_27_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_seedLimit_eq : p_31_27_9_0_0.seedLimit = (692431293069125023004567 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0.history p_31_27_9_0_0_seedTab p_31_27_9_0_0_seedRun]; decide +kernel
private def p_31_27_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML268).getD i (fun _ => 0)
private theorem p_31_27_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 2) i k = p_31_27_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 2) p_31_27_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_pointLimit_eq : p_31_27_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 2) (fun _ => p_31_27_9_0_0.initialMass) p_31_27_9_0_0_pointTab p_31_27_9_0_0_pointRun]; decide +kernel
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
def p_31_31_0_0_0 : Profile := ⟨HS138, ML272, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML270).getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = (120845991605593375568299 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML271).getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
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
def p_31_31_11_0_0 : Profile := ⟨HS139, ML275, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_31_11_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML273).getD i (fun _ => 0)
private theorem p_31_31_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 0) i k = p_31_31_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_seedLimit_eq : p_31_31_11_0_0.seedLimit = (175214716099490448339871 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0.history p_31_31_11_0_0_seedTab p_31_31_11_0_0_seedRun]; decide +kernel
private def p_31_31_11_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML274).getD i (fun _ => 0)
private theorem p_31_31_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 2) i k = p_31_31_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 2) p_31_31_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_pointLimit_eq : p_31_31_11_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 2) (fun _ => p_31_31_11_0_0.initialMass) p_31_31_11_0_0_pointTab p_31_31_11_0_0_pointRun]; decide +kernel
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
def p_31_31_15_0_0 : Profile := ⟨HS140, ML278, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_31_15_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML276).getD i (fun _ => 0)
private theorem p_31_31_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 0) i k = p_31_31_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_seedLimit_eq : p_31_31_15_0_0.seedLimit = (433249902539150047129559 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0.history p_31_31_15_0_0_seedTab p_31_31_15_0_0_seedRun]; decide +kernel
private def p_31_31_15_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML277).getD i (fun _ => 0)
private theorem p_31_31_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 2) i k = p_31_31_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 2) p_31_31_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_pointLimit_eq : p_31_31_15_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 2) (fun _ => p_31_31_15_0_0.initialMass) p_31_31_15_0_0_pointTab p_31_31_15_0_0_pointRun]; decide +kernel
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
def p_31_31_16_0_0 : Profile := ⟨HS141, ML281, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML279).getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = (120845991605593375568299 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML280).getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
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
private def p_31_31_17_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML279).getD i (fun _ => 0)
private theorem p_31_31_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 0) i k = p_31_31_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_seedLimit_eq : p_31_31_17_0_0.seedLimit = (120530504880652218207799 / 103978961070075 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0.history p_31_31_17_0_0_seedTab p_31_31_17_0_0_seedRun]; decide +kernel
private def p_31_31_17_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML280).getD i (fun _ => 0)
private theorem p_31_31_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 2) i k = p_31_31_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 2) p_31_31_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_pointLimit_eq : p_31_31_17_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 2) (fun _ => p_31_31_17_0_0.initialMass) p_31_31_17_0_0_pointTab p_31_31_17_0_0_pointRun]; decide +kernel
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
def p_31_31_23_0_0 : Profile := ⟨HS143, ML285, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML283).getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = (446714657993943643077611 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]; decide +kernel
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML284).getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]; decide +kernel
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
def p_31_31_27_0_0 : Profile := ⟨HS144, ML288, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_27_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML286).getD i (fun _ => 0)
private theorem p_31_31_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 0) i k = p_31_31_27_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_seedLimit_eq : p_31_31_27_0_0.seedLimit = (175214716099490448339871 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0.history p_31_31_27_0_0_seedTab p_31_31_27_0_0_seedRun]; decide +kernel
private def p_31_31_27_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML287).getD i (fun _ => 0)
private theorem p_31_31_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 2) i k = p_31_31_27_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 2) p_31_31_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_pointLimit_eq : p_31_31_27_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 2) (fun _ => p_31_31_27_0_0.initialMass) p_31_31_27_0_0_pointTab p_31_31_27_0_0_pointRun]; decide +kernel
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
def p_31_31_30_0_0 : Profile := ⟨HS145, ML291, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML289).getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = (434511849438914676571559 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML290).getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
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
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML289).getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = (433249902539150047129559 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML290).getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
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
def p_31_31_7_0_0 : Profile := ⟨HS147, ML295, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_31_7_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML293).getD i (fun _ => 0)
private theorem p_31_31_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 0) i k = p_31_31_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_seedLimit_eq : p_31_31_7_0_0.seedLimit = (446714657993943643077611 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0.history p_31_31_7_0_0_seedTab p_31_31_7_0_0_seedRun]; decide +kernel
private def p_31_31_7_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML294).getD i (fun _ => 0)
private theorem p_31_31_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 2) i k = p_31_31_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 2) p_31_31_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_pointLimit_eq : p_31_31_7_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 2) (fun _ => p_31_31_7_0_0.initialMass) p_31_31_7_0_0_pointTab p_31_31_7_0_0_pointRun]; decide +kernel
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
def p_31_3_0_0_0 : Profile := ⟨HS148, ML298, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_3_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML296).getD i (fun _ => 0)
private theorem p_31_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 0) i k = p_31_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_seedLimit_eq : p_31_3_0_0_0.seedLimit = (30846054346526768235282101 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0.history p_31_3_0_0_0_seedTab p_31_3_0_0_0_seedRun]; decide +kernel
private def p_31_3_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML297).getD i (fun _ => 0)
private theorem p_31_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 2) i k = p_31_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 2) p_31_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_pointLimit_eq : p_31_3_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 2) (fun _ => p_31_3_0_0_0.initialMass) p_31_3_0_0_0_pointTab p_31_3_0_0_0_pointRun]; decide +kernel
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
private def p_31_3_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML296).getD i (fun _ => 0)
private theorem p_31_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 0) i k = p_31_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_seedLimit_eq : p_31_3_1_0_0.seedLimit = (30767439728548838356710101 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0.history p_31_3_1_0_0_seedTab p_31_3_1_0_0_seedRun]; decide +kernel
private def p_31_3_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML297).getD i (fun _ => 0)
private theorem p_31_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 2) i k = p_31_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 2) p_31_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_pointLimit_eq : p_31_3_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 2) (fun _ => p_31_3_1_0_0.initialMass) p_31_3_1_0_0_pointTab p_31_3_1_0_0_pointRun]; decide +kernel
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
def p_31_3_3_0_0 : Profile := ⟨HS150, ML302, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML300).getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = (28845348977431833520290101 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML301).getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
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
def p_31_8_0_0_0 : Profile := ⟨HS151, ML305, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_8_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML303).getD i (fun _ => 0)
private theorem p_31_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 0) i k = p_31_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_seedLimit_eq : p_31_8_0_0_0.seedLimit = (38695121561789367401661 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0.history p_31_8_0_0_0_seedTab p_31_8_0_0_0_seedRun]; decide +kernel
private def p_31_8_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML304).getD i (fun _ => 0)
private theorem p_31_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 2) i k = p_31_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 2) p_31_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_pointLimit_eq : p_31_8_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 2) (fun _ => p_31_8_0_0_0.initialMass) p_31_8_0_0_0_pointTab p_31_8_0_0_0_pointRun]; decide +kernel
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
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML206).getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = (1868861113876338593088017 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML207).getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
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
private def p_31_9_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML303).getD i (fun _ => 0)
private theorem p_31_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 0) i k = p_31_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_seedLimit_eq : p_31_9_1_0_0.seedLimit = (38366877450156600399261 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0.history p_31_9_1_0_0_seedTab p_31_9_1_0_0_seedRun]; decide +kernel
private def p_31_9_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML304).getD i (fun _ => 0)
private theorem p_31_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 2) i k = p_31_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 2) p_31_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_pointLimit_eq : p_31_9_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 2) (fun _ => p_31_9_1_0_0.initialMass) p_31_9_1_0_0_pointTab p_31_9_1_0_0_pointRun]; decide +kernel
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
private def p_31_9_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML206).getD i (fun _ => 0)
private theorem p_31_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 0) i k = p_31_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_seedLimit_eq : p_31_9_8_0_0.seedLimit = (1857240168982986934423217 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0.history p_31_9_8_0_0_seedTab p_31_9_8_0_0_seedRun]; decide +kernel
private def p_31_9_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML207).getD i (fun _ => 0)
private theorem p_31_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 2) i k = p_31_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 2) p_31_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_pointLimit_eq : p_31_9_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 2) (fun _ => p_31_9_8_0_0.initialMass) p_31_9_8_0_0_pointTab p_31_9_8_0_0_pointRun]; decide +kernel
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
private def p_31_9_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML206).getD i (fun _ => 0)
private theorem p_31_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 0) i k = p_31_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_seedLimit_eq : p_31_9_9_0_0.seedLimit = (1852613030350516626469217 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0.history p_31_9_9_0_0_seedTab p_31_9_9_0_0_seedRun]; decide +kernel
private def p_31_9_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML207).getD i (fun _ => 0)
private theorem p_31_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 2) i k = p_31_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 2) p_31_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_pointLimit_eq : p_31_9_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 2) (fun _ => p_31_9_9_0_0.initialMass) p_31_9_9_0_0_pointTab p_31_9_9_0_0_pointRun]; decide +kernel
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
def p_3_1_0_0_0 : Profile := ⟨HS156, ML312, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML310).getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = (67714083497373339903928111 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML311).getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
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
def p_9_0_0_0_0 : Profile := ⟨HS157, ML315, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_9_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML313).getD i (fun _ => 0)
private theorem p_9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 0) i k = p_9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_seedLimit_eq : p_9_0_0_0_0.seedLimit = (1790936079923026041833277 / 1295500833480490 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0.history p_9_0_0_0_0_seedTab p_9_0_0_0_0_seedRun]; decide +kernel
private def p_9_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML314).getD i (fun _ => 0)
private theorem p_9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 2) i k = p_9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 2) p_9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_pointLimit_eq : p_9_0_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 2) (fun _ => p_9_0_0_0_0.initialMass) p_9_0_0_0_0_pointTab p_9_0_0_0_0_pointRun]; decide +kernel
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
private def p_9_1_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML313).getD i (fun _ => 0)
private theorem p_9_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 0) i k = p_9_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_seedLimit_eq : p_9_1_1_0_0.seedLimit = (1777133415028868189382357 / 1295500833480490 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0.history p_9_1_1_0_0_seedTab p_9_1_1_0_0_seedRun]; decide +kernel
private def p_9_1_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML314).getD i (fun _ => 0)
private theorem p_9_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 2) i k = p_9_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 2) p_9_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_pointLimit_eq : p_9_1_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 2) (fun _ => p_9_1_1_0_0.initialMass) p_9_1_1_0_0_pointTab p_9_1_1_0_0_pointRun]; decide +kernel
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
def p_9_8_8_0_0 : Profile := ⟨HS159, ML319, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_9_8_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML317).getD i (fun _ => 0)
private theorem p_9_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 0) i k = p_9_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_seedLimit_eq : p_9_8_8_0_0.seedLimit = (2030161388978247013075439 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0.history p_9_8_8_0_0_seedTab p_9_8_8_0_0_seedRun]; decide +kernel
private def p_9_8_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML318).getD i (fun _ => 0)
private theorem p_9_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 2) i k = p_9_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 2) p_9_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_pointLimit_eq : p_9_8_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 2) (fun _ => p_9_8_8_0_0.initialMass) p_9_8_8_0_0_pointTab p_9_8_8_0_0_pointRun]; decide +kernel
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
private def p_9_9_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML317).getD i (fun _ => 0)
private theorem p_9_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 0) i k = p_9_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_seedLimit_eq : p_9_9_0_0_0.seedLimit = (5220161010412060428152 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0.history p_9_9_0_0_0_seedTab p_9_9_0_0_0_seedRun]; decide +kernel
private def p_9_9_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML318).getD i (fun _ => 0)
private theorem p_9_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 2) i k = p_9_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 2) p_9_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_pointLimit_eq : p_9_9_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 2) (fun _ => p_9_9_0_0_0.initialMass) p_9_9_0_0_0_pointTab p_9_9_0_0_0_pointRun]; decide +kernel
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
private def p_9_9_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML317).getD i (fun _ => 0)
private theorem p_9_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 0) i k = p_9_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_seedLimit_eq : p_9_9_8_0_0.seedLimit = (2018540444084895354410639 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0.history p_9_9_8_0_0_seedTab p_9_9_8_0_0_seedRun]; decide +kernel
private def p_9_9_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML318).getD i (fun _ => 0)
private theorem p_9_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 2) i k = p_9_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 2) p_9_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_pointLimit_eq : p_9_9_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 2) (fun _ => p_9_9_8_0_0.initialMass) p_9_9_8_0_0_pointTab p_9_9_8_0_0_pointRun]; decide +kernel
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
def pk1_10_10_0_0 : Profile := ⟨HS162, ML324, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_10_10_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML322).getD i (fun _ => 0)
private theorem pk1_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 0) i k = pk1_10_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_seedLimit_eq : pk1_10_10_0_0.seedLimit = (4627644989500038774627 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0.history pk1_10_10_0_0_seedTab pk1_10_10_0_0_seedRun]; decide +kernel
private def pk1_10_10_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML323).getD i (fun _ => 0)
private theorem pk1_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 2) i k = pk1_10_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 2) pk1_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_pointLimit_eq : pk1_10_10_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 2) (fun _ => pk1_10_10_0_0.initialMass) pk1_10_10_0_0_pointTab pk1_10_10_0_0_pointRun]; decide +kernel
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
private def pk1_10_10_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML7).getD i (fun _ => 0)
private theorem pk1_10_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 0) i k = pk1_10_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_seedLimit_eq : pk1_10_10_2_0.seedLimit = (4308806693494772820177 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0.history pk1_10_10_2_0_seedTab pk1_10_10_2_0_seedRun]; decide +kernel
private def pk1_10_10_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML8).getD i (fun _ => 0)
private theorem pk1_10_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 2) i k = pk1_10_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 2) pk1_10_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_pointLimit_eq : pk1_10_10_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 2) (fun _ => pk1_10_10_2_0.initialMass) pk1_10_10_2_0_pointTab pk1_10_10_2_0_pointRun]; decide +kernel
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
private def pk1_10_10_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML322).getD i (fun _ => 0)
private theorem pk1_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 0) i k = pk1_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_seedLimit_eq : pk1_10_10_8_0.seedLimit = (1783904099803734779614739 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0.history pk1_10_10_8_0_seedTab pk1_10_10_8_0_seedRun]; decide +kernel
private def pk1_10_10_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML323).getD i (fun _ => 0)
private theorem pk1_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 2) i k = pk1_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 2) pk1_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_pointLimit_eq : pk1_10_10_8_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 2) (fun _ => pk1_10_10_8_0.initialMass) pk1_10_10_8_0_pointTab pk1_10_10_8_0_pointRun]; decide +kernel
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
private def pk1_10_2_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML12).getD i (fun _ => 0)
private theorem pk1_10_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 0) i k = pk1_10_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_seedLimit_eq : pk1_10_2_0_0.seedLimit = (1581741756492960599065147 / 1295500833480490 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0.history pk1_10_2_0_0_seedTab pk1_10_2_0_0_seedRun]; decide +kernel
private def pk1_10_2_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML13).getD i (fun _ => 0)
private theorem pk1_10_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 2) i k = pk1_10_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 2) pk1_10_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_pointLimit_eq : pk1_10_2_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 2) (fun _ => pk1_10_2_0_0.initialMass) pk1_10_2_0_0_pointTab pk1_10_2_0_0_pointRun]; decide +kernel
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
private def pk1_14_10_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML27).getD i (fun _ => 0)
private theorem pk1_14_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 0) i k = pk1_14_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_seedLimit_eq : pk1_14_10_0_0.seedLimit = (36725205263232434591213 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0.history pk1_14_10_0_0_seedTab pk1_14_10_0_0_seedRun]; decide +kernel
private def pk1_14_10_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML28).getD i (fun _ => 0)
private theorem pk1_14_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 2) i k = pk1_14_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 2) pk1_14_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_pointLimit_eq : pk1_14_10_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 2) (fun _ => pk1_14_10_0_0.initialMass) pk1_14_10_0_0_pointTab pk1_14_10_0_0_pointRun]; decide +kernel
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
private def pk1_14_10_10_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML24).getD i (fun _ => 0)
private theorem pk1_14_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 0) i k = pk1_14_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_seedLimit_eq : pk1_14_10_10_0.seedLimit = (1639705989594720158440841 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0.history pk1_14_10_10_0_seedTab pk1_14_10_10_0_seedRun]; decide +kernel
private def pk1_14_10_10_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML25).getD i (fun _ => 0)
private theorem pk1_14_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 2) i k = pk1_14_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 2) pk1_14_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_pointLimit_eq : pk1_14_10_10_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 2) (fun _ => pk1_14_10_10_0.initialMass) pk1_14_10_10_0_pointTab pk1_14_10_10_0_pointRun]; decide +kernel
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
def pk1_14_14_0_0 : Profile := ⟨HS168, ML332, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def pk1_14_14_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML330).getD i (fun _ => 0)
private theorem pk1_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 0) i k = pk1_14_14_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_seedLimit_eq : pk1_14_14_0_0.seedLimit = (986210597822467488276623 / 831831688560600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0.history pk1_14_14_0_0_seedTab pk1_14_14_0_0_seedRun]; decide +kernel
private def pk1_14_14_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML331).getD i (fun _ => 0)
private theorem pk1_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 2) i k = pk1_14_14_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 2) pk1_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_pointLimit_eq : pk1_14_14_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 2) (fun _ => pk1_14_14_0_0.initialMass) pk1_14_14_0_0_pointTab pk1_14_14_0_0_pointRun]; decide +kernel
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
def pk1_14_14_10_0 : Profile := ⟨HS169, ML335, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk1_14_14_10_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML333).getD i (fun _ => 0)
private theorem pk1_14_14_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 0) i k = pk1_14_14_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_seedLimit_eq : pk1_14_14_10_0.seedLimit = (443971100837294718336793 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0.history pk1_14_14_10_0_seedTab pk1_14_14_10_0_seedRun]; decide +kernel
private def pk1_14_14_10_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML334).getD i (fun _ => 0)
private theorem pk1_14_14_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 2) i k = pk1_14_14_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 2) pk1_14_14_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_pointLimit_eq : pk1_14_14_10_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 2) (fun _ => pk1_14_14_10_0.initialMass) pk1_14_14_10_0_pointTab pk1_14_14_10_0_pointRun]; decide +kernel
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
def pk1_14_14_12_0 : Profile := ⟨HS170, ML338, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk1_14_14_12_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML336).getD i (fun _ => 0)
private theorem pk1_14_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 0) i k = pk1_14_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_seedLimit_eq : pk1_14_14_12_0.seedLimit = (1491926345898892377577 / 1305858223800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0.history pk1_14_14_12_0_seedTab pk1_14_14_12_0_seedRun]; decide +kernel
private def pk1_14_14_12_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML337).getD i (fun _ => 0)
private theorem pk1_14_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 2) i k = pk1_14_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 2) pk1_14_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_pointLimit_eq : pk1_14_14_12_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 2) (fun _ => pk1_14_14_12_0.initialMass) pk1_14_14_12_0_pointTab pk1_14_14_12_0_pointRun]; decide +kernel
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
def pk1_14_14_8_0 : Profile := ⟨HS171, ML341, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def pk1_14_14_8_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML339).getD i (fun _ => 0)
private theorem pk1_14_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 0) i k = pk1_14_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_seedLimit_eq : pk1_14_14_8_0.seedLimit = (479874082883581153026793 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0.history pk1_14_14_8_0_seedTab pk1_14_14_8_0_seedRun]; decide +kernel
private def pk1_14_14_8_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML340).getD i (fun _ => 0)
private theorem pk1_14_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 2) i k = pk1_14_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 2) pk1_14_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_pointLimit_eq : pk1_14_14_8_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 2) (fun _ => pk1_14_14_8_0.initialMass) pk1_14_14_8_0_pointTab pk1_14_14_8_0_pointRun]; decide +kernel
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
private def pk1_14_2_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML43).getD i (fun _ => 0)
private theorem pk1_14_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 0) i k = pk1_14_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_seedLimit_eq : pk1_14_2_2_0.seedLimit = (29188386885044642428421733 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0.history pk1_14_2_2_0_seedTab pk1_14_2_2_0_seedRun]; decide +kernel
private def pk1_14_2_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML44).getD i (fun _ => 0)
private theorem pk1_14_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 2) i k = pk1_14_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 2) pk1_14_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_pointLimit_eq : pk1_14_2_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 2) (fun _ => pk1_14_2_2_0.initialMass) pk1_14_2_2_0_pointTab pk1_14_2_2_0_pointRun]; decide +kernel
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
private def pk1_18_18_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML79).getD i (fun _ => 0)
private theorem pk1_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 0) i k = pk1_18_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_seedLimit_eq : pk1_18_18_0_0.seedLimit = (32279298765816417667995309 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0.history pk1_18_18_0_0_seedTab pk1_18_18_0_0_seedRun]; decide +kernel
private def pk1_18_18_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML80).getD i (fun _ => 0)
private theorem pk1_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 2) i k = pk1_18_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 2) pk1_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_pointLimit_eq : pk1_18_18_0_0.pointLimit = 563763467189 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 2) (fun _ => pk1_18_18_0_0.initialMass) pk1_18_18_0_0_pointTab pk1_18_18_0_0_pointRun]; decide +kernel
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
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML76).getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = (30135430063477009390273509 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML77).getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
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
def pk1_18_18_2_0 : Profile := ⟨HS175, ML347, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def pk1_18_18_2_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML345).getD i (fun _ => 0)
private theorem pk1_18_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 0) i k = pk1_18_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_seedLimit_eq : pk1_18_18_2_0.seedLimit = (30135430063477009390273509 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0.history pk1_18_18_2_0_seedTab pk1_18_18_2_0_seedRun]; decide +kernel
private def pk1_18_18_2_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML346).getD i (fun _ => 0)
private theorem pk1_18_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 2) i k = pk1_18_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 2) pk1_18_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_pointLimit_eq : pk1_18_18_2_0.pointLimit = 536880655489 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 2) (fun _ => pk1_18_18_2_0.initialMass) pk1_18_18_2_0_pointTab pk1_18_18_2_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307271521384,11894229322,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,13619574206,9987009229,619693845],
![1362651769,61767795353,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,249461809728,67900215982,419223878],
![4094530840596,151255045997,0,1431649961],
![42889165728390,0,0,0],
![0,698226847766,34381311771,0],
![21291156305052,203888378756,27098611554,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406851907890,100641758878,17557085537,501004191]
  | some i => match i.val with
    | 1 => ![440665989387,128818031205,17328277830,406539197]
    | 3 => ![440665989387,128818031205,17328277830,406539197]
    | 4 => ![440665989387,128818031205,17328277830,406539197]
    | 5 => ![1398256372085,100557674335,17298257364,503792642]
    | 7 => ![1428379498852,101047503632,17699679543,494975215]
    | 9 => ![1372369408348,100557674335,17298257364,512324149]
    | 10 => ![1530204735826,101679115066,18407383950,466649185]
    | 12 => ![1403848603609,100826129683,18920516664,501845358]
    | 13 => ![1822496010335,100557674335,17298257364,503792642]
    | 15 => ![1461830944797,100557674335,17298257364,503792642]
    | 16 => ![1614898343901,102650400681,19012950315,448946637]
    | 17 => ![1578272103453,100557674335,17298257364,503792642]
    | 18 => ![1729333422286,104128535152,22728694004,418292556]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,80772199,80772199,89686247,80772199,80772199,93510666,85616475,129599840,129599840,129599840,129599840,85616475,85616475,85616475,85616475,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204920,115173299,115173299,118397947,98102844,164092029,164092029,164092029,164092029,98102845,98102845,98102845,98102845,72355659,115463910,112196064,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,3313655,4041266,2336363,2336363,2336363,2336363,4041266,4041266,4041266,4041266,5547872,3395806,3507463,2472967,2186703]⟩,
⟨49888,101001267616,12815727953,0,0,0,0,[114218916,114218916,114218916,114218916,114218916,117300186,117300186,129133696,117300186,117300186,119866844,99546162,166127827,166127827,166127827,166127827,99546162,99546162,99546162,99546162,72824566,115950855,112669227,155980101,174072210],[3437128,3437128,3437128,3437128,3437128,3344392,3344392,3013060,3344392,3344392,3272527,3980251,2302460,2302460,2302460,2302460,3980251,3980251,3980251,3980251,5510544,3382172,3491011,2471453,2186703]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122,109740122,109740122,109740122,109740122,113514862,113514862,126042404,113514862,113514862,117135605,98102844,162342504,162342504,162342504,162342504,98102845,98102844,98102844,98102844,71952690,115463910,112196064,155810993,174072210],[3592858,3592858,3592858,3592858,3592858,3461608,3461608,3099615,3461608,3461608,3349000,4041266,2365498,2365498,2365498,2365498,4041266,4041266,4041266,4041266,5579951,3395806,3507463,2474269,2186703]⟩,
⟨58946,101632594921,18398057069,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,124135705,124135705,134102805,124135705,124135705,124832175,101994967,173009460,173009460,173009460,173009460,101994967,101994967,101994967,101994967,74409618,116578746,113472019,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3153001,3153001,2903937,3153001,3153001,3133500,3876731,2199539,2199539,2199539,2199539,3876731,3876731,3876731,3876731,5384364,3364592,3463098,2466333,2186703]⟩,
⟨51784,100779993252,13399252351,0,0,0,0,[112257331,112257331,112257331,112257331,112257331,115642322,115642322,128404650,115642322,115642322,118670639,103936882,164469963,164469963,164469963,164469963,103936882,103936882,103936882,103936882,72442709,115730785,114108637,155906036,174072210],[3505333,3505333,3505333,3505333,3505333,3390811,3390811,3033473,3390811,3390811,3306020,3794640,2330069,2330069,2330069,2330069,3794640,3794640,3794640,3794640,5540942,3388334,3440962,2472686,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,115173299,115173299,126204921,115173299,115173299,139085259,98102845,184274262,184274262,184274262,184274262,98102845,98102844,98102845,98102845,78959542,115463910,112196064,157170034,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2794521,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,5065951,3395806,3507463,2451637,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204921,115173299,115173299,121498049,98102845,168388574,168388574,168388574,168388574,98102845,98102845,98102845,98102845,73345286,115463910,112196064,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,3226854,4041266,2264811,2264811,2264811,2264811,4041266,4041266,4041266,4041266,5469091,3395806,3507463,2469771,2186703]⟩,
⟨48940,102603443605,12860330290,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,128407599,128407599,138717698,128407599,128407599,128962109,104269213,178733286,178733286,178733286,178733286,104269213,104269213,104269213,104269213,75727992,117544312,114217586,156543246,174072210],[3013060,3013060,3013060,3013060,3013060,3033391,3033391,2802592,3033391,3033391,3017865,3783084,2130405,2130405,2130405,2130405,3783084,3783084,3783084,3783084,5289493,3337556,3437174,2462075,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,127176096,98102844,176257986,176257986,176257986,176257986,98102844,98102844,98102844,98102844,75157854,115463910,112196064,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3067872,4041266,2160302,2160302,2160302,2160302,4041266,4041266,4041266,4041266,5328933,3395806,3507463,2463916,2186703]⟩,
⟨50132,104080913140,12137695271,0,0,0,0,[138284383,138284383,138284383,138284383,138284383,137639492,137639492,152829435,137639492,137639492,134542340,117629196,186467133,186467133,186467133,186467133,117629196,117629196,117629196,117629196,77509334,119013741,118597392,156888753,174072210],[2812108,2812108,2812108,2812108,2812108,2826270,2826270,2523922,2826270,2826270,2894285,3335180,2036994,2036994,2036994,2036994,3335180,3335180,3335180,3335180,5166269,3296413,3308071,2456321,2186703]⟩,
⟨51867,100595705386,17548133952,0,0,0,0,[112497485,112497485,112497485,112497485,112497485,115845291,115845291,127918780,115845291,115845291,118817088,98947444,164672933,164672933,164672933,164672933,98947444,98947444,98947444,98947444,72489459,115547500,112472949,155915104,174072210],[3496983,3496983,3496983,3496983,3496983,3385128,3385128,3047077,3385128,3385128,3301919,4005561,2326689,2326689,2326689,2326689,4005561,4005561,4005561,4005561,5537220,3393466,3497836,2472535,2186703]⟩]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 109118206279482120 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 ![5000000000000,1490000000000,0,0] 109118206279482120 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 109118206279482120 ≤ 111536250694108774 := by decide +kernel
end p_31_25_0_0_0_v

namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489608889795,0,0,331356946],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264884341859,11849994860,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555612,26055598192,8238502832,691062893],
![0,25963221787,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417963064632,59669132986,448322719],
![3492077870855,0,0,1691207056],
![41663864952020,0,0,0],
![0,908281801652,39057390341,0],
![20482783813184,2636475512,26132087853,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1313103926769,100557674335,17298257388,547677548]
  | some i => match i.val with
    | 1 => ![440666000433,127941038018,17328277830,406539099]
    | 3 => ![440666000433,127941038018,17328277830,406539099]
    | 4 => ![440666000433,127941038018,17328277830,406539099]
    | 5 => ![1398256434210,100557674335,17298257388,518061909]
    | 7 => ![1458968698797,100771516312,17730715628,498279322]
    | 9 => ![1414756603857,100560478277,17298257388,512904450]
    | 10 => ![1530204797950,101370674576,18475644496,478328975]
    | 12 => ![1395105993544,100954022987,18409613081,519157602]
    | 13 => ![1822495741250,100557674335,17298257388,512904450]
    | 15 => ![1461831006921,100557674335,17298257388,512904450]
    | 16 => ![1629267330540,102137635139,18870990378,452928890]
    | 17 => ![1578271834368,100557674335,17298257388,512904450]
    | 18 => ![1739970052339,103712615115,23097262134,425266642]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772199,80772199,89686247,80772199,80772199,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772199,89686247,80772199,80772199,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353501,103358207,100432974,148042798,167105505],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,112399742,112399742,124804219,112399742,112399742,88325987,91816082,122414205,122414205,122414205,122414205,91816082,91816082,91816082,91816082,67638297,103358207,100432974,149455748,167105505],[3520882,3520882,3520882,3520882,3520882,3500381,3500381,3134283,3500381,3500381,4507044,4330763,3201202,3201202,3201202,3201202,4330763,4330763,4330763,4330763,5948196,3819102,3942763,2580105,2286179]⟩,
⟨49888,100725404448,12875493195,0,0,0,0,[116664944,116664944,116664944,116664944,116664944,116502839,116502839,129360134,116502839,116502839,91286510,93370990,126517301,126517301,126517301,126517301,93370990,93370990,93370990,93370990,68583367,103882799,100942720,149639053,167105505],[3362178,3362178,3362178,3362178,3362178,3366717,3366717,3008088,3366717,3366717,4357511,4252227,3086318,3086318,3086318,3086318,4252227,4252227,4252227,4252227,5862412,3796926,3921214,2577052,2286179]⟩,
⟨53272,100514461349,15982548374,0,0,0,0,[113129570,113129570,113129570,113129570,113129570,113514862,113514862,126042404,113514862,113514862,89130584,91816082,123529325,123529325,123529325,123529325,91816082,91816082,91816082,91816082,67895144,103358207,100432974,149505566,167105505],[3475005,3475005,3475005,3475005,3475005,3461608,3461608,3099615,3461608,3461608,4466405,4330763,3169979,3169979,3169979,3169979,4330763,4330763,4330763,4330763,5924882,3819102,3942763,2579275,2286179]⟩,
⟨58946,101324293182,18466286909,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,121317173,121317173,134600833,121317173,121317173,94760215,95953637,131331635,131331635,131331635,131331635,95953637,95953637,95953637,95953637,69692256,104754129,101789389,149854132,167105505],[3202684,3202684,3202684,3202684,3202684,3231918,3231918,2893000,3231918,3231918,4182571,4132120,2964793,2964793,2964793,2964793,4132120,4132120,4132120,4132120,5761759,3766223,3885422,2573470,2286179]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111558220,111558220,111558220,111558220,111558220,112186811,112186811,124567788,112186811,112186811,88172350,94698049,122201273,122201273,122201273,122201273,94698049,94698049,94698049,94698049,67589253,104706732,101743334,149446236,167105505],[3529642,3529642,3529642,3529642,3529642,3507785,3507785,3140903,3507785,3507785,4514804,4185199,3207164,3207164,3207164,3207164,4185199,4185199,4185199,4185199,5952647,3767872,3887369,2580263,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,113402623,113402623,126204921,113402623,113402623,109013300,91816083,151085505,151085505,151085505,151085505,91816083,91816083,91816083,91816083,74242180,103358207,100432974,150736629,167105505],[3095064,3095064,3095064,3095064,3095064,3465511,3465511,3095064,3465511,3465511,3618130,4330763,2552964,2552964,2552964,2552964,4330763,4330763,4330763,4330763,5397693,3819102,3942763,2558774,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113402623,113402622,126204921,113402622,113402622,91426090,91816083,126710750,126710750,126710750,126710750,91816083,91816083,91816083,91816083,68627924,103358207,100432974,149647695,167105505],[3355769,3355769,3355769,3355769,3355769,3465511,3465511,3095064,3465511,3465511,4350461,4330763,3080901,3080901,3080901,3080901,4330763,4330763,4330763,4330763,5858368,3819102,3942763,2576908,2286179]⟩,
⟨48940,102090908729,12966943191,0,0,0,0,[130282698,130282698,130282698,130282698,130282698,127446620,127446620,137679561,127446620,127446620,99590829,97470851,138026559,138026559,138026559,138026559,97470851,97470851,97470851,97470851,71234303,105266005,102286778,150153225,167105505],[2987828,2987828,2987828,2987828,2987828,3060297,3060297,2825390,3060297,3060297,3978363,4067982,2817770,2817770,2817770,2817770,4067982,4067982,4067982,4067982,5637139,3748425,3864396,2568489,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113402622,113402622,126204920,113402622,113402622,97104137,91816082,134580161,134580161,134580161,134580161,91816082,91816082,91816082,91816082,70440492,103358206,100432974,149999258,167105505],[3095064,3095064,3095064,3095064,3095064,3465511,3465511,3095064,3465511,3465511,4083485,4330763,2893454,2893454,2893454,2893454,4330763,4330763,4330763,4330763,5700331,3819102,3942763,2571053,2286179]⟩,
⟨50132,103665180204,12228370120,0,0,0,0,[139134944,139134944,139134944,139134944,139134944,135493711,135493711,150446845,135493711,135493711,104989066,104432556,145508173,145508173,145508173,145508173,104432556,104432556,104432556,104432556,72957549,109977552,107268758,150487464,167105505],[2793429,2793429,2793429,2793429,2793429,2873392,2873392,2563600,2873392,2873392,3758055,3777405,2653471,2653471,2653471,2653471,3777405,3777405,3777405,3777405,5499958,3584602,3678788,2562923,2286179]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021,105001021,105001021,105001021,105001021,106644891,106644891,118414260,106644891,106644891,84173668,91816082,116659354,116659354,116659354,116659354,91816082,91816082,91816082,91816082,66312778,103358206,100432974,149198652,167105505],[3757639,3757639,3757639,3757639,3757639,3700481,3700481,3313198,3700481,3700481,4741826,4330763,3362335,3362335,3362335,3362335,4330763,4330763,4330763,4330763,6068512,3819102,3942763,2584386,2286179]⟩]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 104200402409530139 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 ![5000000000000,1490000000000,0,0] 104200402409530139 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 104200402409530139 ≤ 106608136185666302 := by decide +kernel
end p_31_25_25_0_0_v

namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710268,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307271521385,11894229322,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555612,22795708329,8238502832,700174946],
![0,29178877188,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417956495981,62641783633,1922848193],
![3492077870854,0,0,0],
![43752279099431,0,0,91072176],
![0,908288370303,41388250519,0],
![21292518956820,0,27098611553,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406851907890,100641758878,17557085537,501004191]
  | some i => match i.val with
    | 1 => ![440665989388,127941038018,17328277830,406539197]
    | 3 => ![440665989388,127941038018,17328277830,406539197]
    | 4 => ![440665989388,127941038018,17328277830,406539197]
    | 5 => ![1398256372085,100557674335,17298257363,503792113]
    | 7 => ![1432740858881,102325380664,17586996551,493757455]
    | 9 => ![1372369408348,100557674335,17298257363,512323440]
    | 10 => ![1530204735826,101679115066,18407383950,466649185]
    | 12 => ![1400786426094,100954022987,18452279497,502702960]
    | 13 => ![1822496010335,100557674335,17298257363,503792113]
    | 15 => ![1461830944797,100557674335,17298257363,503792113]
    | 16 => ![1621419361478,103189891419,18948703413,450753939]
    | 17 => ![1578272103453,100557674335,17298257363,503792113]
    | 18 => ![1729333422286,104128535152,21093274156,418292556]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772199,80772199,89686247,80772199,80772199,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772199,80772199,89686247,80772199,80772199,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204920,115173299,115173299,90392926,91816082,125278851,125278851,125278851,125278851,91816082,91816082,91816082,91816082,68298113,103936882,103936882,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3794640,3794640,2472967,2186703]⟩,
⟨49888,102278569798,12539002814,0,0,0,0,[114567680,114567680,114567680,114567680,114567680,117594949,117594949,128311560,117594949,117594949,92074504,92854247,127609411,127609411,127609411,127609411,92854247,92854247,92854247,92854247,68834913,107314424,104277223,155993269,174072210],[3425001,3425001,3425001,3425001,3425001,3336139,3336139,3036080,3336139,3336139,4317711,4278327,3055739,3055739,3055739,3055739,4278327,4278327,4278327,4278327,5839579,3677201,3782806,2471234,2186703]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122,109740122,109740122,109740122,109740122,113514862,113514862,126042404,113514862,113514862,89130584,91816082,123529325,123529325,123529325,123529325,91816082,91816082,91816082,91816082,67895144,103936882,103936882,155810993,174072210],[3592858,3592858,3592858,3592858,3592858,3461608,3461608,3099615,3461608,3461608,4466405,4330763,3169979,3169979,3169979,3169979,4330763,4330763,4330763,4330763,5924882,3794640,3794640,2474269,2186703]⟩,
⟨58946,101632594921,18398057069,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,124135705,124135705,134102805,124135705,124135705,96827154,95708205,134196281,134196281,134196281,134196281,95708205,95708205,95708205,95708205,70352072,106079609,105212837,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3153001,3153001,2903937,3153001,3153001,4095194,4142496,2901884,2901884,2901884,2901884,4142496,4142496,4142496,4142496,5707370,3720136,3750274,2466333,2186703]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[112012442,112012442,112012442,112012442,112012442,115435350,115435350,128174837,115435350,115435350,90516281,94698049,125449812,125449812,125449812,125449812,94698049,94698049,94698049,94698049,68337491,104694182,105297145,155896790,174072210],[3513848,3513848,3513848,3513848,3513848,3396606,3396606,3039908,3396606,3396606,4396415,4185199,3116207,3116207,3116207,3116207,4185199,4185199,4185199,4185199,5884730,3768308,3747343,2472840,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204921,126204921,126204921,126204921,115173299,115173299,126204921,115173299,115173299,111080238,91816083,153950150,153950150,153950150,153950150,91816083,91816083,91816083,91816083,74901996,103936882,103936882,157170034,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3546261,4330763,2505258,2505258,2505258,2505258,4330763,4330763,4330763,4330763,5346632,3794640,3794640,2451637,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204921,115173299,115173299,93493029,91816083,129575396,129575396,129575396,129575396,91816083,91816083,91816083,91816083,69287740,103936882,103936882,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3794640,3794640,2469771,2186703]⟩,
⟨48940,103142691654,12748160755,0,0,0,0,[129655151,129655151,129655151,129655151,129655151,127971475,127971475,138246557,127971475,127971475,101275080,97750270,140360824,140360824,140360824,140360824,97750270,97750270,97750270,97750270,71771956,108966238,105882287,156562935,174072210],[3001609,3001609,3001609,3001609,3001609,3045602,3045602,2812939,3045602,3045602,3907164,4056170,2766509,2766509,2766509,2766509,4056170,4056170,4056170,4056170,5594338,3619766,3726997,2461747,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,103936882,103936882,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3794640,3794640,2463916,2186703]⟩,
⟨50132,104080913140,12137695271,0,0,0,0,[138284383,138284383,138284383,138284383,138284383,137639492,137639492,152829435,137639492,137639492,106537320,105462278,147653954,147653954,147653954,147653954,105462278,105462278,105462278,105462278,73451788,110759697,108410516,156888753,174072210],[2812108,2812108,2812108,2812108,2812108,2826270,2826270,2523922,2826270,2826270,3704221,3741601,2610110,2610110,2610110,2610110,3741601,3741601,3741601,3741601,5460613,3557407,3639089,2456321,2186703]⟩,
⟨51867,100595705386,17548133952,0,0,0,0,[112497485,112497485,112497485,112497485,112497485,115845291,115845291,127918780,115845291,115845291,90812068,92427486,125859754,125859754,125859754,125859754,92427486,92427486,92427486,92427486,68431913,104097541,104213767,155915104,174072210],[3496983,3496983,3496983,3496983,3496983,3385128,3385128,3047077,3385128,3385128,4381475,4299882,3104729,3104729,3104729,3104729,4299882,4299882,4299882,4299882,5876160,3789053,3785012,2472535,2186703]⟩]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 106709790398132751 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 ![5000000000000,1490000000000,0,0] 106709790398132751 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 106709790398132751 ≤ 109125031889555640 := by decide +kernel
end p_31_25_8_0_0_v

namespace p_31_27_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663917290921,15842355190,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![4763488668,52026481633,0,129908943],
![0,0,8790627456,559575694],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417963064632,0,2139529772],
![3492077870854,0,59669132986,0],
![0,0,0,0],
![41663864952020,908281801652,61435337955,0],
![20482783813185,2636475514,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206083716,101904619421,17317647942,537251348]
  | some i => match i.val with
    | 1 => ![440666000434,130387508713,16776153206,407709847]
    | 3 => ![440666000434,130387508713,16776153206,407709847]
    | 4 => ![440666000434,130387508713,16776153206,407709847]
    | 5 => ![1072235787512,96557652349,16746132764,524989126]
    | 7 => ![1123097137080,97310029699,17882291302,500794865]
    | 9 => ![1015723584174,96568117948,16832415582,556445324]
    | 10 => ![1173517018360,97396978790,19355057723,477710805]
    | 12 => ![964182496621,96954001002,21166390083,587424823]
    | 13 => ![1378508387272,96557652349,16746132764,514482709]
    | 15 => ![1109179169877,96557652349,16746132764,514482709]
    | 16 => ![1184937596630,96557652349,16746132764,514482709]
    | 17 => ![1198454566871,96557652349,16746132764,514482709]
    | 18 => ![1178227137197,97776234442,21512931927,475554429]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,113095931,113095931,122176627,113095932,113095932,84892811,91816082,117656041,117656041,117656041,117656041,91816082,91816083,91816083,91816083,66542346,103358206,100432974,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,3476175,3476175,3207854,3476175,3476175,4699054,4330763,3334428,3334428,3334428,3334428,4330763,4330763,4330763,4330763,6047674,3819102,3942763,2583645,2286179]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456,107941456,107941456,107941456,107941456,120771452,120771452,130468430,120771452,120771452,87372969,95902331,121093382,121093382,121093382,121093382,95902331,95902331,95902331,95902331,67334071,104736819,101772570,149396741,167105505],[3655398,3655398,3655398,3655398,3655398,3247198,3247198,2983749,3247198,3247198,4555180,4134289,3238184,3238184,3238184,3238184,4134289,4134289,4134289,4134289,5975810,3766825,3886133,2581087,2286179]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749,97621749,97621749,97621749,97621749,113514862,113514862,122629194,113514862,113514862,82137095,91892181,113836793,113836793,113836793,113836793,91892181,91892181,91892181,91892181,65662655,103433451,100506090,149072555,167105505],[4061603,4061603,4061603,4061603,4061603,3461608,3461608,3195183,3461608,3461608,4862953,4326920,3450414,3450414,3450414,3450414,4326920,4326920,4326920,4326920,6127523,3815921,3939672,2586486,2286179]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,121466338,121466338,137883425,121466338,121466338,89831621,96297731,124500917,124500917,124500917,124500917,96297731,96297731,96297731,96297731,68118931,105553127,103476764,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3227742,3227742,2820913,3227742,3227742,4430996,4117574,3142775,3142775,3142775,3142775,4117574,4117574,4117574,4117574,5904569,3738442,3814090,2578552,2286179]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[92668101,92668101,92668101,92668101,92668101,110031567,110031567,122174691,110031567,110031567,79623779,94698049,110353497,110353497,110353497,110353497,94698049,94698049,94698049,94698049,64860345,104706732,105643608,148916940,167105505],[4287729,4287729,4287729,4287729,4287729,3582724,3582724,3207908,3582724,3582724,5020002,4185199,3571530,3571530,3571530,3571530,4185199,4185199,4185199,4185199,6208673,3767872,3735296,2589077,2286179]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095931,113095931,122176627,113095932,113095931,99827671,91816082,138354808,138354808,138354808,138354808,91816082,91816082,91816082,91816082,71309909,103358206,100432974,150167890,167105505],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,3968351,4330763,2810561,2810561,2810561,2810561,4330763,4330763,4330763,4330763,5631120,3819102,3942763,2568245,2286179]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,113095931,113095931,122176627,113095931,113095931,86694304,91816082,120152795,120152795,120152795,120152795,91816082,91816082,91816082,91816082,67117425,103358206,100432974,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3476175,3476175,3207854,3476175,3476175,4591909,4330763,3264520,3264520,3264520,3264520,4330763,4330763,4330763,4330763,5995475,3819102,3942763,2581787,2286179]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002,113885002,113885002,113885002,113885002,113095931,113095931,122176627,113095931,113095931,90388526,91816082,125272752,125272752,125272752,125272752,91816082,91816082,91816082,91816082,68296709,103358206,100432974,149583453,167105505],[3448738,3448738,3448738,3448738,3448738,3476175,3476175,3207854,3476175,3476175,4402867,4330763,3121164,3121164,3121164,3121164,4330763,4330763,4330763,4330763,5888432,3819102,3942763,2577978,2286179]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,91047655,91816082,126186263,126186263,126186263,126186263,91816082,91816082,91816082,91816082,68507118,103358206,100432974,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,4369576,4330763,3095587,3095587,3095587,3095587,4330763,4330763,4330763,4330763,5869333,3819102,3942763,2577298,2286179]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040,113240040,113240040,113240040,113240040,124497299,124497299,138236865,124497299,124497299,90061294,97667300,124819229,124819229,124819229,124819229,97667300,97667300,97667300,97667300,68192248,106277767,106052082,149563192,167105505],[3471164,3471164,3471164,3471164,3471164,3142877,3142877,2813152,3142877,3142877,4419396,4059678,3133863,3133863,3133863,3133863,4059678,4059678,4059678,4059678,5897914,3713246,3721093,2578315,2286179]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,115845291,115845292,126171847,115845292,115845292,83818578,93784950,116167222,116167222,116167222,116167222,93784950,93784950,93784950,93784950,66199425,104022460,101078428,149176666,167105505],[3921503,3921503,3921503,3921503,3921503,3385128,3385128,3095990,3385128,3385128,4762945,4231318,3376114,3376114,3376114,3376114,4231318,4231318,4231318,4231318,6078801,3791664,3915477,2584752,2286179]⟩]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 102118002110378193 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 ![5000000000000,1490000000000,0,0] 102118002110378193 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 102118002110378193 ≤ 104554597278230995 := by decide +kernel
end p_31_27_24_0_0_v

namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849330201877,20206881753,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![660367171979,75662433787,59378746,0],
![1561608857,0,10288354395,598844313],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2157318883530,260523571521,0,468991792],
![4094530840596,140193284204,67900215982,1212970233],
![0,0,0,168911816],
![42889165728390,902115226520,57634298294,0],
![21290957347964,0,3845625030,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![782007117765,92031968009,16937533453,562938621]
  | some i => match i.val with
    | 1 => ![440665989387,129539409907,16967553919,407046737]
    | 3 => ![440665989387,129539409907,16967553919,407046737]
    | 4 => ![440665989387,129539409907,16967553919,407046737]
    | 5 => ![757384709965,92080468081,16961902773,581930158]
    | 7 => ![948490877471,93281447931,18012319944,487287928]
    | 9 => ![778797702615,95954441003,16961786602,565232347]
    | 10 => ![829017132452,100409127925,18688443082,529341519]
    | 12 => ![700620573524,91984631433,17454611759,631028248]
    | 13 => ![1033328502173,92143807859,16937533453,524642172]
    | 15 => ![835597395360,92143807859,16937533453,524642172]
    | 16 => ![687618185117,91969957676,16937533453,644102423]
    | 17 => ![835597395360,94587548946,16962316285,524642172]
    | 18 => ![687618324489,91969957676,17425356699,644102423]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,89218632,89218632,99064832,89218632,89218632,96575943,88422980,133848119,133848119,133848119,133848119,88422980,88422980,88422980,88422980,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,4105813,4502145,2909530,2909530,2909530,2909530,4502145,4502145,4502145,4502145,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,96575943,88422980,133848119,133848119,133848119,133848119,88422980,88422980,88422980,88422980,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,4105813,4502145,2909530,2909530,2909530,2909530,4502145,4502145,4502145,4502145,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,96575943,88422980,133848119,133848119,133848119,133848119,88422980,88422980,88422980,88422980,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,4105813,4502145,2909530,2909530,2909530,2909530,4502145,4502145,4502145,4502145,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120569943,108586317,108586317,110550383,98102844,153215804,153215804,153215804,153215804,98102844,98102844,98102844,98102844,68872021,115463910,112196064,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3252840,3632976,3632976,3564685,4041266,2517487,2517487,2517487,2517487,4041266,4041266,4041266,4041266,5836211,3395806,3507463,2484220,2186703]⟩,
⟨49888,93238705459,14497472589,0,0,0,0,[117044887,117044887,117044887,117044887,117044887,121501807,121501807,131414714,121501807,121501807,119869345,101967245,166131293,166131293,166131293,166131293,101967245,101967245,101967245,101967245,71846855,116767677,113462931,155790465,174072210],[3351540,3351540,3351540,3351540,3351540,3226749,3226749,2962968,3226749,3226749,3272457,3877903,2302402,2302402,2302402,2302402,3877903,3877903,3877903,3877903,5588376,3359302,3463414,2474611,2186703]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538,96104538,96104538,96104538,96104538,110033461,110033461,122176794,110033461,110033461,111594546,98102844,154662948,154662948,154662948,154662948,98102844,98102844,98102844,98102844,69205342,115463910,112196064,155278121,174072210],[4125741,4125741,4125741,4125741,4125741,3582658,3582658,3207850,3582658,3582658,3528379,4041266,2493388,2493388,2493388,2493388,4041266,4041266,4041266,4041266,5805956,3395806,3507463,2483143,2186703]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,113427425,113427425,125945317,113427425,113427425,114043406,104302501,158056912,158056912,158056912,158056912,104302501,104302501,104302501,104302501,69987077,117555542,114228499,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3464648,3464648,3102333,3464648,3464648,3443230,3781927,2436867,2436867,2436867,2436867,3781927,3781927,3781927,3781927,5736426,3337242,3436795,2480618,2186703]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401,86457401,86457401,86457401,86457401,104750039,104750039,116310292,104750039,104750039,107782378,98421733,149379526,149379526,149379526,149379526,98421733,98421733,98421733,98421733,67988408,115478498,112805553,155042085,174072210],[4605999,4605999,4605999,4605999,4605999,3766366,3766366,3372108,3766366,3766366,3660930,4027785,2581374,2581374,2581374,2581374,4027785,4027785,4027785,4027785,5916416,3395398,3486271,2487074,2186703]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084,123573084,123573084,123573084,123573084,111121767,111121767,123573084,111121767,111121767,124006310,98102845,171864864,171864864,171864864,171864864,98102844,98102844,98102844,98102844,73167473,115463910,112196064,156046611,174072210],[3168754,3168754,3168754,3168754,3168754,3544817,3544817,3168754,3544817,3544817,3156624,4041266,2213363,2213363,2213363,2213363,4041266,4041266,4041266,4041266,5483246,3395806,3507463,2470345,2186703]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113721,103113721,103113721,103113721,103113721,111121767,111121767,123573084,111121767,111121767,114364298,98102844,158501648,158501648,158501648,158501648,98102844,98102844,98102844,98102844,70089513,115463910,112196064,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3544817,3544817,3168754,3544817,3544817,3432073,4041266,2429461,2429461,2429461,2429461,4041266,4041266,4041266,4041266,5728271,3395806,3507463,2480287,2186703]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869,84852869,84852869,84852869,84852869,103871289,103871289,115334562,103871289,103871289,107148331,98102844,148500776,148500776,148500776,148500776,98102844,98102844,98102844,98102844,67786005,115463910,112196064,155002828,174072210],[4701430,4701430,4701430,4701430,4701430,3797412,3797412,3399428,3797412,3797412,3682976,4041266,2596008,2596008,2596008,2596008,4041266,4041266,4041266,4041266,5934788,3395806,3507463,2487728,2186703]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,113872162,113872162,123573084,113872162,113872162,114364298,98102844,158501648,158501648,158501648,158501648,98102844,98102844,98102844,98102844,70089513,115463910,112196064,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3449185,3449185,3168754,3449185,3449185,3432073,4041266,2429461,2429461,2429461,2429461,4041266,4041266,4041266,4041266,5728271,3395806,3507463,2480287,2186703]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869,84852869,84852869,84852869,84852869,103871289,103871289,115334562,103871290,103871289,107148331,98102844,148500776,148500776,148500776,148500776,98102844,98102844,98102844,98102844,67786005,115463910,112771068,155002828,174072210],[4701430,4701430,4701430,4701430,4701430,3797412,3797412,3399428,3797412,3797412,3682976,4041266,2596008,2596008,2596008,2596008,4041266,4041266,4041266,4041266,5934788,3395806,3487470,2487728,2186703]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582,96500582,96500582,96500582,96500582,106644891,106644891,122417631,106644891,106644891,111751047,98102844,154879848,154879848,154879848,154879848,98102844,98102844,98102844,98102844,69255301,115463910,112196064,155287811,174072210],[4108999,4108999,4108999,4108999,4108999,3700481,3700481,3201106,3700481,3700481,3522937,4041266,2489776,2489776,2489776,2489776,4041266,4041266,4041266,4041266,5801421,3395806,3507463,2482982,2186703]⟩]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 103323916349861091 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 ![5000000000000,1490000000000,0,0] 103323916349861091 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 103323916349861091 ≤ 105713607701316393 := by decide +kernel
end p_31_27_3_0_0_v

namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,16953305015,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![124624687343,52026481633,0,689484634],
![0,0,8790627456,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,417956495981,0,2013920367],
![3492077870854,0,62641783633,0],
![43752279099431,0,0,0],
![0,705349587345,40813897361,0],
![21292518956820,202938782959,27672964712,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033932113827,95446702525,16746132738,547676859]
  | some i => match i.val with
    | 1 => ![440665989387,130387508713,16776153206,407709847]
    | 3 => ![440665989387,130387508713,16776153206,407709847]
    | 4 => ![440665989387,130387508713,16776153206,407709847]
    | 5 => ![1119084621267,95446702525,16746132738,518061909]
    | 7 => ![1221358646427,97615399981,17666480856,486639509]
    | 9 => ![1135584790915,96568117948,16832415582,512326689]
    | 10 => ![1173517007313,99854837055,18811112444,500038057]
    | 12 => ![1045540637406,95446702525,17580616429,543639675]
    | 13 => ![1378508371288,95446702525,16746132738,514482426]
    | 15 => ![1109179153893,95446702525,16746132738,521506827]
    | 16 => ![1184937580646,97031095965,16746132738,514482426]
    | 17 => ![1198454550886,95446702525,16770915573,514482426]
    | 18 => ![1199068501600,96222642748,17928596440,492882146]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358207,103936882,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,103936882,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,103358206,103936882,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,87177326,91816082,120822232,120822232,120822232,120822232,91816083,91816083,91816083,91816083,67271617,103936882,103936882,155690054,174072210],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,4565061,4330763,3245776,3245776,3245776,3245776,4330763,4330763,4330763,4330763,5981479,3794640,3794640,2476283,2186703]⟩,
⟨49888,97570707889,13558952330,0,0,0,0,[117385455,117385455,117385455,117385455,117385455,119311703,119311703,128891475,119311703,119311703,92164539,95125198,127734193,127734193,127734193,127734193,95125198,95125198,95125198,95125198,68863654,108080594,105021710,155998844,174072210],[3342004,3342004,3342004,3342004,3342004,3288070,3288070,3019842,3288070,3288070,4313163,4167142,3052246,3052246,3052246,3052246,4167142,4167142,4167142,4167142,5836971,3650561,3756920,2471141,2186703]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,87981922,92039111,121937352,121937352,121937352,121937352,92039111,92039111,92039111,92039111,67528464,106079561,104009997,155739872,174072210],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,4524422,4319498,3214554,3214554,3214554,3214554,4319498,4319498,4319498,4319498,5958165,3720138,3792097,2475453,2186703]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,89831621,99144979,124500917,124500917,124500917,124500917,99144979,99144979,99144979,99144979,68118931,109436783,106339515,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,4430996,3997211,3142775,3142775,3142775,3142775,3997211,3997211,3997211,3997211,5904569,3603405,3711099,2473546,2186703]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,83591062,91816082,115851898,115851898,115851898,115851898,91816083,91816083,91816083,91816083,66126796,103936882,104920500,155468006,174072210],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,4776477,4330763,3384943,3384943,3384943,3384943,4330763,4330763,4330763,4330763,6085394,3794640,3760439,2479981,2186703]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095931,113095931,122176627,113095931,113095931,99827671,91816082,138354808,138354808,138354808,138354808,91816082,91816082,91816082,91816082,71309909,103936882,103936882,156473317,174072210],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,3968351,4330763,2810561,2810561,2810561,2810561,4330763,4330763,4330763,4330763,5631120,3794640,3794640,2463239,2186703]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,86694304,91816082,120152795,120152795,120152795,120152795,91816082,91816083,91816083,91816083,67117425,103936882,103936882,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,4591909,4330763,3264520,3264520,3264520,3264520,4330763,4330763,4330763,4330763,5995475,3794640,3794640,2476781,2186703]⟩,
⟨48940,96986666722,14028681761,0,0,0,0,[113885002,113885002,113885002,113885002,113885002,113095931,113095931,122176627,113095931,113095931,90388526,91816082,125272752,125272752,125272752,125272752,91816082,91816082,91816082,91816082,68296709,106964169,103936882,155888880,174072210],[3448738,3448738,3448738,3448738,3448738,3476175,3476175,3207854,3476175,3476175,4402867,4330763,3121164,3121164,3121164,3121164,4330763,4330763,4330763,4330763,5888432,3689379,3794640,2472972,2186703]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,91047655,91816082,126186263,126186263,126186263,126186263,91816082,91816082,91816082,91816082,68507118,103936882,103936882,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,4369576,4330763,3095587,3095587,3095587,3095587,4330763,4330763,4330763,4330763,5869333,3794640,3794640,2472292,2186703]⟩,
⟨50132,96178577186,13861261203,0,0,0,0,[115243120,115243120,115243120,115243120,115243120,117805260,117805260,130806291,117805260,117805260,91077589,96068831,126227750,126227750,126227750,126227750,96068831,96068831,96068831,96068831,68516674,105419464,105331061,155931544,174072210],[3401988,3401988,3401988,3401988,3401988,3330250,3330250,2976329,3330250,3330250,4368064,4127251,3094425,3094425,3094425,3094425,4127251,4127251,4127251,4127251,5868466,3743089,3746163,2472261,2186703]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788,99371788,99371788,99371788,99371788,106644891,106644891,118414260,106644891,106644891,83025006,91816083,115067381,115067381,115067381,115067381,91816083,91816083,91816083,91816083,65946098,103936882,103936882,155432958,174072210],[3987623,3987623,3987623,3987623,3987623,3700481,3700481,3313198,3700481,3700481,4810144,4330763,3407626,3407626,3407626,3407626,4330763,4330763,4330763,4330763,6101795,3794640,3794640,2480565,2186703]⟩]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 103473970011129812 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 ![5000000000000,1490000000000,0,0] 103473970011129812 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 103473970011129812 ≤ 105860829170561139 := by decide +kernel
end p_31_27_9_0_0_v

namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![276244985076,1467508402,0,0],
![0,0,0,0],
![0,0,0,3846173],
![0,0,0,0],
![0,0,0,0],
![913593471594,25684492637,10432357533,609972694],
![1655549440,59227641969,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796462,400814718826,0,1804891462],
![4094530840596,0,68965396787,0],
![0,0,0,0],
![42889165728390,699720050794,33809810777,0],
![21290863407379,202395175728,27670112549,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206336261,104986064012,16733407913,541497892]
  | some i => match i.val with
    | 1 => ![440665989387,134634210243,15817748721,407709847]
    | 3 => ![440665989387,134634210243,15817748721,407709847]
    | 4 => ![440665989387,134634210243,15817748721,407709847]
    | 5 => ![1072235771528,101361767105,15787728254,555649998]
    | 7 => ![1106942258799,102548611390,16760365593,521845382]
    | 9 => ![1021542910209,101408590906,15811981405,555649998]
    | 10 => ![1173517007313,103000645838,18114917767,492897101]
    | 12 => ![961740940284,101365668205,16433662626,589048730]
    | 13 => ![1379654023197,101361767105,15787728254,555649998]
    | 15 => ![1109179153893,101361767105,15787728254,555649998]
    | 16 => ![1198341939829,101772137645,16105284006,544613400]
    | 17 => ![1198454550886,101361767105,15787728254,555649998]
    | 18 => ![1139587344124,102481296138,18493038347,505025737]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,77312140,77312140,71357016,77312140,77312140,90919014,83243611,151590853,151590853,151590853,151590853,83243611,83243611,83243611,83243611,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5179910,5179910,5627370,5179910,5179910,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,134572865316,15809557427,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,77312140,77312140,71357016,77312140,77312140,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5179910,5179910,5627370,5179910,5179910,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,134572865316,15809557427,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,77312140,77312140,71357016,77312140,77312140,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,5179910,5179910,5627370,5179910,5179910,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,101315389719,14895264843,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,105096252,105096252,101191711,105096252,105096252,110306180,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,70599892,115463910,112196064,155548606,174072210],[3831998,3831998,3831998,3831998,3831998,3754328,3754328,3910688,3754328,3754328,3573176,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5687642,3395806,3507463,2478639,2186703]⟩,
⟨49888,102501700104,12490662049,0,0,0,0,[106388808,106388808,106388808,106388808,106388808,112458462,112458462,103796121,112458462,112458462,111998577,97770105,183649250,183649250,183649250,183649250,97770105,97770105,97770105,97770105,71140145,116643765,113342526,155653393,174072210],[3709385,3709385,3709385,3709385,3709385,3498340,3498340,3800590,3498340,3498340,3514330,4055332,2071029,2071029,2071029,2071029,4055332,4055332,4055332,4055332,5644634,3362771,3467600,2476894,2186703]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[98181052,98181052,98181052,98181052,98181052,105515182,105515183,97387662,105515183,105515183,107834235,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,69810788,115463910,112196064,155395552,174072210],[4037960,4037960,4037960,4037960,4037960,3739761,3739761,4071499,3739761,3739761,3659127,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5751000,3395806,3507463,2481187,2186703]⟩,
⟨58946,102953531205,18105722451,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,117801668,117801668,108791990,117801668,117801668,115244990,102544656,192149976,192149976,192149976,192149976,102544656,102544656,102544656,102544656,72176477,117093137,114907768,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3330351,3330351,3625825,3330351,3330351,3401936,3853494,1968356,1968356,1968356,1968356,3853494,3853494,3853494,3853494,5562136,3350189,3413176,2473546,2186703]⟩,
⟨51784,101319289063,13278923968,0,0,0,0,[92433427,92433427,92433427,92433427,92433427,100653030,100653030,92900027,100653030,100653030,104918082,96060874,174931743,174931743,174931743,174931743,96060874,96060874,96060874,96060874,68879883,115467789,112957437,155214995,174072210],[4299582,4299582,4299582,4299582,4299582,3933460,3933460,4276015,3933460,3933460,3760523,4127587,2176321,2176321,2176321,2176321,4127587,4127587,4127587,4127587,5835498,3395698,3480990,2484194,2186703]⟩,
⟨46746,101315389719,10688858393,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096252,105096252,115184120,105096252,105096252,125296919,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,75385293,115463910,112196064,156476776,174072210],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3403640,3754328,3754328,3120488,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5313200,3395806,3507463,2463182,2186703]⟩,
⟨49416,101315389719,12570013049,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,105096252,105096252,103964007,105096252,105096252,112107673,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71174971,115463910,112196064,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3754328,3754328,3793696,3754328,3754328,3510537,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5641862,3395806,3507463,2476781,2186703]⟩,
⟨48940,101725575654,13042936495,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,108767823,108767823,110654882,108767823,108767823,116455533,95414757,179225016,179225016,179225016,179225016,95414757,95414757,95414757,95414757,72562912,115849121,112570372,155929351,174072210],[3403943,3403943,3403943,3403943,3403943,3626665,3626665,3561051,3626665,3626665,3368042,4154901,2124466,2124466,2124466,2124466,4154901,4154901,4154901,4154901,5531373,3385021,3494449,2472298,2186703]⟩,
⟨54848,101315389719,15445190180,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,110663331,105096252,105096252,116461024,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72564664,115463910,112196064,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3560757,3754328,3754328,3367888,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5531234,3395806,3507463,2472292,2186703]⟩,
⟨50132,102434415134,12496810333,0,0,0,0,[109526355,109526355,109526355,109526355,109526355,115112641,115112641,106245856,115112641,115112641,113590463,104001130,189391353,189391353,189391353,189391353,104001130,104001130,104001130,104001130,71648313,116576846,115385245,155751956,174072210],[3600291,3600291,3600291,3600291,3600291,3406052,3406052,3714355,3406052,3406052,3458979,3792406,2001675,2001675,2001675,2001675,3792406,3792406,3792406,3792406,5604181,3364645,3398009,2475252,2186703]⟩,
⟨51867,104938056243,16724826858,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,107845611,107845611,99538585,107845611,107845611,109231947,97587160,182124324,182124324,182124324,182124324,97587160,97587160,97587160,97587160,70256971,116582043,113282551,155482093,174072210],[3921503,3921503,3921503,3921503,3921503,3658731,3658731,3980572,3658731,3658731,3610527,4063065,2089448,2089448,2089448,2089448,4063065,4063065,4063065,4063065,5714940,3364499,3469686,2479746,2186703]⟩]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 104915668691524538 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 ![5000000000000,1490000000000,0,0] 104915668691524538 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 104915668691524538 ≤ 107333665069720448 := by decide +kernel
end p_31_31_0_0_0_v

namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![526488758658,3577657335,0,0],
![0,0,0,0],
![0,674536837,0,3375256],
![0,0,0,0],
![0,0,0,0],
![305861853706,45576982777,9081596100,692753385],
![0,15096883422,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,418483205973,0,472141352],
![3492077870854,0,63706964438,1388810178],
![43752279099431,0,0,99191574],
![0,908288370303,40284788133,0],
![21292518956820,0,28202073941,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780667377385,99114908939,15389983288,563896076]
  | some i => match i.val with
    | 1 => ![440665989387,136396622859,15420003756,407046737]
    | 3 => ![440665989387,136396622859,15420003756,407046737]
    | 4 => ![440665989387,136396622859,15420003756,407046737]
    | 5 => ![757384709965,99056620203,15414352610,582573493]
    | 7 => ![863329767921,101409852580,16731246248,514988628]
    | 9 => ![728479438668,103295311086,15414236440,606612495]
    | 10 => ![829017132452,107752478864,17063296041,529341519]
    | 12 => ![668131558407,98989073704,15833961311,663696208]
    | 13 => ![962076173779,99122035719,15389983288,561615828]
    | 15 => ![777619592225,99108110915,15389983288,566074431]
    | 16 => ![657574879718,100041840271,15389983288,674311085]
    | 17 => ![835597395360,101534144084,15414766123,561615684]
    | 18 => ![658459207731,98973718813,15812198521,673421829]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,136334485115,15411991386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,81084053,81084053,74838390,81084053,81084053,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4925584,4925584,5351032,4925584,4925584,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,136334485115,15411991386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,81084053,81084053,74838390,81084053,81084053,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4925584,4925584,5351032,4925584,4925584,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,136334485115,15411991386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,81084053,81084053,74838390,81084053,81084053,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4925584,4925584,5351032,4925584,4925584,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,99011279782,15406395570,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,100586637,100586637,96343500,103936882,103936882,77520718,87986220,129251642,129251642,129251642,129251642,87986220,87986220,87986220,87986220,64814475,104095281,103936882,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3936267,3936267,4115640,3794640,3794640,5165482,4524205,3010470,3010470,3010470,3010470,4524205,4524205,4524205,4524205,6213383,3789132,3794640,2484220,2186703]⟩,
⟨49888,101363453562,12737261042,0,0,0,0,[106535897,106535897,106535897,106535897,106535897,112997616,112997616,104293745,112997616,112997616,82686943,92809921,137865377,137865377,137865377,137865377,92809921,92809921,92809921,92809921,66463656,108591583,105518236,155533343,174072210],[3704270,3704270,3704270,3704270,3704270,3479593,3479593,3782231,3479593,3479593,4830250,4280566,2821310,2821310,2821310,2821310,4280566,4280566,4280566,4280566,6054817,3632793,3739655,2478893,2186703]⟩,
⟨53272,103248063899,15406269674,0,0,0,0,[89895233,89895233,89895233,89895233,89895233,102033781,102033781,94174423,102033781,102033781,76111210,87986220,126901543,126901543,126901543,126901543,87986220,87986220,87986220,87986220,64364526,106964169,103936882,155126198,174072210],[4427783,4427783,4427783,4427783,4427783,3875091,3875091,4211646,3875091,3875091,5262984,4524205,3075559,3075559,3075559,3075559,4524205,4524205,4524205,4524205,6259576,3689379,3794640,2485673,2186703]⟩,
⟨58946,107703226629,17054573796,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,110207858,110207858,101718874,110207858,110207858,81013741,93906877,135075619,135075619,135075619,135075619,93906877,93906877,93906877,93906877,65929531,108382314,105877852,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3576594,3576594,3888403,3576594,3576594,4929765,4225160,2882574,2882574,2882574,2882574,4225160,4225160,4225160,4225160,6103299,3640070,3727151,2480618,2186703]⟩,
⟨51784,98943763669,13808954288,0,0,0,0,[82448217,82448217,82448217,82448217,82448217,97127255,97127256,89645832,97127255,97127255,73168443,88097870,121995017,121995017,121995017,121995017,88097870,88097870,88097870,88097870,63425125,103966220,104460206,154943993,174072210],[4844449,4844449,4844449,4844449,4844449,4082507,4082507,4440380,4082507,4082507,5483169,4518566,3212939,3212939,3212939,3212939,4518566,4518566,4518566,4518566,6356020,3793620,3776443,2488707,2186703]⟩,
⟨46746,99076665870,11171505399,0,0,0,0,[112282179,112282179,112282179,112282179,112282179,103936882,103936882,111703805,103936882,103936882,87502144,87986220,145893846,145893846,145893846,145893846,87986220,87986220,87986220,87986220,68000783,104220269,103936882,155831483,174072210],[3504469,3504469,3504469,3504469,3504469,3794640,3794640,3524580,3794640,3794640,4548655,4524205,2645002,2645002,2645002,2645002,4524205,4524205,4524205,4524205,5915293,3784786,3794640,2473928,2186703]⟩,
⟨49416,99062747331,13055230193,0,0,0,0,[95959160,95959160,95959160,95959160,95959160,103223725,103223725,97861946,103936882,103936882,78507434,87986220,130896810,130896810,130896810,130896810,87986220,87986220,87986220,87986220,65129458,104087054,103936882,155274564,174072210],[4131887,4131887,4131887,4131887,4131887,3824787,3824787,4051449,3794640,3794640,5097225,4524205,2974342,2974342,2974342,2974342,4524205,4524205,4524205,4524205,6181045,3789418,3794640,2483202,2186703]⟩,
⟨48940,99996056651,13402695502,0,0,0,0,[81145504,81145504,81145504,81145504,81145504,96268953,96268953,88853641,96268953,96268953,72653662,87986220,121136714,121136714,121136714,121136714,87986220,87986220,87986220,87986220,63260794,105977733,103936882,154912120,174072210],[4921929,4921929,4921929,4921929,4921929,4118791,4118791,4480393,4118791,4118791,5524149,4524205,3236971,3236971,3236971,3236971,4524205,4524205,4524205,4524205,6372891,3723678,3794640,2489238,2186703]⟩,
⟨54848,101487689154,15406805617,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103936882,103936882,102212692,103936882,103936882,81334634,87986220,135610649,135610649,135610649,135610649,87986220,87986220,87986220,87986220,66031967,106964169,103936882,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3794640,3794640,3867527,3794640,3794640,4910680,4524205,2870824,2870824,2870824,2870824,4524205,4524205,4524205,4524205,6094001,3689379,3794640,2480287,2186703]⟩,
⟨50132,98928415685,13261498300,0,0,0,0,[81254640,81254640,81254640,81254640,81254640,96340857,96340858,88920008,96340857,96340857,72696788,87986220,121208619,121208619,121208619,121208619,87986220,87986220,87986220,87986220,63274561,103936882,104434554,154914790,174072210],[4915438,4915438,4915438,4915438,4915438,4115751,4115751,4477041,4115751,4115751,5520716,4524205,3234958,3234958,3234958,3234958,4524205,4524205,4524205,4524205,6371477,3794640,3777335,2489194,2186703]⟩,
⟨45067,99069542297,12892570579,0,0,0,0,[96335274,96335274,96335274,96335274,96335274,103571885,103571885,98090664,103936882,103936882,78656059,87986220,131144615,131144615,131144615,131144615,87986220,87986220,87986220,87986220,65176902,104206652,103936882,155283766,174072210],[4115987,4115987,4115987,4115987,4115987,3810069,3810069,4041781,3794640,3794640,5086944,4524205,2968900,2968900,2968900,2968900,4524205,4524205,4524205,4524205,6176174,3785260,3794640,2483049,2186703]⟩]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 99599647788171000 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 ![5000000000000,1490000000000,0,0] 99599647788171000 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 99599647788171000 ≤ 101986715892380918 := by decide +kernel
end p_31_31_11_0_0_v

namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136698945402,0,0,0],
![0,0,0,146751476],
![77695305835,22931174423,0,0],
![0,0,0,720398862],
![0,0,0,0],
![570619178338,51101311208,0,0],
![0,0,4045261289,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,418618420613,0,1788875930],
![3492077870854,0,66516311221,0],
![43752279099431,0,0,0],
![0,706473620572,40476504724,0],
![21292518956818,201814749733,28010357349,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761504949847,90399099523,17616971317,611393622]
  | some i => match i.val with
    | 1 => ![440665989387,126528812748,17646991783,407046737]
    | 3 => ![440665989387,126528812748,17646991783,407046737]
    | 4 => ![440665989387,126528812748,17646991783,407046737]
    | 5 => ![757384709965,90270157430,17616971317,617003274]
    | 7 => ![894987609136,92893034921,19548490394,529155948]
    | 9 => ![729975509692,92731498567,17641224467,635016613]
    | 10 => ![829017132452,96865398720,19472700987,566257590]
    | 12 => ![688213792359,89777329696,19321415398,668376168]
    | 13 => ![1039102468560,91537709348,17616971317,561861161]
    | 15 => ![840821223609,91537709348,17616971317,561861161]
    | 16 => ![664703490889,90852528657,17616971317,688922985]
    | 17 => ![835597395360,91537709348,17641754150,561861161]
    | 18 => ![681872539760,89732078911,20047571546,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,64916922,64916922,51418412,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098202,58098202,58098202,58098202,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,95083650,95083650,72923522,103842346,103842346,75212401,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64814475,104964984,103936882,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,4168898,4168898,5502666,3798636,3798636,5325159,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6213383,3758892,3794640,2484220,2186703]⟩,
⟨49888,92850467176,14581583690,0,0,0,0,[110442502,110442502,110442502,110442502,110442502,110243929,110243929,83249405,118546298,118546298,81922361,84831171,159345038,159345038,159345038,159345038,84831171,84831171,84831171,84831171,66956454,109307591,106213980,155628926,174072210],[3568436,3568436,3568436,3568436,3568436,3575340,3575340,4796797,3309501,3309501,4875724,4702720,2415416,2415416,2415416,2415416,4702720,4702720,4702720,4702720,6010086,3607897,3715464,2477301,2186703]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828,90079828,90079828,90079828,90079828,92611081,92611081,70866698,100913450,100913450,73875837,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64387811,106964169,103936882,155130715,174072210],[4418459,4418459,4418459,4418459,4418459,4290609,4290609,5666402,3922451,3922451,5426856,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6257186,3689379,3794640,2485598,2186703]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103194455,103194455,78298896,111496824,111496824,78705424,84461740,158651106,158651106,158651106,158651106,84461740,84461740,84461740,84461740,65929531,108382314,106092869,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3826025,3826025,5111651,3531776,3531776,5083529,4724693,2426972,2426972,2426972,2426972,4724693,4724693,4724693,4724693,6103299,3640070,3719675,2480618,2186703]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367,84926367,84926367,84926367,84926367,88148495,88148496,67732837,96450864,96450864,71839393,84014733,157426114,157426114,157426114,157426114,84014733,84014733,84014733,84014733,63737730,104023342,105946327,155004626,174072210],[4697058,4697058,4697058,4697058,4697058,4516009,4516009,5939614,4111101,4111101,5588970,4751279,2447372,2447372,2447372,2447372,4751279,4751279,4751279,4751279,6323926,3791633,3724770,2487698,2186703]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474,128226474,128226474,128226474,128226474,103897647,103897647,94063983,118977329,118977329,88949885,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69199807,106964169,103936882,156064044,174072210],[3038462,3038462,3038462,3038462,3038462,3796298,3796298,4217225,3297433,3297433,4475531,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5806458,3689379,3794640,2470055,2186703]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322,103758322,103758322,103758322,103758322,103897647,103897647,79184701,112758201,112758201,79281038,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66113280,106964169,103936882,155465385,174072210],[3802188,3802188,3802188,3802188,3802188,3796298,3796298,5050375,3487918,3487918,5043711,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6086620,3689379,3794640,2480025,2186703]⟩,
⟨48940,90810878829,15313313680,0,0,0,0,[82025184,82025184,82025184,82025184,82025184,85636245,85636245,65968603,93938614,93938614,70692960,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,63371761,106077716,103936882,154933643,174072210],[4869609,4869609,4869609,4869609,4869609,4654838,4654838,6099753,4223557,4223557,5680233,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6361498,3720202,3794640,2488880,2186703]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103897647,103897647,78792714,112200015,112200015,79026316,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66031967,106964169,103936882,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3796298,3796298,5077491,3507326,3507326,5061332,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6094001,3689379,3794640,2480287,2186703]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844,84143844,84143844,84143844,84143844,87470877,87470877,67256978,95773246,95773246,71530171,86625631,156748496,156748496,156748496,156748496,86625631,86625631,86625631,86625631,63639019,103936882,106802258,154985480,174072210],[4743600,4743600,4743600,4743600,4743600,4550234,4550234,5982808,4139746,4139746,5613586,4595993,2458657,2458657,2458657,2458657,4595993,4595993,4595993,4595993,6334060,3794640,3695009,2488017,2186703]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601,93970601,93970601,93970601,93970601,95980257,95980257,73232709,104282625,104282625,75413317,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64878612,105211352,103936882,155225910,174072210],[4221941,4221941,4221941,4221941,4221941,4130995,4130995,5478053,3782618,3782618,5311261,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6206798,3750326,3794640,2484013,2186703]⟩]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 98011318376000535 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 ![5000000000000,1490000000000,0,0] 98011318376000535 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 98011318376000535 ≤ 100398415274216206 := by decide +kernel
end p_31_31_15_0_0_v

namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007675,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![276244985076,1467508402,0,0],
![0,0,0,0],
![0,0,0,3846173],
![0,0,0,0],
![0,0,0,0],
![913593471594,25684492637,10432357532,609972694],
![1655837482,59227641969,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796462,400814718826,0,1654185987],
![4094530840596,0,68965396787,0],
![0,0,0,150705478],
![40800751580979,715558830194,51455748561,0],
![20481127975701,189192871837,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206347308,104986064012,16733407913,541497892]
  | some i => match i.val with
    | 1 => ![440666000435,134634210243,15817748721,407709847]
    | 3 => ![440666000435,134634210243,15817748721,407709847]
    | 4 => ![440666000435,134634210243,15817748721,407709847]
    | 5 => ![1072235787512,101361767105,15787728281,555649997]
    | 7 => ![1106942269846,102548611390,16760365620,521845381]
    | 9 => ![1021542926192,101408590906,15811981405,555649997]
    | 10 => ![1173517018360,103000645838,18114917767,492897101]
    | 12 => ![961740951331,101365668205,20242145911,589048730]
    | 13 => ![1379654039182,101361767105,15787728281,555649997]
    | 15 => ![1109179169877,101361767105,15787728281,555649997]
    | 16 => ![1212167612837,101668789287,15968373844,549371123]
    | 17 => ![1198454566871,101361767105,15787728281,555649997]
    | 18 => ![1140015947972,102464537835,21296107393,504875821]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2863447,100334165,3946940,[64841801,64841801,64841801,64841801,64841801,77312140,77312140,71357016,77312140,77312140,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463911,112196064,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5179910,5179910,5627370,5179910,5179910,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,134572865316,15809557427,135946601,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,77312140,77312140,71357016,77312140,77312140,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5179910,5179910,5627370,5179910,5179910,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,134572865316,15809557427,135946601,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,77312140,77312140,71357016,77312140,77312140,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463911,112196064,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,5179910,5179910,5627370,5179910,5179910,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,101315389719,14895264843,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,105096251,105096251,101191711,105096251,105096251,110306180,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70599892,115463910,112196064,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,3754328,3754328,3910688,3754328,3754328,3573176,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5687642,3395806,3507463,2583645,2286179]⟩,
⟨49888,102501700104,12490662049,0,0,0,0,[106388808,106388808,106388808,106388808,106388808,112458462,112458462,103796121,112458462,112458462,111998577,97770105,183649250,183649250,183649250,183649250,97770105,97770105,97770105,97770105,71140145,116643765,113342526,149347966,167105505],[3709385,3709385,3709385,3709385,3709385,3498340,3498340,3800590,3498340,3498340,3514330,4055332,2071029,2071029,2071029,2071029,4055332,4055332,4055332,4055332,5644634,3362771,3467600,2581899,2286179]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[98181052,98181052,98181052,98181052,98181052,105515182,105515183,97387662,105515183,105515183,107834235,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,69810788,115463910,112196064,149090125,167105505],[4037960,4037960,4037960,4037960,4037960,3739761,3739761,4071499,3739761,3739761,3659127,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5751000,3395806,3507463,2586193,2286179]⟩,
⟨58946,102953531205,18105722451,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,117801668,117801668,108791990,117801668,117801668,115244990,102544656,192149976,192149976,192149976,192149976,102544656,102544656,102544656,102544656,72176477,117093137,114907768,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3330351,3330351,3625825,3330351,3330351,3401936,3853494,1968356,1968356,1968356,1968356,3853494,3853494,3853494,3853494,5562136,3350189,3413176,2578552,2286179]⟩,
⟨51784,101319289063,13278923968,0,0,0,0,[92433427,92433427,92433427,92433427,92433427,100653030,100653030,92900027,100653030,100653030,104918082,96060874,174931743,174931743,174931743,174931743,96060874,96060874,96060874,96060874,68879883,115467789,117446963,148909568,167105505],[4299582,4299582,4299582,4299582,4299582,3933460,3933460,4276015,3933460,3933460,3760523,4127587,2176321,2176321,2176321,2176321,4127587,4127587,4127587,4127587,5835498,3395698,3340282,2589200,2286179]⟩,
⟨46746,101315389719,10688858393,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096251,115184120,105096251,105096251,125296919,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,75385293,115463910,112196064,150171349,167105505],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3403640,3754328,3754328,3120488,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5313200,3395806,3507463,2568187,2286179]⟩,
⟨49416,101315389719,12570013049,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,105096252,105096252,103964007,105096252,105096252,112107673,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71174971,115463910,112196064,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3754328,3754328,3793696,3754328,3754328,3510537,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5641862,3395806,3507463,2581787,2286179]⟩,
⟨48940,101622273787,13064424421,0,0,0,0,[116502109,116502109,116502109,116502109,116502109,107843169,107843169,111692392,107843169,107843169,117129727,94922495,178300362,178300362,178300362,178300362,94922495,94922495,94922495,94922495,72778131,115683042,112408994,149665667,167105505],[3366737,3366737,3366737,3366737,3366737,3658816,3658816,3524976,3658816,3658816,3349165,4175711,2135634,2135634,2135634,2135634,4175711,4175711,4175711,4175711,5514240,3389671,3500060,2576609,2286179]⟩,
⟨54848,101315389719,15445190180,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,110663331,105096252,105096252,116461024,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72564664,115463910,112196064,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3560757,3754328,3754328,3367888,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5531234,3395806,3507463,2577298,2286179]⟩,
⟨50132,102417664369,12500463816,0,0,0,0,[109567546,109567546,109567546,109567546,109567546,114962705,114962705,106278017,114962705,114962705,113611362,104020265,189426199,189426199,189426199,189426199,104020265,104020265,104020265,104020265,71654984,116560186,118689283,149447823,167105505],[3598858,3598858,3598858,3598858,3598858,3411266,3411266,3713237,3411266,3411266,3458253,3791740,2001254,2001254,2001254,2001254,3791740,3791740,3791740,3791740,5603650,3365111,3305498,2580237,2286179]⟩,
⟨51867,104938056243,16724826858,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,107845611,107845611,99538585,107845611,107845611,109231947,97587160,182124324,182124324,182124324,182124324,97587160,97587160,97587160,97587160,70256971,116582043,113282551,149176666,167105505],[3921503,3921503,3921503,3921503,3921503,3658731,3658731,3980572,3658731,3658731,3610527,4063065,2089448,2089448,2089448,2089448,4063065,4063065,4063065,4063065,5714940,3364499,3469686,2584752,2286179]⟩]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 102815615966983362 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 ![5000000000000,1490000000000,0,0] 102815615966983362 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 102815615966983362 ≤ 105256326786417990 := by decide +kernel
end p_31_31_16_0_0_v

namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![250946971997,0,0,422884494],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![211836792576,3080516680,0,0],
![0,0,0,0],
![0,0,0,2913921],
![0,0,0,0],
![0,0,0,0],
![961047699770,25286451894,10432357533,610904947],
![1660026506,59625682711,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,400814718826,0,1645894711],
![4094530840596,0,68965396787,0],
![0,0,0,158996754],
![40800751580979,715281786506,51455748561,0],
![20481123786679,189469915527,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050109409041,99748758826,15787728280,570464139]
  | some i => match i.val with
    | 1 => ![440666000434,134634210243,15817748721,406539133]
    | 3 => ![440666000434,134634210243,15817748721,406539133]
    | 4 => ![440666000434,134634210243,15817748721,406539133]
    | 5 => ![1072235825864,99748758826,15787728280,560848030]
    | 7 => ![1152736808040,101014785427,16825256911,525861946]
    | 9 => ![1085951190293,101408590906,15811981405,555649997]
    | 10 => ![1173516955947,103830333388,17931300740,516853157]
    | 12 => ![1015738779759,99748758826,19447894409,588311897]
    | 13 => ![1379654077534,99748758826,15787728280,555649997]
    | 15 => ![1109179208230,99748758826,15787728280,555649997]
    | 16 => ![1212167651189,100055781008,15968373843,549371123]
    | 17 => ![1198454605223,99748758826,15812511089,555649997]
    | 18 => ![1163017032578,100492693121,18573431818,521397616]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,134572865316,15809557427,135946600,2863447,100334165,3946940,[66471257,66471257,66471257,66471257,66471257,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463911,112196064,148042798,167105505],[6054127,6054127,6054127,6054127,6054127,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,134572865316,15809557427,135946600,2863447,100334165,3946940,[66471257,66471257,66471257,66471257,66471257,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463910,112196064,148042798,167105505],[6054127,6054127,6054127,6054127,6054127,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,134572865316,15809557427,135946600,2863447,100334165,3946940,[66471257,66471257,66471257,66471257,66471257,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,115463911,112196064,148042798,167105505],[6054127,6054127,6054127,6054127,6054127,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,99703107048,15252924519,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,96358436,104400062,104400062,109479449,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70335979,115463910,112196064,149191991,167105505],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4115008,3778535,3778535,3601922,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5708651,3395806,3507463,2584497,2286179]⟩,
⟨49888,100968564129,12822813103,0,0,0,0,[110790143,110790143,110790143,110790143,110790143,110945094,110945094,102399323,110945094,110945094,113404935,98003421,184087507,184087507,184087507,184087507,98003421,98003421,98003421,98003421,71589088,116722481,113419014,149435042,167105505],[3556348,3556348,3556348,3556348,3556348,3550960,3550960,3859638,3550960,3550960,3465430,4045469,2065736,2065736,2065736,2065736,4045469,4045469,4045469,4045469,5608896,3360567,3464941,2580449,2286179]⟩,
⟨53272,101362192456,15803835715,0,0,0,0,[104371361,104371361,104371361,104371361,104371361,105515182,105515182,97387662,105515182,105515182,110148260,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70549480,115463910,112196064,149233401,167105505],[3779533,3779533,3779533,3779533,3779533,3739761,3739761,4071499,3739761,3739761,3578667,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5691655,3395806,3507463,2583807,2286179]⟩,
⟨58946,103782845521,17922188024,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,112634626,112634626,103958716,112634626,112634626,114418259,101884460,190771552,190771552,190771552,190771552,101884460,101884460,101884460,101884460,71912565,118031860,114691336,149497783,167105505],[3486904,3486904,3486904,3486904,3486904,3492214,3492214,3793880,3492214,3492214,3430197,3881403,1985005,1985005,1985005,1985005,3881403,3881403,3881403,3881403,5583145,3323905,3420701,2579405,2286179]⟩,
⟨51784,99703107048,13639528604,0,0,0,0,[97623187,97623187,97623187,97623187,97623187,99806624,99806624,92118817,99806624,99806624,106724462,95976096,177943551,177943551,177943551,177943551,95976096,95976096,95976096,95976096,69456522,115463911,116510767,149021412,167105505],[4061543,4061543,4061543,4061543,4061543,3969241,3969241,4315473,3969241,3969241,3697714,4131171,2139944,2139944,2139944,2139944,4131171,4131171,4131171,4131171,5783156,3395806,3366495,2587338,2286179]⟩,
⟨46746,99703107048,11036450797,0,0,0,0,[115184121,115184121,115184121,115184121,115184121,105096251,105096251,115184121,105096251,105096251,124470188,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,75121380,115463911,112196064,150120161,167105505],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3403640,3754328,3754328,3143636,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5331456,3395806,3507463,2569040,2286179]⟩,
⟨49416,99703107048,12917297286,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,105096251,105096251,99130733,105096251,105096251,111280941,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70911059,115463910,112196064,149303532,167105505],[3701908,3701908,3701908,3701908,3701908,3754328,3754328,3997813,3754328,3754328,3539283,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5662871,3395806,3507463,2582639,2286179]⟩,
⟨48940,100009991116,13399796979,0,0,0,0,[116502109,116502109,116502109,116502109,116502109,107843169,107843169,106859117,107843169,107843169,116302996,94922495,178300362,178300362,178300362,178300362,94922495,94922495,94922495,94922495,72514218,115683042,112408994,149614479,167105505],[3366737,3366737,3366737,3366737,3366737,3658816,3658816,3693032,3658816,3658816,3372313,4175711,2135634,2135634,2135634,2135634,4175711,4175711,4175711,4175711,5535249,3389671,3500060,2577461,2286179]⟩,
⟨54848,99703107048,15804371658,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,105830057,105096252,105096252,115634293,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72300752,115463910,112196064,149573076,167105505],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3728813,3754328,3754328,3391036,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5552243,3395806,3507463,2578151,2286179]⟩,
⟨50132,100446706686,12930346263,0,0,0,0,[111778182,111778182,111778182,111778182,111778182,111752207,111752207,103170765,111752207,111752207,113906233,104290244,189917844,189917844,189917844,189917844,104290244,104290244,104290244,104290244,71749114,116203463,115480025,149466081,167105505],[3521993,3521993,3521993,3521993,3521993,3522897,3522897,3827026,3522897,3522897,3448000,3782353,1995316,1995316,1995316,1995316,3782353,3782353,3782353,3782353,5596156,3375099,3395355,2579932,2286179]⟩,
⟨45067,99703107048,12771666354,0,0,0,0,[100926588,100926588,100926588,100926588,100926588,102601107,102601107,94698049,102601107,102601107,108400497,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,69991552,115463910,112196064,149125186,167105505],[3921896,3921896,3921896,3921896,3921896,3851108,3851108,4185199,3851108,3851108,3639437,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5736069,3395806,3507463,2585610,2286179]⟩]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 102076409981641922 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 ![5000000000000,1490000000000,0,0] 102076409981641922 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 102076409981641922 ≤ 104488500492328306 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136698945402,0,0,0],
![0,0,0,0],
![77695305835,22931174423,0,146751476],
![0,0,0,0],
![0,0,0,609659018],
![1116682374505,75687121735,5793767687,0],
![1435044221,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,260445007991,0,277649399],
![4094530840596,139760745878,71774743570,1378438746],
![40800751580979,0,0,0],
![0,902115226520,28271555775,0],
![20481348768962,2636475512,26938333026,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750785717959,91081879006,17616971342,618559898]
  | some i => match i.val with
    | 1 => ![440666000434,126528812748,17646991783,407046737]
    | 3 => ![440666000434,126528812748,17646991783,407046737]
    | 4 => ![440666000434,126528812748,17646991783,407046737]
    | 5 => ![757384725949,91081879006,17616971342,614148254]
    | 7 => ![929789275635,93688859016,18649679203,525969206]
    | 9 => ![729975525677,92731498567,17641224467,635016613]
    | 10 => ![829017143499,96865398720,19472700987,566257590]
    | 12 => ![688213803405,89777329696,19321398902,668376168]
    | 13 => ![1039102484544,91537709348,17616971342,561861689]
    | 15 => ![840821239593,91537709348,17616971342,561861689]
    | 16 => ![664703506873,91081879006,17616971342,688922985]
    | 17 => ![835597411345,91537709348,17641754150,561861689]
    | 18 => ![681872550806,89732078911,20485630486,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,64916922,64916922,51418412,73219290,73219290,87865806,80448155,158106798,158106798,158106798,158106798,80448155,80448155,80448155,80448155,64411047,115463910,112196064,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448155,80448155,80448155,80448155,64411046,115463910,112196064,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,95539978,95539978,72923522,103842346,103842346,101840245,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,68872021,115463910,112196064,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,4149607,4149607,5502666,3798636,3798636,3883272,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5836211,3395806,3507463,2589226,2286179]⟩,
⟨49888,93645933271,14409247442,0,0,0,0,[114737112,114737112,114737112,114737112,114737112,113962803,113962803,85860992,122265171,122265171,110247266,87885073,165081420,165081420,165081420,165081420,87885073,87885073,87885073,87885073,71555742,116716634,113413333,149428574,167105505],[3419110,3419110,3419110,3419110,3419110,3446033,3446033,4641471,3205375,3205375,3575224,4529314,2319886,2319886,2319886,2319886,4529314,4529314,4529314,4529314,5611550,3360731,3465138,2580557,2286179]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828,90079828,90079828,90079828,90079828,92611081,92611081,70866698,100913450,100913450,100503681,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,68445357,115463910,112196064,148825288,167105505],[4418459,4418459,4418459,4418459,4418459,4290609,4290609,5666402,3922451,3922451,3939774,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5874939,3395806,3507463,2590604,2286179]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103194455,103194455,78298896,111496824,111496824,105333268,90748502,170460023,170460023,170460023,170460023,90748502,90748502,90748502,90748502,69987077,117682694,114352051,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3826025,3826025,5111651,3531776,3531776,3746087,4384686,2230331,2230331,2230331,2230331,4384686,4384686,4384686,4384686,5736426,3333682,3432499,2585624,2286179]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367,84926367,84926367,84926367,84926367,88148495,88148496,67732837,96450864,96450864,98467237,90154611,169620376,169620376,169620376,169620376,90154611,90154611,90154611,90154611,67795276,115508895,114205509,148699199,167105505],[4697058,4697058,4697058,4697058,4697058,4516009,4516009,5939614,4111101,4111101,4025861,4414682,2244298,2244298,2244298,2244298,4414682,4414682,4414682,4414682,5933947,3394547,3437594,2592704,2286179]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474,128226474,128226474,128226474,128226474,103897647,103897647,94063983,118977329,118977329,115577729,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,73257353,115463910,112196064,149758617,167105505],[3038462,3038462,3038462,3038462,3038462,3796298,3796298,4217225,3297433,3297433,3392620,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5476091,3395806,3507463,2575061,2286179]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322,103758322,103758322,103758322,103758322,103897647,103897647,79184701,112758201,112758201,105908882,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70170826,115463910,112196064,149159958,167105505],[3802188,3802188,3802188,3802188,3802188,3796298,3796298,5050375,3487918,3487918,3726072,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5721798,3395806,3507463,2585030,2286179]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184,82025184,82025184,82025184,82025184,85636245,85636245,65968603,93938614,93938614,97320804,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,67429307,115463910,112196064,148628216,167105505],[4869609,4869609,4869609,4869609,4869609,4654838,4654838,6099753,4223557,4223557,4074325,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5967165,3395806,3507463,2593886,2286179]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103897647,103897647,78792714,112200015,112200015,105654161,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70089513,115463910,112196064,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3796298,3796298,5077491,3507326,3507326,3734929,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5728271,3395806,3507463,2585293,2286179]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844,84143844,84143844,84143844,84143844,87470877,87470877,67256978,95773246,95773246,98158015,89871493,177483263,177483263,177483263,177483263,89871493,89871493,89871493,89871493,67696565,115463910,115577806,148680053,167105505],[4743600,4743600,4743600,4743600,4743600,4550234,4550234,5982808,4139746,4139746,4038933,4428982,2145503,2145503,2145503,2145503,4428982,4428982,4428982,4428982,5942907,3395806,3392617,2593022,2286179]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855,92647855,92647855,92647855,92647855,94834838,94834838,72428336,103137207,103137207,101518464,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,68769300,115463910,112196064,148888119,167105505],[4288752,4288752,4288752,4288752,4288752,4179416,4179416,5542086,3828445,3828445,3896875,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5845535,3395806,3507463,2589557,2286179]⟩]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 98052103979281635 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 ![5000000000000,1490000000000,0,0] 98052103979281635 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 98052103979281635 ≤ 100464628119679756 := by decide +kernel
end p_31_31_23_0_0_v

namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3577657335,0,0],
![526488758658,0,0,0],
![0,0,0,0],
![0,674536837,0,3375256],
![0,0,0,0],
![0,0,0,0],
![305861853706,60673866197,9081596100,143390601],
![0,0,0,549362784],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,306874396374,0,472141352],
![3492077870855,111608809600,60734313792,1613611157],
![0,0,0,0],
![41663864952020,722489967587,38059428577,0],
![20482783813184,188351976837,27130049618,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780667393368,99114908939,15389983313,563896076]
  | some i => match i.val with
    | 1 => ![440666000433,136396622859,15420003756,407046737]
    | 3 => ![440666000433,136396622859,15420003756,407046737]
    | 4 => ![440666000433,136396622859,15420003756,407046737]
    | 5 => ![757384725948,99056620203,15414352610,582573493]
    | 7 => ![863329778966,100134751429,16731246141,514985912]
    | 9 => ![728479454651,103295311086,15414236440,606612495]
    | 10 => ![829017143498,107752478864,17063296041,529341519]
    | 12 => ![668131569453,99282082193,15890882506,663696208]
    | 13 => ![962076189763,99122035719,15389983313,561615968]
    | 15 => ![777619608208,99108110915,15389983313,566074431]
    | 16 => ![657574895701,100202286750,15389983313,674311085]
    | 17 => ![835597411344,101534144084,15414766123,561615968]
    | 18 => ![658459223715,100125177370,15866697114,673421829]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,136334485115,15411991386,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,81084053,81084053,74838390,81084053,81084053,63546279,76956849,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,4925584,4925584,5351032,4925584,4925584,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,136334485115,15411991386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,81084053,81084053,74838390,81084053,81084053,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,4925584,4925584,5351032,4925584,4925584,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,136334485115,15411991386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,81084053,81084053,74838390,81084053,81084053,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,4925584,4925584,5351032,4925584,4925584,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,99011279782,15406395570,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,100586637,100586638,96343500,103936882,103936882,77520718,87986220,129251642,129251642,129251642,129251642,87986220,87986220,87986220,87986220,64814475,103358207,100432974,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,3936267,3936267,4115640,3794640,3794640,5165482,4524205,3010470,3010470,3010470,3010470,4524205,4524205,4524205,4524205,6213383,3819102,3942763,2589226,2286179]⟩,
⟨49888,100088926013,13013385062,0,0,0,0,[106535897,106535897,106535897,106535897,106535897,112997616,112997616,104293745,112997616,112997616,82686943,92809921,137865377,137865377,137865377,137865377,92809921,92809921,92809921,92809921,66463656,104985620,102014329,149227916,167105505],[3704270,3704270,3704270,3704270,3704270,3479593,3479593,3782231,3479593,3479593,4830250,4280566,2821310,2821310,2821310,2821310,4280566,4280566,4280566,4280566,6054817,3758174,3875913,2583899,2286179]⟩,
⟨53272,103248063899,15406269674,0,0,0,0,[89895233,89895233,89895233,89895233,89895233,102033781,102033781,94174423,102033781,102033781,76111210,87986220,126901543,126901543,126901543,126901543,87986220,87986220,87986220,87986220,64364526,103358207,100432974,148820771,167105505],[4427783,4427783,4427783,4427783,4427783,3875091,3875091,4211646,3875091,3875091,5262984,4524205,3075559,3075559,3075559,3075559,4524205,4524205,4524205,4524205,6259576,3819102,3942763,2590679,2286179]⟩,
⟨58946,107703226629,17054573796,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,110207858,110207858,101718874,110207858,110207858,81013741,93906877,135075619,135075619,135075619,135075619,93906877,93906877,93906877,93906877,65929531,105355710,102373944,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3576594,3576594,3888403,3576594,3576594,4929765,4225160,2882574,2882574,2882574,2882574,4225160,4225160,4225160,4225160,6103299,3745306,3860711,2585624,2286179]⟩,
⟨51784,98943763669,13808954288,0,0,0,0,[82448217,82448217,82448217,82448217,82448217,97127255,97127256,89645832,97127255,97127255,73168443,88097870,121995017,121995017,121995017,121995017,88097870,88097870,88097870,88097870,63425125,103966220,101023780,148638566,167105505],[4844449,4844449,4844449,4844449,4844449,4082507,4082507,4440380,4082507,4082507,5483169,4518566,3212939,3212939,3212939,3212939,4518566,4518566,4518566,4518566,6356020,3793620,3917787,2593713,2286179]⟩,
⟨46746,99076665870,11171505399,0,0,0,0,[112282179,112282179,112282179,112282179,112282179,103936882,103936882,111703805,103936882,103936882,87502144,87986220,145893846,145893846,145893846,145893846,87986220,87986220,87986220,87986220,68000783,103358207,100432974,149526056,167105505],[3504469,3504469,3504469,3504469,3504469,3794640,3794640,3524580,3794640,3794640,4548655,4524205,2645002,2645002,2645002,2645002,4524205,4524205,4524205,4524205,5915293,3819102,3942763,2578934,2286179]⟩,
⟨49416,99062747331,13055230193,0,0,0,0,[95959160,95959160,95959160,95959160,95959160,103223725,103223725,97861946,103936882,103936882,78507434,87986221,130896810,130896810,130896810,130896810,87986221,87986221,87986221,87986221,65129458,103358207,100432974,148969137,167105505],[4131887,4131887,4131887,4131887,4131887,3824787,3824787,4051449,3794640,3794640,5097225,4524205,2974342,2974342,2974342,2974342,4524205,4524205,4524205,4524205,6181045,3819102,3942763,2588208,2286179]⟩,
⟨48940,98940526225,13622257459,0,0,0,0,[81145504,81145504,81145504,81145504,81145504,96268953,96268953,88853641,96268953,96268953,72653662,87986220,121136714,121136714,121136714,121136714,87986220,87986220,87986220,87986220,63260794,103358206,100432974,148606693,167105505],[4921929,4921929,4921929,4921929,4921929,4118791,4118791,4480393,4118791,4118791,5524149,4524205,3236971,3236971,3236971,3236971,4524205,4524205,4524205,4524205,6372891,3819102,3942763,2594244,2286179]⟩,
⟨54848,101487689154,15406805617,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103936882,103936882,102212692,103936882,103936882,81334634,87986220,135610649,135610649,135610649,135610649,87986220,87986220,87986220,87986220,66031967,103358207,100432974,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3794640,3794640,3867527,3794640,3794640,4910680,4524205,2870824,2870824,2870824,2870824,4524205,4524205,4524205,4524205,6094001,3819102,3942763,2585293,2286179]⟩,
⟨50132,98928415685,13261498300,0,0,0,0,[81254640,81254640,81254640,81254640,81254640,96340857,96340858,88920008,96340857,96340857,72696788,87986220,121208619,121208619,121208619,121208619,87986220,87986220,87986220,87986220,63274561,103936882,100995272,148609363,167105505],[4915438,4915438,4915438,4915438,4915438,4115751,4115751,4477041,4115751,4115751,5520716,4524205,3234958,3234958,3234958,3234958,4524205,4524205,4524205,4524205,6371477,3794640,3918992,2594200,2286179]⟩,
⟨45067,99069542297,12892570579,0,0,0,0,[96335274,96335274,96335274,96335274,96335274,103571885,103571885,98090664,103936882,103936882,78656059,87986220,131144615,131144615,131144615,131144615,87986220,87986220,87986220,87986220,65176902,103358207,100432974,148978339,167105505],[4115987,4115987,4115987,4115987,4115987,3810069,3810069,4041781,3794640,3794640,5086944,4524205,2968900,2968900,2968900,2968900,4524205,4524205,4524205,4524205,6176174,3819102,3942763,2588055,2286179]⟩]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 97496312594074670 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 ![5000000000000,1490000000000,0,0] 97496312594074670 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 97496312594074670 ≤ 99904516685880965 := by decide +kernel
end p_31_31_27_0_0_v

namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145800065131,0,0,0],
![0,0,0,0],
![68594186105,21610839571,0,867395812],
![0,0,0,0],
![0,0,0,0],
![570619178338,51148451743,0,0],
![0,0,4046518294,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,418086910744,63543660575,278121112],
![3492077870855,0,0,1636364226],
![41663864952020,0,0,0],
![0,908281801652,61435337955,0],
![20482783813183,2636475511,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749769899975,100206354116,17639638016,613154430]
  | some i => match i.val with
    | 1 => ![440666000433,126534382546,17645734780,407046737]
    | 3 => ![440666000433,126534382546,17645734780,407046737]
    | 4 => ![440666000433,126534382546,17645734780,407046737]
    | 5 => ![757384725948,91543351749,17615714338,608063456]
    | 7 => ![887655922032,92933498207,19559522179,528183436]
    | 9 => ![720874233738,92737461216,17639967463,635016613]
    | 10 => ![829017143498,98667472734,19073886431,560428356]
    | 12 => ![679112509206,91543351749,19124743262,668376168]
    | 13 => ![1032631654433,91543351749,17615714338,561615968]
    | 15 => ![835687831399,91543351749,17615714338,561615968]
    | 16 => ![655602214935,92512207259,17615714338,688922927]
    | 17 => ![835597411344,91543351749,17640497146,561615968]
    | 18 => ![672771256606,91543351749,19896817219,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126476681310,17636721169,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,65889449,65889449,51418412,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6106937,6106937,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,126476681310,17636721169,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,65889449,65889449,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6106937,6106937,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,126476681310,17636721169,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,65889449,65889449,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6106937,6106937,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,91501391156,17072346823,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,96512506,96512506,72923522,103842346,103842346,75212401,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64814475,103358207,100432974,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,4108495,4108495,5502666,3798636,3798636,5325159,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6213383,3819102,3942763,2589226,2286179]⟩,
⟨49888,92890912259,14572821338,0,0,0,0,[109537769,109537769,109537769,109537769,109537769,110433014,110433014,82699230,117762854,117762854,81564847,84875357,159428035,159428035,159428035,159428035,84875357,84875357,84875357,84875357,66842327,105716535,102724558,149301363,167105505],[3599894,3599894,3599894,3599894,3599894,3568766,3568766,4829519,3331437,3331437,4896988,4700092,2414033,2414033,2414033,2414033,4700092,4700092,4700092,4700092,6020445,3732760,3845889,2582676,2286179]⟩,
⟨53272,92694963456,17630999457,0,0,0,0,[88956738,88956738,88956738,88956738,88956738,92611081,92611081,70183738,99940922,99940922,73432036,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64246140,103358207,100432974,148797809,167105505],[4475185,4475185,4475185,4475185,4475185,4290609,4290609,5720770,3963563,3963563,5462185,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6271730,3819102,3942763,2591061,2286179]⟩,
⟨58946,98622307371,19064259725,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,104166983,104166983,78298896,111496824,111496824,78705424,83032320,155966114,155966114,155966114,155966114,83032320,83032320,83032320,83032320,65929531,105094734,102120355,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3786639,3786639,5111651,3531776,3531776,5083529,4809709,2471686,2471686,2471686,2471686,4809709,4809709,4809709,4809709,6103299,3754380,3871431,2585624,2286179]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[83803278,83803278,83803278,83803278,83803278,88148495,88148496,67049877,95478336,95478336,71395592,83312175,156453586,156453586,156453586,156453586,83312175,83312175,83312175,83312175,63596058,103949432,102212100,148671720,167105505],[4763855,4763855,4763855,4763855,4763855,4516009,4516009,6001606,4152213,4152213,5624299,4793064,2463568,2463568,2463568,2463568,4793064,4793064,4793064,4793064,6338471,3794203,3867552,2593161,2286179]⟩,
⟨46746,91501391156,12804660674,0,0,0,0,[127427973,127427973,127427973,127427973,127427973,103936882,103936882,93578407,118968840,118968840,88634349,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,69099080,103358207,100432974,149739080,167105505],[3060819,3060819,3060819,3060819,3060819,3794640,3794640,4241750,3297670,3297670,4491469,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5815601,3819102,3942763,2575386,2286179]⟩,
⟨49416,91501391156,14683939510,0,0,0,0,[103124881,103124881,103124881,103124881,103124881,103936882,103936882,78799500,112209679,112209679,79030727,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,66033375,103358207,100432974,149144459,167105505],[3828966,3828966,3828966,3828966,3828966,3794640,3794640,5077022,3506990,3506990,5061027,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6093873,3819102,3942763,2585289,2286179]⟩,
⟨48940,92427107941,14977120219,0,0,0,0,[80902094,80902094,80902094,80902094,80902094,85636245,85636245,65285644,92966086,92966086,70249159,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,63230089,103358207,100432974,148600737,167105505],[4936406,4936406,4936406,4936406,4936406,4654838,4654838,6165010,4272678,4272678,5715562,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6376043,3819102,3942763,2594343,2286179]⟩,
⟨54848,91501391156,17631535400,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103936882,103936882,78792714,112200015,112200015,79026316,77885203,146297880,146297880,146297880,146297880,77885202,77885203,77885203,77885203,66031967,103358206,100432974,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3794640,3794640,5077491,3507326,3507326,5061332,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6094001,3819102,3942763,2585293,2286179]⟩,
⟨50132,91501391156,14881394813,0,0,0,0,[83020754,83020754,83020754,83020754,83020754,87470877,87470877,66574018,94800718,94800718,71086370,86088172,155775968,155775968,155775968,155775968,86088172,86088172,86088172,86088172,63497347,103949432,103122155,148652574,167105505],[4810396,4810396,4810396,4810396,4810396,4550234,4550234,6044799,4180859,4180859,5648915,4627959,2474852,2474852,2474852,2474852,4627959,4627959,4627959,4627959,6348605,3794203,3829081,2593480,2286179]⟩,
⟨51867,100160496489,17630649295,0,0,0,0,[92522487,92522487,92522487,92522487,92522487,95698805,95698805,72352099,103028646,103028646,74841080,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64695940,103358207,100432974,148885052,167105505],[4295084,4295084,4295084,4295084,4295084,4142893,4142893,5548155,3833034,3833034,5350846,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6225552,3819102,3942763,2589609,2286179]⟩]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 97105678955053959 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 ![5000000000000,1490000000000,0,0] 97105678955053959 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 97105678955053959 ≤ 99542511700699239 := by decide +kernel
end p_31_31_30_0_0_v

namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136698945402,0,0,0],
![0,0,0,0],
![77695305835,22931174423,0,146751476],
![0,0,0,0],
![0,0,0,0],
![570619178338,37501004850,0,720398862],
![0,13600306360,4045261289,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,418618420613,0,266531026],
![3492077870855,0,63543660575,1454912672],
![41663864952020,0,0,193041640],
![0,722312399972,61435337955,0],
![20482783813182,188612445841,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761504965830,90399099523,17616971343,611393622]
  | some i => match i.val with
    | 1 => ![440666000433,126528812748,17646991783,407046737]
    | 3 => ![440666000433,126528812748,17646991783,407046737]
    | 4 => ![440666000433,126528812748,17646991783,407046737]
    | 5 => ![757384725948,90270157430,17616971343,617003274]
    | 7 => ![933323937020,93769687885,18558357423,522083372]
    | 9 => ![729975525676,92731498567,17641224467,635016613]
    | 10 => ![829017143498,96865398720,19472700987,566257590]
    | 12 => ![688213803404,89777329696,19321398678,668376168]
    | 13 => ![1039102484543,91537709348,17616971343,561861443]
    | 15 => ![840821239592,91537709348,17616971343,561861443]
    | 16 => ![664703506872,90658212315,17616971343,688922985]
    | 17 => ![835597411344,91537709348,17641754150,561861443]
    | 18 => ![681872550805,89732078911,20047555674,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358206,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,103358207,100432974,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,95083650,95083650,72923522,103842346,103842346,75212401,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64814475,103358207,100432974,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,4168898,4168898,5502666,3798636,3798636,5325159,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6213383,3819102,3942763,2589226,2286179]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,114340515,114340515,86126241,122642883,122642883,83791786,81269961,152655738,152655738,152655738,152655738,81269961,81269961,81269961,81269961,67553218,104500152,101542600,149439246,167105505],[3403943,3403943,3403943,3403943,3403943,3432900,3432900,4625695,3194799,3194799,4764539,4914526,2526814,2526814,2526814,2526814,4914526,4914526,4914526,4914526,5955918,3775054,3895855,2580379,2286179]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828,90079828,90079828,90079828,90079828,92611081,92611081,70866698,100913450,100913450,73875837,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64387811,103358207,100432974,148825288,167105505],[4418459,4418459,4418459,4418459,4418459,4290609,4290609,5666402,3922451,3922451,5426856,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6257186,3819102,3942763,2590604,2286179]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103194455,103194455,78298896,111496824,111496824,78705424,84461740,158651106,158651106,158651106,158651106,84461740,84461740,84461740,84461740,65929531,105576990,102588962,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3826025,3826025,5111651,3531776,3531776,5083529,4724693,2426972,2426972,2426972,2426972,4724693,4724693,4724693,4724693,6103299,3737612,3851621,2585624,2286179]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367,84926367,84926367,84926367,84926367,88148495,88148496,67732837,96450864,96450864,71839393,84014733,157426114,157426114,157426114,157426114,84014733,84014733,84014733,84014733,63737730,104023342,102442419,148699199,167105505],[4697058,4697058,4697058,4697058,4697058,4516009,4516009,5939614,4111101,4111101,5588970,4751279,2447372,2447372,2447372,2447372,4751279,4751279,4751279,4751279,6323926,3791633,3857816,2592704,2286179]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474,128226474,128226474,128226474,128226474,103897647,103897647,94063983,118977329,118977329,88949885,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69199807,103358207,100432974,149758617,167105505],[3038462,3038462,3038462,3038462,3038462,3796298,3796298,4217225,3297433,3297433,4475531,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5806458,3819102,3942763,2575061,2286179]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322,103758322,103758322,103758322,103758322,103897647,103897647,79184701,112758201,112758201,79281038,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66113280,103358207,100432974,149159958,167105505],[3802188,3802188,3802188,3802188,3802188,3796298,3796298,5050375,3487918,3487918,5043711,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6086620,3819102,3942763,2585030,2286179]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184,82025184,82025184,82025184,82025184,85636245,85636245,65968603,93938614,93938614,70692960,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,63371761,103358207,100432974,148628216,167105505],[4869609,4869609,4869609,4869609,4869609,4654838,4654838,6099753,4223557,4223557,5680233,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6361498,3819102,3942763,2593886,2286179]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103897647,103897647,78792714,112200015,112200015,79026316,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66031967,103358207,100432974,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3796298,3796298,5077491,3507326,3507326,5061332,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6094001,3819102,3942763,2585293,2286179]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844,84143844,84143844,84143844,84143844,87470877,87470877,67256978,95773246,95773246,71530171,86625631,156748496,156748496,156748496,156748496,86625631,86625631,86625631,86625631,63639019,103936882,103298351,148680053,167105505],[4743600,4743600,4743600,4743600,4743600,4550234,4550234,5982808,4139746,4139746,5613586,4595993,2458657,2458657,2458657,2458657,4595993,4595993,4595993,4595993,6334060,3794640,3821633,2593022,2286179]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601,93970601,93970601,93970601,93970601,95980257,95980257,73232709,104282625,104282625,75413317,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64878612,103358206,100432974,148920483,167105505],[4221941,4221941,4221941,4221941,4221941,4130995,4130995,5478053,3782618,3782618,5311261,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6206798,3819102,3942763,2589018,2286179]⟩]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 95868119347992788 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 ![5000000000000,1490000000000,0,0] 95868119347992788 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 95868119347992788 ≤ 98276352233800311 := by decide +kernel
end p_31_31_31_0_0_v

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136698945402,0,0,0],
![0,0,0,0],
![77695305835,22931174423,0,146751476],
![0,0,0,0],
![0,0,0,0],
![1116682374505,18247405876,5793767687,0],
![1435055267,57439715861,0,609659018],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,260445007991,71774743570,1486273460],
![4094530840596,139760745878,0,0],
![42889165728390,0,0,169814685],
![0,700300476790,33469565977,0],
![21291083901552,201814749733,28010357349,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750785701975,91081879006,17616971317,618559898]
  | some i => match i.val with
    | 1 => ![440665989387,126528812748,17646991783,407046737]
    | 3 => ![440665989387,126528812748,17646991783,407046737]
    | 4 => ![440665989387,126528812748,17646991783,407046737]
    | 5 => ![757384709965,91081879006,17616971317,614148254]
    | 7 => ![933323921038,93769687885,18558357397,529143175]
    | 9 => ![729975509692,92731498567,17641224467,635016613]
    | 10 => ![829017132452,96865398720,19472700987,566257590]
    | 12 => ![688213792359,89777329696,19321415044,668376168]
    | 13 => ![1039102468560,91537709348,17616971317,561861689]
    | 15 => ![840821223609,91537709348,17616971317,561861689]
    | 16 => ![664703490889,91081879006,17616971317,688922985]
    | 17 => ![835597395360,91537709348,17641754150,561861689]
    | 18 => ![681872539760,89732078911,20485646627,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,64916922,64916922,51418412,73219290,73219290,87865806,80448155,158106798,158106798,158106798,158106798,80448155,80448155,80448155,80448155,64411047,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,95539978,95539978,72923522,103842346,103842346,101840245,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,68872021,115463910,112196064,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,4149607,4149607,5502666,3798636,3798636,3883272,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5836211,3395806,3507463,2484220,2186703]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,114340515,114340515,86126241,122642883,122642883,110419630,87556723,164464656,164464656,164464656,164464656,87556723,87556723,87556723,87556723,71610764,116605856,113305690,155744673,174072210],[3403943,3403943,3403943,3403943,3403943,3432900,3432900,4625695,3194799,3194799,3569231,4545898,2330157,2330157,2330157,2330157,4545898,4545898,4545898,4545898,5607170,3363833,3468881,2475373,2186703]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828,90079828,90079828,90079828,90079828,92611081,92611081,70866698,100913450,100913450,100503681,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,68445357,115463910,112196064,155130715,174072210],[4418459,4418459,4418459,4418459,4418459,4290609,4290609,5666402,3922451,3922451,3939774,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5874939,3395806,3507463,2485598,2186703]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103194455,103194455,78298896,111496824,111496824,105333268,90748502,170460023,170460023,170460023,170460023,90748502,90748502,90748502,90748502,69987077,117682694,114352051,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3826025,3826025,5111651,3531776,3531776,3746087,4384686,2230331,2230331,2230331,2230331,4384686,4384686,4384686,4384686,5736426,3333682,3432499,2480618,2186703]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367,84926367,84926367,84926367,84926367,88148495,88148496,67732837,96450864,96450864,98467237,90154611,169620376,169620376,169620376,169620376,90154611,90154611,90154611,90154611,67795276,115508895,114205509,155004626,174072210],[4697058,4697058,4697058,4697058,4697058,4516009,4516009,5939614,4111101,4111101,4025861,4414682,2244298,2244298,2244298,2244298,4414682,4414682,4414682,4414682,5933947,3394547,3437594,2487698,2186703]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474,128226474,128226474,128226474,128226474,103897647,103897647,94063983,118977329,118977329,115577729,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,73257353,115463910,112196064,156064044,174072210],[3038462,3038462,3038462,3038462,3038462,3796298,3796298,4217225,3297433,3297433,3392620,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5476091,3395806,3507463,2470055,2186703]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322,103758322,103758322,103758322,103758322,103897647,103897647,79184701,112758201,112758201,105908882,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70170826,115463910,112196064,155465385,174072210],[3802188,3802188,3802188,3802188,3802188,3796298,3796298,5050375,3487918,3487918,3726072,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5721798,3395806,3507463,2480025,2186703]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184,82025184,82025184,82025184,82025184,85636245,85636245,65968603,93938614,93938614,97320804,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,67429307,115463910,112196064,154933643,174072210],[4869609,4869609,4869609,4869609,4869609,4654838,4654838,6099753,4223557,4223557,4074325,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5967165,3395806,3507463,2488880,2186703]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103897647,103897647,78792714,112200015,112200015,105654161,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70089513,115463910,112196064,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3796298,3796298,5077491,3507326,3507326,3734929,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5728271,3395806,3507463,2480287,2186703]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844,84143844,84143844,84143844,84143844,87470877,87470877,67256978,95773246,95773246,98158015,89871493,177483263,177483263,177483263,177483263,89871493,89871493,89871493,89871493,67696565,115463910,115577806,154985480,174072210],[4743600,4743600,4743600,4743600,4743600,4550234,4550234,5982808,4139746,4139746,4038933,4428982,2145503,2145503,2145503,2145503,4428982,4428982,4428982,4428982,5942907,3395806,3392617,2488017,2186703]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855,92647855,92647855,92647855,92647855,94834838,94834838,72428336,103137207,103137207,101518464,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,68769300,115463910,112196064,155193546,174072210],[4288752,4288752,4288752,4288752,4288752,4179416,4179416,5542086,3828445,3828445,3896875,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5845535,3395806,3507463,2484552,2186703]⟩]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 100152156939271999 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 ![5000000000000,1490000000000,0,0] 100152156939271999 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 100152156939271999 ≤ 102541966371003663 := by decide +kernel
end p_31_31_7_0_0_v

namespace p_31_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663917290921,15842355190,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1127273181316,14515056040,4439197228,0],
![3266980983,79072035353,7601949081,545535970],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,426637905230,0,466450296],
![6102981255730,0,76072567970,1000947680],
![0,0,0,159090973],
![42451190241639,642102092132,53098350585,0],
![21975521608557,215952975705,3949794323,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206202126,101904619421,17317647942,537251348]
  | some i => match i.val with
    | 1 => ![440665755581,130387508713,16776153206,407709847]
    | 3 => ![440665755581,130387508713,16776153206,407709847]
    | 4 => ![440665755581,130387508713,16776153206,407709847]
    | 5 => ![1072235574714,96557652349,16746132213,524989126]
    | 7 => ![1123253362615,97535017972,17878259108,500723182]
    | 9 => ![1015723702584,96568117948,16832415582,556445324]
    | 10 => ![1173517173687,99529247241,18883168283,477710805]
    | 12 => ![1012941878247,96557652349,19799972931,557993848]
    | 13 => ![1378508174474,96557652349,16746132213,514482909]
    | 15 => ![1109179288288,96557652349,16746132213,514482909]
    | 16 => ![1134984774612,96984569308,17240788633,500639018]
    | 17 => ![1198454354072,96557652349,16746132213,514482909]
    | 18 => ![1178227089618,97776234442,18947056689,475555219]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016966,166649050,166649050,146945236,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2621913,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,113095931,113095932,122176627,113095932,113095932,139630090,103503337,193518430,193518430,170456466,193518430,103503337,103503337,103503337,103503337,73191624,127199363,123599381,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3476175,3476175,3207854,3476175,3476175,2782556,3812967,1951827,1951827,2230374,1951827,3812967,3812967,3812967,3812967,5481324,3067220,3168018,2391303,2116346]⟩,
⟨49888,97490362040,13576359108,0,0,0,0,[107956497,107956497,107956497,107956497,107956497,120744146,120744146,130438931,120744146,120744146,142117879,107575048,196966348,196966348,196966348,196966348,107575048,107575048,107575048,107575048,73985785,128573071,124934210,160946973,179897305],[3654875,3654875,3654875,3654875,3654875,3247963,3247963,2984397,3247963,3247963,2727923,3668139,1910183,1910183,1910183,1910183,3668139,3668139,3668139,3668139,5418104,3028757,3130643,2388738,2116346]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749,97621749,97621749,97621749,97621749,113514862,113514862,122629194,113514862,113514862,136874373,103606016,189699182,189699182,189699182,189699182,103606016,103606016,103606016,103606016,72311933,127214072,123672496,160622315,179897305],[4061603,4061603,4061603,4061603,4061603,3461608,3461608,3195183,3461608,3461608,2843072,3808627,1997957,1997957,1997957,1997957,3808627,3808627,3808627,3808627,5551353,3066809,3165971,2394145,2116346]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,124178987,124178987,137574121,124178987,124178987,144568900,109430329,200363306,200363306,200363306,200363306,109430329,109430329,109430329,109430329,74768209,129759383,126086947,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3151789,3151789,2827706,3151789,3151789,2674098,3603630,1869154,1869154,1869154,1869154,3603630,3603630,3603630,3603630,5355886,2999320,3098367,2386211,2116346]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388,97354388,97354388,97354388,97354388,113095932,113095932,125833654,113095932,113095932,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,72268631,127199363,127199363,160613916,179897305],[4072906,4072906,4072906,4072906,4072906,3476175,3476175,3105460,3476175,3476175,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5554800,3067220,3067220,2394285,2116346]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,154564950,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77959187,127199363,123599381,161717649,179897305],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,2495020,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135150,3067220,3168018,2375904,2116346]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,113095932,113095932,122176627,113095932,113095932,141431582,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73766703,127199363,123599381,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3476175,3476175,3207854,3476175,3476175,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3067220,3168018,2389446,2116346]⟩,
⟨48940,96940160995,14038355464,0,0,0,0,[109084021,109084021,109084021,109084021,109084021,116436700,116436700,125785632,116436700,116436700,142689947,105281875,197759197,197759197,197759197,197759197,105281875,105281875,105281875,105281875,74168403,127799403,124182439,160982393,179897305],[3615671,3615671,3615671,3615671,3615671,3368569,3368569,3106804,3368569,3368569,2715360,3747873,1900607,1900607,1900607,1900607,3747873,3747873,3747873,3747873,5403566,3050420,3151693,2388148,2116346]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,145784934,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75156396,127199362,123599381,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3067220,3168018,2384957,2116346]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040,113240040,113240040,113240040,113240040,124497299,124497299,138236865,124497299,124497299,144798572,109604178,200681618,200681618,200681618,200681618,109604178,109604178,109604178,109604178,74841526,128912106,126194018,161112952,179897305],[3471164,3471164,3471164,3471164,3471164,3142877,3142877,2813152,3142877,3142877,2669054,3597585,1865309,1865309,1865309,1865309,3597585,3597585,3597585,3597585,5350815,3019265,3095370,2385974,2116346]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,115845291,115845292,126171847,115845292,115845292,138555856,104878802,192029611,192029611,192029611,192029611,104878802,104878802,104878802,104878802,72848703,127863616,124244835,160726426,179897305],[3921503,3921503,3921503,3921503,3921503,3385128,3385128,3095990,3385128,3385128,2806146,3761889,1969810,1969810,1969810,1969810,3761889,3761889,3761889,3761889,5508622,3048622,3149946,2392411,2116346]⟩]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 110452087841709250 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 ![5000000000000,1490000000000,0,0] 110452087841709250 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 110452087841709250 ≤ 112842705397543165 := by decide +kernel
end p_31_3_0_0_0_v

namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,16953305015,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1247134379991,14515056040,4439197228,0],
![3299089074,79072034361,7601949081,545535970],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,426637905230,0,444085430],
![6102981255730,0,76072567970,1032595686],
![0,0,0,149807834],
![42451190241639,641942898456,53098350585,0],
![21975489500466,216112169381,3949794323,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033932248219,95446702525,16746132213,547676859]
  | some i => match i.val with
    | 1 => ![440665755579,130387508713,16776153206,407709847]
    | 3 => ![440665755579,130387508713,16776153206,407709847]
    | 4 => ![440665755579,130387508713,16776153206,407709847]
    | 5 => ![1119084755660,95446702525,16746132213,518062464]
    | 7 => ![1207745771349,96544552475,18017860756,490451929]
    | 9 => ![1135584925307,96568117948,16832415582,512747120]
    | 10 => ![1173517173685,99854837055,18811112444,500038057]
    | 12 => ![1045540461030,95446702525,19764159349,543639675]
    | 13 => ![1378508174472,95446702525,16746132213,514482909]
    | 15 => ![1109179288286,95446702525,16746132213,521506827]
    | 16 => ![1157016465662,95685329300,17022622292,506744821]
    | 17 => ![1198454354070,95446702525,16770915573,514482909]
    | 18 => ![1207368001410,95898113415,18741768693,490561398]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199363,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841801,64841801,64841801,64841801,64841801,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,146945236,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2621913,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,141914604,103503336,194418429,194418429,170456466,194418429,103503336,103503336,103503336,103503336,73920895,127199362,123599381,160934387,179897305],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,2732387,3812967,1940957,1940957,2230374,1940957,3812967,3812967,3812967,3812967,5423269,3067220,3168018,2388948,2116346]⟩,
⟨49888,96500342102,13790845084,0,0,0,0,[116077121,116077121,116077121,116077121,116077121,118391711,118391711,131457463,118391711,118391711,146238012,108076986,202676590,202676590,202676590,202676590,108076986,108076986,108076986,108076986,75301030,128742414,125098761,161202076,179897305],[3378637,3378637,3378637,3378637,3378637,3313830,3313830,2962030,3313830,3313830,2637444,3650686,1841213,1841213,1841213,1841213,3650686,3650686,3650686,3650686,5319029,3024016,3126036,2384490,2116346]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,142719201,103726365,194837360,194837360,194837360,194837360,103726365,103726365,103726365,103726365,74177742,127274607,123672496,160984205,179897305],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,2714718,3803539,1935897,1935897,1935897,1935897,3803539,3803539,3803539,3803539,5402823,3065114,3165971,2388118,2116346]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,144568900,109430329,200363306,200363306,200363306,200363306,109430329,109430329,109430329,109430329,74768209,129671976,126002014,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,2674098,3603630,1869154,1869154,1869154,1869154,3603630,3603630,3603630,3603630,5355886,3001239,3100746,2386211,2116346]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,138328340,104706585,191714287,191714287,191714287,191714287,104706585,104706585,104706585,104706585,72776074,127199362,127157149,160712339,179897305],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,2811143,3767877,1973618,1973618,1973618,1973618,3767877,3767877,3767877,3767877,5514404,3067220,3068402,2392646,2116346]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095931,113095931,122176627,113095931,113095931,154564950,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77959187,127199362,123599381,161717649,179897305],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,2495020,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135150,3067220,3168018,2375904,2116346]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,141431582,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,73766703,127199362,123599381,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3067220,3168018,2389446,2116346]⟩,
⟨48940,95641505447,14308490125,0,0,0,0,[111201476,111201476,111201476,111201476,111201476,114963266,114963266,124193893,114963266,114963266,143764273,104497457,196285764,196285764,196285764,196285764,104497457,104497457,104497457,104497457,74511354,127534758,123925283,161048912,179897305],[3542046,3542046,3542046,3542046,3542046,3411246,3411246,3151372,3411246,3411246,2691768,3775148,1918403,1918403,1918403,1918403,3775148,3775148,3775148,3775148,5376265,3057830,3158893,2387041,2116346]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,145784934,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75156396,127199362,123599381,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3067220,3168018,2384957,2116346]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796,116040796,116040796,116040796,116040796,118366168,118366168,131429101,118366168,118366168,146219582,110679800,202651047,202651047,202651047,202651047,110679800,110679800,110679800,110679800,75295147,127833830,125952042,161200935,179897305],[3379654,3379654,3379654,3379654,3379654,3314545,3314545,2962652,3314545,3314545,2637848,3560185,1841522,1841522,1841522,1841522,3560185,3560185,3560185,3560185,5319436,3049456,3102145,2384509,2116346]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788,99371788,99371788,99371788,99371788,106644891,106644891,118414260,106644891,106644891,137762284,103503336,190929770,190929770,190929770,190929770,103503336,103503336,103503336,103503336,72595376,127199362,123599381,160677291,179897305],[3987623,3987623,3987623,3987623,3987623,3700481,3700481,3313198,3700481,3700481,2823574,3812967,1983094,1983094,1983094,1983094,3812967,3812967,3812967,3812967,5528789,3067220,3168018,2393229,2116346]⟩]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 109660867223902327 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 ![5000000000000,1490000000000,0,0] 109660867223902327 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 109660867223902327 ≤ 112022855983449994 := by decide +kernel
end p_31_3_1_0_0_v

namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849330201877,20206881753,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1267184014697,93801542965,3203425857,535376751],
![3240684421,8715547,8646319738,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1716997233517,230222293361,76072567970,1467397975],
![6102981255730,196415611870,0,0],
![0,0,0,159090973],
![42451190241639,858055067835,28104105229,0],
![21975547905118,0,28944039679,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![782006920950,92031968009,16937532927,562938621]
  | some i => match i.val with
    | 1 => ![440665755581,129539409907,16967553919,407046737]
    | 3 => ![440665755581,129539409907,16967553919,407046737]
    | 4 => ![440665755581,129539409907,16967553919,407046737]
    | 5 => ![757384844359,92080468081,16961902773,581930158]
    | 7 => ![935225076177,93193360855,18354736327,484969264]
    | 9 => ![778797505801,95954441003,16961786602,565232347]
    | 10 => ![829017069469,100409127925,18688443082,529341519]
    | 12 => ![700620739898,91984631433,18568221074,631028248]
    | 13 => ![1033328305358,92143807859,16937532927,524642129]
    | 15 => ![835597529756,92143807859,16937532927,524642129]
    | 16 => ![687617988302,91969957676,16937532927,644102423]
    | 17 => ![835597529756,94587548946,16962316285,524642129]
    | 18 => ![687618090683,91969957676,17425356173,644102423]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,126166336,95500648,174858522,174858522,174858522,174858522,95500648,95500648,95500648,95500648,67002779,127199362,123599381,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,3096145,4151270,2177205,2177205,2177205,2177205,4151270,4151270,4151270,4151270,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,126166336,95500648,174858522,174858522,174858522,174858522,95500648,95500648,95500648,95500648,67002779,127199362,123599381,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,3096145,4151270,2177205,2177205,2177205,2177205,4151270,4151270,4151270,4151270,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,126166336,95500648,174858522,174858522,174858522,174858522,95500648,95500648,95500648,95500648,67002779,127199363,123599381,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,3096145,4151270,2177205,2177205,2177205,2177205,4151270,4151270,4151270,4151270,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586317,120569943,108586317,108586317,140140775,103503337,194226208,194226208,194226208,194226208,103503337,103503337,103503337,103503337,71463753,127199363,123599381,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3252840,3632976,3632976,2771341,3812967,1943279,1943279,1943279,1943279,3812967,3812967,3812967,3812967,5618873,3067220,3168018,2396885,2116346]⟩,
⟨49888,93150658009,14516547905,0,0,0,0,[115407864,115407864,115407864,115407864,115407864,120605262,120605262,133915303,120605262,120605262,148812851,108600042,203991969,203991969,202924354,203991969,108600042,108600042,108600042,108600042,74232086,128918882,125270234,160994745,179897305],[3397376,3397376,3397376,3397376,3397376,3251852,3251852,2908055,3251852,3251852,2590811,3632499,1829429,1829429,1838221,1829429,3632499,3632499,3632499,3632499,5398496,3019075,3121235,2387943,2116346]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538,96104538,96104538,96104538,96104538,110033461,110033461,122176794,110033461,110033461,141184939,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,71797074,127199363,123599381,160522453,179897305],[4125741,4125741,4125741,4125741,4125741,3582658,3582658,3207850,3582658,3582658,2748411,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5592339,3067220,3168018,2395808,2116346]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,113427425,113427425,125945317,113427425,113427425,143633798,108722511,199067315,199067315,199067315,199067315,108722511,108722511,108722511,108722511,72578809,129290994,125631815,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3464648,3464648,3102333,3464648,3464648,2694633,3628241,1884807,1884807,1884807,1884807,3628241,3628241,3628241,3628241,5530108,3009606,3111111,2393283,2116346]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401,86457401,86457401,86457401,86457401,104750039,104750039,116310292,104750039,104750039,137372771,103983274,190389930,190389930,190389930,190389930,103983274,103983274,103983274,103983274,70580140,127219987,125521872,160286418,179897305],[4605999,4605999,4605999,4605999,4605999,3766366,3766366,3372108,3766366,3766366,2832127,3793027,1989614,1989614,1989614,1989614,3793027,3793027,3793027,3793027,5689214,3066643,3114189,2399739,2116346]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084,123573084,123573084,123573084,123573084,111121767,111121767,123573084,111121767,111121767,146945236,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75759205,127199363,123599381,161290943,179897305],[3168754,3168754,3168754,3168754,3168754,3544817,3544817,3168754,3544817,3544817,2621913,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5287334,3067220,3168018,2383010,2116346]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,111121767,111121767,123573084,111121767,111121767,143954691,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72681245,127199362,123599381,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3544817,3544817,3168754,3544817,3544817,2687586,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5521953,3067220,3168018,2392952,2116346]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869,84852869,84852869,84852869,84852869,103871289,103871289,115334562,103871289,103871289,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70377737,127199362,123599381,160247160,179897305],[4701430,4701430,4701430,4701430,4701430,3797412,3797412,3399428,3797412,3797412,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5705327,3067220,3168018,2400392,2116346]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,113872162,113872162,123573084,113872162,113872162,143954691,103503336,194418429,194418429,194418429,194418429,103503337,103503336,103503336,103503336,72681245,127199362,123599381,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3449185,3449185,3168754,3449185,3449185,2687586,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5521953,3067220,3168018,2392952,2116346]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869,84852869,84852869,84852869,84852869,103871289,103871289,115334562,103871289,103871289,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70377737,127199362,124174385,160247160,179897305],[4701430,4701430,4701430,4701430,4701430,3797412,3797412,3399428,3797412,3797412,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5705327,3067220,3151918,2400392,2116346]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582,96500582,96500582,96500582,96500582,106644891,106644891,122417631,106644891,106644891,141341439,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,71847033,127199362,123599381,160532143,179897305],[4108999,4108999,4108999,4108999,4108999,3700481,3700481,3201106,3700481,3700481,2744974,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5588361,3067220,3168018,2395646,2116346]⟩]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 107257518313377651 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 ![5000000000000,1490000000000,0,0] 107257518313377651 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 107257518313377651 ≤ 109619766423114033 := by decide +kernel
end p_31_3_3_0_0_v

namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383177649430,7667197651,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![646579692210,14170830127,1765400559,0],
![1694775631,61216539432,8221608672,619693845],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,253688841399,0,438679533],
![5635389865472,185574284917,71185798731,1144054300],
![0,0,0,159090973],
![43085276824602,647082871787,35419003897,0],
![21977093813908,216486084143,28017922703,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627694835,119627098670,18407587822,473493294]
  | some i => match i.val with
    | 1 => ![440665796022,127941038018,17328277830,406539117]
    | 3 => ![415912069843,128818031205,17328277830,431079839]
    | 4 => ![415912069843,128818031205,17328277830,431079839]
    | 5 => ![1398256506479,104784706007,17298256838,503792721]
    | 7 => ![1406162796367,104784706007,17298256838,503792721]
    | 9 => ![1296463396778,104784706007,17604201866,521414559]
    | 10 => ![1530204539011,105212721302,17625366345,495383237]
    | 12 => ![1354769891949,105593363198,19622615368,498931343]
    | 13 => ![1822495813520,104784706007,17298256838,503792721]
    | 15 => ![1461831079190,104784706007,17298256838,503792721]
    | 16 => ![1604041291181,106531531368,19120471158,452785146]
    | 17 => ![1578271906637,104784706007,17298256838,503792721]
    | 18 => ![1682376465093,108775124153,23730943346,411933687]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87575074,87575074,97239891,87575074,87575074,94717737,86721645,131272764,131272764,131272764,131272764,86721645,86721645,86721645,86721645,64796372,119449474,116068829,159667295,179897305],[5498297,5498297,5498297,5498297,5498297,4544971,4544971,4077746,4544971,4544971,4184366,4590283,2966086,2966086,2966086,2966086,4590283,4590283,4590283,4590283,6215241,3284213,3378869,2410049,2116346]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449475,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204921,115173299,115173299,118397947,98102845,164092029,164092029,164092029,164092029,98102845,98102845,98102845,98102845,72355659,119449474,116068829,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,3313655,4041266,2336363,2336363,2336363,2336363,4041266,4041266,4041266,4041266,5547872,3284213,3378869,2385632,2116346]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,115173299,115173299,126204920,115173299,115173299,118783487,98102844,164626363,164626363,164626363,164626363,98102844,98102844,98102844,98102844,72478733,119449474,116068829,161157356,179897305],[3498899,3498899,3498899,3498899,3498899,3403943,3403943,3095064,3403943,3403943,3302860,4041266,2327464,2327464,2327464,2327464,4041266,4041266,4041266,4041266,5538074,3284213,3378869,2385235,2116346]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363,103670363,103670363,103670363,103670363,113514862,113514862,126042404,113514862,113514862,113434172,98102844,157212552,157212552,157212552,157212552,98102845,98102845,98102845,98102845,70771104,119449474,116429451,160826147,179897305],[3805906,3805906,3805906,3805906,3805906,3461608,3461608,3099615,3461608,3461608,3464414,4041266,2450929,2450929,2450929,2450929,4041266,4041266,4041266,4041266,5674012,3284213,3368772,2390750,2116346]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,128397215,118593941,118593941,124832175,99183220,173009460,173009460,173009460,173009460,99183220,99183220,99183220,99183220,74409618,119813970,116423009,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3033681,3308167,3308167,3133500,3995594,2199539,2199539,2199539,2199539,3995594,3995594,3995594,3995594,5384364,3274007,3368952,2378998,2116346]⟩,
⟨51784,105545082237,12336059490,0,0,0,0,[108332791,108332791,108332791,108332791,108332791,117455386,117455386,130417805,117455386,117455386,116277393,106461229,161153076,161153076,161153076,161153076,106461229,106461229,106461229,106461229,71678728,120586060,118808960,161002188,179897305],[3641791,3641791,3641791,3641791,3641791,3340046,3340046,2984861,3340046,3340046,3373029,3706867,2385306,2385306,2385306,2385306,3706867,3706867,3706867,3706867,5601760,3252389,3302147,2387819,2116346]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,139085259,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102845,98102845,78959542,119449474,116068829,162414366,179897305],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2794521,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,5065951,3284213,3378869,2364301,2116346]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204921,115173299,115173299,121498049,98102845,168388574,168388574,168388574,168388574,98102845,98102845,98102845,98102845,73345286,119449474,116068829,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,3226854,4041266,2264811,2264811,2264811,2264811,4041266,4041266,4041266,4041266,5469091,3284213,3378869,2382436,2116346]⟩,
⟨48940,106482828373,12053375520,0,0,0,0,[128265533,128265533,128265533,128265533,128265533,129133696,129133696,139502095,129133696,129133696,128432689,104655768,177999545,177999545,177999545,177999545,104655768,104655768,104655768,104655768,75558988,121660291,118217075,161754799,179897305],[3037368,3037368,3037368,3037368,3037368,3013060,3013060,2785367,3013060,3013060,3032688,3769644,2139267,2139267,2139267,2139267,3769644,3769644,3769644,3769644,5301184,3222311,3318719,2375285,2116346]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,127176096,98102844,176257986,176257986,176257986,176257986,98102844,98102844,98102844,98102844,75157854,119449474,116068829,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3067872,4041266,2160302,2160302,2160302,2160302,4041266,4041266,4041266,4041266,5328933,3284213,3378869,2376581,2116346]⟩,
⟨50132,108725411882,11124691033,0,0,0,0,[134529518,134529518,134529518,134529518,134529518,139595961,139595961,155001821,139595961,139595961,132252566,118776815,183293650,183293650,183293650,183293650,118776815,118776815,118776815,118776815,76778384,125058093,123651507,161991311,179897305],[2894566,2894566,2894566,2894566,2894566,2783305,2783305,2487744,2783305,2783305,2944569,3303047,2075324,2075324,2075324,2075324,3303047,3303047,3303047,3303047,5216833,3127175,3166558,2371347,2116346]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,124136475,124136475,134103638,124136475,124136475,121098024,101995378,167834165,167834165,167834165,167834165,101995378,101995378,101995378,101995378,73217589,120762732,117344919,161300664,179897305],[3374136,3374136,3374136,3374136,3374136,3152980,3152980,2903919,3152980,3152980,3238054,3876714,2274044,2274044,2274044,2274044,3876714,3876714,3876714,3876714,5479257,3247442,3343139,2382848,2116346]⟩]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 113140291418146409 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 ![5000000000000,1490000000000,0,0] 113140291418146409 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 113140291418146409 ≤ 115605147044582957 := by decide +kernel
end p_31_8_0_0_0_v

namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383177649430,7667197651,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72274427566,51974585516,0,110994931],
![0,0,8238502832,589180016],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,460388045617,73074290240,448248823],
![4905576019437,0,0,1209177103],
![44075751071935,0,0,0],
![0,865856820668,35279018786,0],
![21978788589541,0,28017922704,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627694835,119627098670,18407587822,473493573]
  | some i => match i.val with
    | 1 => ![440665796022,127941038018,17328277830,406539117]
    | 3 => ![415912069843,127941038018,17328277830,431079839]
    | 4 => ![415912069843,127941038018,17328277830,431079839]
    | 5 => ![1398256506479,104784706007,17298256838,503792347]
    | 7 => ![1406162796367,104784706007,17298256838,503792347]
    | 9 => ![1296463396778,104784706007,17604201866,528528570]
    | 10 => ![1530204539011,105212721302,17625366345,495383188]
    | 12 => ![1364643133406,105181054658,18370957089,504653967]
    | 13 => ![1822495813520,104784706007,17298256838,503792347]
    | 15 => ![1461831079190,104784706007,17298256838,503792347]
    | 16 => ![1677862807739,105913767508,18389771953,473243821]
    | 17 => ![1578271906637,104784706007,17298256838,503792347]
    | 18 => ![1682376465093,108775124153,21382183902,411933687]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87575074,87575074,97239891,87575074,87575074,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,107646313,116233832,159667295,179897305],[5498297,5498297,5498297,5498297,5498297,4544971,4544971,4077746,4544971,4544971,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3665661,3374249,2410049,2116346]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,116233832,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3374249,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,116233832,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3374249,2411294,2116346]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204920,115173299,115173299,90392926,91816082,125278851,125278851,125278851,125278851,91816082,91816082,91816082,91816082,68298113,113581567,116233832,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3459289,3374249,2385632,2116346]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,115173299,115173299,126204920,115173299,115173299,90778466,91816082,125813185,125813185,125813185,125813185,91816082,91816082,91816082,91816082,68421187,113678200,116233832,161157356,179897305],[3498899,3498899,3498899,3498899,3498899,3403943,3403943,3095064,3403943,3403943,4383172,4330763,3106033,3106033,3106033,3106033,4330763,4330763,4330763,4330763,5877133,3455929,3374249,2385235,2116346]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363,103670363,103670363,103670363,103670363,113514862,113514862,126042404,113514862,113514862,85429151,91816082,118399373,118399373,118399373,118399373,91816083,91816083,91816083,91816083,66713558,112337437,116233832,160826147,179897305],[3805906,3805906,3805906,3805906,3805906,3461608,3461608,3099615,3461608,3461608,4667155,4330763,3313615,3313615,3313615,3313615,4330763,4330763,4330763,4330763,6032134,3502548,3374249,2390750,2116346]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,128397215,118593941,118593941,96827154,92896458,134196281,134196281,134196281,134196281,92896458,92896458,92896458,92896458,70352072,115194255,116588011,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3033681,3308167,3308167,4095194,4276195,2901884,2901884,2901884,2901884,4276195,4276195,4276195,4276195,5707370,3403357,3364332,2378998,2116346]⟩,
⟨51784,105132959173,12428012925,0,0,0,0,[109122277,109122277,109122277,109122277,109122277,118122633,118122633,131158689,118122633,118122633,88753813,94698049,123007144,123007144,123007144,123007144,94698049,94698049,94698049,94698049,67774869,113170737,116790908,161031997,179897305],[3614341,3614341,3614341,3614341,3614341,3321364,3321364,2968591,3321364,3321364,4485435,4185199,3184600,3184600,3184600,3184600,4185199,4185199,4185199,4185199,5935799,3473574,3358651,2387322,2116346]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,115173299,115173299,126204921,115173299,115173299,111080238,91816083,153950150,153950150,153950150,153950150,91816083,91816083,91816083,91816083,74901996,116233832,116233832,162414366,179897305],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3546261,4330763,2505258,2505258,2505258,2505258,4330763,4330763,4330763,4330763,5346632,3374249,3374249,2364301,2116346]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204921,115173299,115173299,93493029,91816083,129575396,129575396,129575396,129575396,91816083,91816083,91816083,91816083,69287740,114358583,116233832,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3432271,3374249,2382436,2116346]⟩,
⟨48940,105865342413,12181819402,0,0,0,0,[134168599,134168599,134168599,134168599,134168599,124196609,124196609,134168599,124196609,124196609,104027451,95740629,144175435,144175435,144175435,144175435,95740629,95740629,95740629,95740629,72650579,116998951,117520416,161977684,179897305],[2902492,2902492,2902492,2902492,2902492,3151296,3151296,2902492,3151296,3151296,3791490,4141125,2682739,2682739,2682739,2682739,4141125,4141125,4141125,4141125,5524394,3352826,3338225,2371574,2116346]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,115781740,116233832,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3386907,3374249,2376581,2116346]⟩,
⟨50132,108725411882,11124691033,0,0,0,0,[134529518,134529518,134529518,134529518,134529518,139595961,139595961,155001821,139595961,139595961,104247545,106501004,144480471,144480471,144480471,144480471,106501004,106501004,106501004,106501004,72720838,117054116,121047992,161991311,179897305],[2894566,2894566,2894566,2894566,2894566,2783305,2783305,2487744,2783305,2783305,3783838,3705484,2676040,2676040,2676040,2676040,3705484,3705484,3705484,3705484,5518801,3351282,3239455,2371347,2116346]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,124136475,124136475,134103638,124136475,124136475,93093004,95708616,129020986,129020986,129020986,129020986,95708616,95708616,95708616,95708616,69160043,114258320,117509921,161300664,179897305],[3374136,3374136,3374136,3374136,3374136,3152980,3152980,2903919,3152980,3152980,4266268,4142478,3016216,3016216,3016216,3016216,4142478,4142478,4142478,4142478,5810068,3435758,3338519,2382848,2116346]⟩]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 110707959003207084 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 ![5000000000000,1490000000000,0,0] 110707959003207084 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 110707959003207084 ≤ 113177161637740221 := by decide +kernel
end p_31_8_8_0_0_v

namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489608889794,0,0,331356946],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264884341859,11861143561,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![722485820255,14483276413,9987009229,0],
![1687766388,60937178906,0,612878362],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,439263126314,71185798731,426039361],
![5635389865472,0,0,1162967582],
![0,0,0,152817864],
![43085276824602,863568955929,35313503275,0],
![21977100823151,0,28123423327,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1313104045179,100557674335,17298256838,547676859]
  | some i => match i.val with
    | 1 => ![440665755581,127941038018,17328277830,406539099]
    | 3 => ![440665755581,127941038018,17328277830,406539099]
    | 4 => ![440665755581,127941038018,17328277830,406539099]
    | 5 => ![1398256552619,100557674335,17298256838,518061909]
    | 7 => ![1458747569600,100935840861,17736427247,498344521]
    | 9 => ![1414756391058,100557674335,17298256838,512324149]
    | 10 => ![1530204585152,101359525875,18478111800,478332895]
    | 12 => ![1387285917122,101272020159,19500041187,521877290]
    | 13 => ![1822495859661,100557674335,17298256838,510607878]
    | 15 => ![1461831125331,100557674335,17298256838,510607878]
    | 16 => ![1625061593856,102161679378,18912316697,465426466]
    | 17 => ![1578271952777,100557674335,17298256838,510607878]
    | 18 => ![1740178178815,103704481195,23095004102,425220889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,112399742,112399742,124804219,112399742,112399742,116331008,98102845,161227384,161227384,161227384,161227384,98102845,98102845,98102845,98102845,71695843,119449474,116068829,161005508,179897305],[3520882,3520882,3520882,3520882,3520882,3500381,3500381,3134283,3500381,3500381,3371528,4041266,2384068,2384068,2384068,2384068,4041266,4041266,4041266,4041266,5600397,3284213,3378869,2387763,2116346]⟩,
⟨49888,100889655076,12839908602,0,0,0,0,[116647266,116647266,116647266,116647266,116647266,116487898,116487898,129343544,116487898,116487898,119280750,99678289,165315539,165315539,165315539,165315539,99678289,99678289,99678289,99678289,72637471,119980996,116585307,161188145,179897305],[3362673,3362673,3362673,3362673,3362673,3367135,3367135,3008452,3367135,3367135,3288937,3974666,2315987,2315987,2315987,2315987,3974666,3974666,3974666,3974666,5525438,3269331,3364408,2384722,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570,113129570,113129570,113129570,113129570,113514862,113514862,126042404,113514862,113514862,117135605,98102844,162342504,162342504,162342504,162342504,98102845,98102845,98102845,98102845,71952690,119449474,116068829,161055325,179897305],[3475005,3475005,3475005,3475005,3475005,3461608,3461608,3099615,3461608,3461608,3349000,4041266,2365498,2365498,2365498,2365498,4041266,4041266,4041266,4041266,5579951,3284213,3378869,2386934,2116346]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,121317173,121317173,134618834,121317173,121317173,122765236,102249270,170144814,170144814,170144814,170144814,102249270,102249270,102249270,102249270,73749802,120576494,117428152,161403891,179897305],[3202684,3202684,3202684,3202684,3202684,3231918,3231918,2892605,3231918,3231918,3191373,3865981,2235564,2235564,2235564,2235564,3865981,3865981,3865981,3865981,5436889,3252657,3340809,2381129,2116346]⟩,
⟨51784,101225683144,13299809442,0,0,0,0,[110932903,110932903,110932903,110932903,110932903,111658315,111658315,123980966,111658315,111658315,115796043,106020515,160485956,160485956,160485956,160485956,106020515,106020515,106020515,106020515,71525070,120453503,118664480,160972385,179897305],[3551384,3551384,3551384,3551384,3551384,3526161,3526161,3157334,3526161,3526161,3386507,3722191,2396416,2396416,2396416,2396416,3722191,3722191,3722191,3722191,5613992,3256101,3306192,2388315,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113848898,113848898,126204920,113848898,113848898,137018320,98102844,184274262,184274262,184274262,184274262,98102844,98102844,98102844,98102844,78299726,119449474,116068829,162286389,179897305],[3095064,3095064,3095064,3095064,3095064,3449994,3449994,3095064,3449994,3449994,2839911,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,5111594,3284213,3378869,2366433,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113848898,113848898,126204920,113848898,113848898,119431111,98102844,165523929,165523929,165523929,165523929,98102844,98102844,98102844,98102844,72685470,119449474,116068829,161197455,179897305],[3355769,3355769,3355769,3355769,3355769,3449994,3449994,3095064,3449994,3449994,3284727,4041266,2312517,2312517,2312517,2312517,4041266,4041266,4041266,4041266,5521617,3284213,3378869,2384567,2116346]⟩,
⟨48940,102114942152,12961943974,0,0,0,0,[129946410,129946410,129946410,129946410,129946410,127727878,127727878,137983401,127727878,127727878,127390776,103907347,176555519,176555519,176555519,176555519,103907347,103907347,103907347,103907347,75226385,121407790,117971720,161690287,179897305],[2995213,2995213,2995213,2995213,2995213,3052422,3052422,2818718,3052422,3052422,3061861,3795888,2156709,2156709,2156709,2156709,3795888,3795888,3795888,3795888,5324192,3229381,3325589,2376360,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113848898,113848898,126204920,113848898,113848898,125109157,98102844,173393340,173393340,173393340,173393340,98102844,98102844,98102844,98102844,74498038,119449474,116068829,161549018,179897305],[3095064,3095064,3095064,3095064,3095064,3449994,3449994,3095064,3449994,3449994,3125745,4041266,2194902,2194902,2194902,2194902,4041266,4041266,4041266,4041266,5377325,3284213,3378869,2378712,2116346]⟩,
⟨50132,103657049943,12230143399,0,0,0,0,[139151578,139151578,139151578,139151578,139151578,135507769,135507769,150462455,135507769,135507769,133004231,116469278,184335410,184335410,184335410,184335410,116469278,116469278,116469278,116469278,77018333,123872379,122901916,162037852,179897305],[2793064,2793064,2793064,2793064,2793064,2873083,2873083,2563340,2873083,2873083,2928062,3367657,2062742,2062742,2062742,2062742,3367657,3367657,3367657,3367657,5200234,3160374,3187547,2370572,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021,105001021,105001021,105001021,105001021,106644891,106644891,118414260,106644891,106644891,112178689,98102844,155472533,155472533,155472533,155472533,98102844,98102844,98102844,98102844,70370324,119449474,116068829,160748412,179897305],[3757639,3757639,3757639,3757639,3757639,3700481,3700481,3313198,3700481,3700481,3508068,4041266,2479905,2479905,2479905,2479905,4041266,4041266,4041266,4041266,5705917,3284213,3378869,2392045,2116346]⟩]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 110694721860808064 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 ![5000000000000,1490000000000,0,0] 110694721860808064 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 110694721860808064 ≤ 113059113099458659 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307271521384,11978313866,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555612,51890500972,0,99264039],
![0,0,8238502832,603695615],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,460805136953,73571637705,431093930],
![4905576019437,0,0,1212412689],
![44075751071935,0,0,0],
![0,865439729332,34781671320,0],
![21978788589540,0,28017922705,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406852042284,100557674335,17573027916,501007599]
  | some i => match i.val with
    | 1 => ![440665755581,127941038018,17328277830,406539197]
    | 3 => ![440665755581,127941038018,17328277830,406539197]
    | 4 => ![440665755581,127941038018,17328277830,406539197]
    | 5 => ![1398256506480,100557674335,17298256838,504017377]
    | 7 => ![1437615396036,100817823853,17461063576,496450893]
    | 9 => ![1372369211533,100557674335,17298256838,513082983]
    | 10 => ![1530204539012,101505023248,18445911974,469633550]
    | 12 => ![1397580177714,100954022987,18445064927,504254796]
    | 13 => ![1822495813521,100557674335,17298256838,501007551]
    | 15 => ![1461831079191,100557674335,17298256838,501007551]
    | 16 => ![1677862807740,102054458207,18389771953,470459025]
    | 17 => ![1578271906638,100557674335,17298256838,501007551]
    | 18 => ![1730902294339,104067188367,21051046278,417947857]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,80772199,80772199,89686247,80772199,80772199,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,107343771,116820062,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3357835,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,116820062,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3357835,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,116820062,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3357835,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115264388,115264388,126204921,115264388,115264388,90392926,91816082,125278851,125278851,125278851,125278851,91816083,91816083,91816083,91816083,68298113,113581567,116820062,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3401393,3401393,3095064,3401393,3401393,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3459289,3357835,2385632,2116346]⟩,
⟨49888,100771691158,12865465265,0,0,0,0,[114957453,114957453,114957453,114957453,114957453,117924372,117924372,127392752,117924372,117924372,92312194,92401453,127938834,127938834,127938834,127938834,92401453,92401453,92401453,92401453,68910790,114062616,117011964,161252319,179897305],[3411448,3411448,3411448,3411448,3411448,3326915,3326915,3061806,3326915,3326915,4305705,4301197,3046516,3046516,3046516,3046516,4301197,4301197,4301197,4301197,5832692,3442562,3352462,2383653,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122,109740122,109740122,109740122,109740122,113514862,113514862,126042404,113514862,113514862,89130584,91816082,123529325,123529325,123529325,123529325,91816082,91816082,91816082,91816082,67895144,113265171,116820062,161055325,179897305],[3592858,3592858,3592858,3592858,3592858,3461608,3461608,3099615,3461608,3461608,4466405,4330763,3169979,3169979,3169979,3169979,4330763,4330763,4330763,4330763,5924882,3470290,3357835,2386934,2116346]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,123416378,123416378,134383905,123416378,123416378,96827154,95846733,134196281,134196281,134196281,134196281,95846733,95846733,95846733,95846733,70352072,115194255,118141431,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3173142,3173142,2897764,3173142,3173142,4095194,4136640,2901884,2901884,2901884,2901884,4136640,4136640,4136640,4136640,5707370,3403357,3320837,2378998,2116346]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111756067,111756067,111756067,111756067,111756067,115218671,115218671,127934245,115218671,115218671,90359940,94698049,125233133,125233133,125233133,125233133,94698049,94698049,94698049,94698049,68287583,113573299,117377139,161131443,179897305],[3522762,3522762,3522762,3522762,3522762,3402673,3402673,3046644,3402673,3402673,4404311,4185199,3122274,3122274,3122274,3122274,4185199,4185199,4185199,4185199,5889260,3459576,3342237,2385666,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,115845291,115845291,126204920,115845291,115845291,111080238,91816082,153950150,153950150,153950150,153950150,91816082,91816082,91816082,91816082,74901996,116820062,116820062,162414366,179897305],[3095064,3095064,3095064,3095064,3095064,3385128,3385128,3095064,3385128,3385128,3546261,4330763,2505258,2505258,2505258,2505258,4330763,4330763,4330763,4330763,5346632,3357835,3357835,2364301,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115845292,115845292,126204921,115845292,115845292,93493029,91816082,129575396,129575396,129575396,129575396,91816083,91816083,91816083,91816083,69287740,114358583,116820062,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3385128,3385128,3095064,3385128,3385128,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3432271,3357835,2382436,2116346]⟩,
⟨48940,102007769215,12984237125,0,0,0,0,[134168599,134168599,134168599,134168599,134168599,124196609,124196609,134168599,124196609,124196609,104027451,95740629,144175435,144175435,144175435,144175435,95740629,95740629,95740629,95740629,72650579,116998951,118106647,161977684,179897305],[2902492,2902492,2902492,2902492,2902492,3151296,3151296,2902492,3151296,3151296,3791490,4141125,2682739,2682739,2682739,2682739,4141125,4141125,4141125,4141125,5524394,3352826,3321811,2371574,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115845291,115845291,126204920,115845291,115845291,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,115781740,116820062,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3385128,3385128,3095064,3385128,3385128,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3386907,3357835,2376581,2116346]⟩,
⟨50132,104019593952,12151069501,0,0,0,0,[138409838,138409838,138409838,138409838,138409838,137745522,137745522,152947167,137745522,137745522,106613824,105310397,147759984,147759984,147759984,147759984,105310397,105310397,105310397,105310397,73476210,117647205,121243906,162137822,179897305],[2809353,2809353,2809353,2809353,2809353,2823942,2823942,2521961,2823942,2823942,3701561,3746882,2608345,2608345,2608345,2608345,3746882,3746882,3746882,3746882,5458669,3334675,3233970,2368907,2116346]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485,112497485,112497485,112497485,112497485,115845291,115845292,128035096,115845292,115845292,90812068,91816082,125859754,125859754,125859754,125859754,91816083,91816083,91816083,91816083,68431913,113686622,116820062,161159437,179897305],[3496983,3496983,3496983,3496983,3496983,3385128,3385128,3043820,3385128,3385128,4381475,4330763,3104729,3104729,3104729,3104729,4330763,4330763,4330763,4330763,5876160,3455636,3357835,2385200,2116346]⟩]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 108684976573854971 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 ![5000000000000,1490000000000,0,0] 108684976573854971 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 108684976573854971 ≤ 111082872367555205 := by decide +kernel
end p_31_9_8_0_0_v

namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489608889794,0,0,331356946],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264884341859,11861143561,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555612,52007671277,8238502832,103535433],
![0,0,0,589824033],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,460652813137,0,1654105778],
![4905576019437,0,73192921655,0],
![44075751071935,0,0,0],
![0,865592053148,59228515751,0],
![21978788589540,0,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1313104045179,100557674335,17298256838,547680344]
  | some i => match i.val with
    | 1 => ![440665755581,127941038018,17328277830,406628035]
    | 3 => ![440665755581,127941038018,17328277830,406628035]
    | 4 => ![440665755581,127941038018,17328277830,406628035]
    | 5 => ![1398256552619,100557674335,17298256838,518061909]
    | 7 => ![1472364233748,100870401097,17384628191,508190371]
    | 9 => ![1414756391058,100557674335,17298256838,512323440]
    | 10 => ![1530204585152,101359525875,18478111800,478332428]
    | 12 => ![1394900456341,100954022987,18343664912,519229118]
    | 13 => ![1822495859661,100557674335,17298256838,510608259]
    | 15 => ![1461831125331,100557674335,17298256838,510608259]
    | 16 => ![1677862853880,102054458207,18389771953,480059733]
    | 17 => ![1578271952777,100557674335,17298256838,510608259]
    | 18 => ![1740178178815,103704481195,20801295630,425220889]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,116373664,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3370334,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,107343770,116373664,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3370334,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,107343770,116373664,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3370334,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,112399742,112399742,124804219,112399742,112399742,88325987,91816082,122414205,122414205,122414205,122414205,91816082,91816082,91816082,91816082,67638297,113063506,116373664,161005508,179897305],[3520882,3520882,3520882,3520882,3520882,3500381,3500381,3134283,3500381,3500381,4507044,4330763,3201202,3201202,3201202,3201202,4330763,4330763,4330763,4330763,5948196,3477302,3370334,2387763,2116346]⟩,
⟨49888,100824244751,12854079627,0,0,0,0,[117736112,117736112,117736112,117736112,117736112,117408153,117408153,126835085,117408153,117408153,91939725,92126631,127422615,127422615,127422615,127422615,92126631,92126631,92126631,92126631,68791888,113969260,116475471,161229257,179897305],[3332186,3332186,3332186,3332186,3332186,3341369,3341369,3077420,3341369,3341369,4324518,4315078,3060970,3060970,3060970,3060970,4315078,4315078,4315078,4315078,5843485,3445808,3367483,2384037,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570,113129570,113129570,113129570,113129570,113514862,113514862,126042404,113514862,113514862,89130584,91816082,123529325,123529325,123529325,123529325,91816083,91816083,91816083,91816083,67895144,113265171,116373664,161055325,179897305],[3475005,3475005,3475005,3475005,3475005,3461608,3461608,3099615,3461608,3461608,4466405,4330763,3169979,3169979,3169979,3169979,4330763,4330763,4330763,4330763,5924882,3470290,3370334,2386934,2116346]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,121317173,121317173,134618834,121317173,121317173,94760215,95962508,131331635,131331635,131331635,131331635,95962508,95962508,95962508,95962508,69692256,114676193,117732987,161403891,179897305],[3202684,3202684,3202684,3202684,3202684,3231918,3231918,2892605,3231918,3231918,4182571,4131745,2964793,2964793,2964793,2964793,4131745,4131745,4131745,4131745,5761759,3421228,3332274,2381129,2116346]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111541802,111541802,111541802,111541802,111541802,112172935,112172935,124552381,112172935,112172935,88162338,94698049,122187398,122187398,122187398,122187398,94698049,94698049,94698049,94698049,67586057,113022488,117163044,160995375,179897305],[3530212,3530212,3530212,3530212,3530212,3508268,3508268,3141334,3508268,3508268,4515309,4185199,3207553,3207553,3207553,3207553,4185199,4185199,4185199,4185199,5952937,3478728,3348232,2387932,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,113848898,113848898,126204921,113848898,113848898,109013300,91816083,151085505,151085505,151085505,151085505,91816083,91816083,91816083,91816083,74242180,116605968,116373664,162286389,179897305],[3095064,3095064,3095064,3095064,3095064,3449994,3449994,3095064,3449994,3449994,3618130,4330763,2552964,2552964,2552964,2552964,4330763,4330763,4330763,4330763,5397693,3363829,3370334,2366433,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113848898,113848898,126204920,113848898,113848898,91426090,91816082,126710750,126710750,126710750,126710750,91816082,91816082,91816082,91816082,68627924,113840521,116373664,161197455,179897305],[3355769,3355769,3355769,3355769,3355769,3449994,3449994,3095064,3449994,3449994,4350461,4330763,3080901,3080901,3080901,3080901,4330763,4330763,4330763,4330763,5858368,3450285,3370334,2384567,2116346]⟩,
⟨48940,102007769215,12984237125,0,0,0,0,[134168599,134168599,134168599,134168599,134168599,124196609,124196609,134168599,124196609,124196609,101960512,95740629,141310789,141310789,141310789,141310789,95740629,95740629,95740629,95740629,71990762,116480889,117660249,161849707,179897305],[2902492,2902492,2902492,2902492,2902492,3151296,3151296,2902492,3151296,3151296,3878188,4141125,2745647,2745647,2745647,2745647,4141125,4141125,4141125,4141125,5576920,3367332,3334310,2373705,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113848898,113848898,126204920,113848898,113848898,97104137,91816082,134580161,134580161,134580161,134580161,91816082,91816083,91816082,91816082,70440492,115263678,116373664,161549018,179897305],[3095064,3095064,3095064,3095064,3095064,3449994,3449994,3095064,3449994,3449994,4083485,4330763,2893454,2893454,2893454,2893454,4330763,4330763,4330763,4330763,5700331,3401413,3370334,2378712,2116346]⟩,
⟨50132,103657049943,12230143399,0,0,0,0,[139151578,139151578,139151578,139151578,139151578,135507769,135507769,150462455,135507769,135507769,104999210,104412418,145522231,145522231,145522231,145522231,104412418,104412418,104412418,104412418,72960787,117242515,120503123,162037852,179897305],[2793064,2793064,2793064,2793064,2793064,2873083,2873083,2563340,2873083,2873083,3757702,3778105,2653162,2653162,2653162,2653162,3778105,3778105,3778105,3778105,5499700,3346007,3254711,2370572,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021,105001021,105001021,105001021,105001021,106644891,106644891,118414260,106644891,106644891,84173668,91816082,116659354,116659354,116659354,116659354,91816082,91816083,91816083,91816083,66312778,112022760,116373664,160748412,179897305],[3757639,3757639,3757639,3757639,3757639,3700481,3700481,3313198,3700481,3700481,4741826,4330763,3362335,3362335,3362335,3362335,4330763,4330763,4330763,4330763,6068512,3513489,3370334,2392045,2116346]⟩]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 108318931737040793 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 ![5000000000000,1490000000000,0,0] 108318931737040793 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 108318931737040793 ≤ 110687785486552768 := by decide +kernel
end p_31_9_9_0_0_v

namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23245815887,481513643,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1650178055806,11939097380,8693092822,487859757],
![9794366394,91695164311,4734832914,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,184086434102,0,454803644],
![9825695447948,287523387418,86809623557,820859289],
![0,0,0,125619401],
![40839404333521,791765554840,20380504247,0],
![22630721391407,0,29431279876,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345749460,100557674335,18200718241,460398730]
  | some i => match i.val with
    | 1 => ![440665876802,125544818945,17869061563,406539197]
    | 3 => ![440665876802,125544818945,17869061563,406539197]
    | 4 => ![440665876802,125544818945,17869061563,406539197]
    | 5 => ![1398256649087,100557674335,17839040841,482365829]
    | 7 => ![1468607757808,100573681585,18453930147,457667227]
    | 9 => ![1418351098733,100557674335,17855659617,474711484]
    | 10 => ![1530204681618,100653635738,18634331389,451465017]
    | 12 => ![1391391687356,100557674335,20905094073,484980829]
    | 13 => ![1578272049245,100557674335,17839040841,468337038]
    | 15 => ![1461830890588,100557674335,17839040841,468337038]
    | 16 => ![1605479874448,102103659956,19393248898,434221915]
    | 17 => ![1578272049245,100557674335,17839040841,468337038]
    | 18 => ![1750384379481,103305403314,22881632414,403252098]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815983,139745719,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,188310127,114197338,214300521,214300521,214300521,214300521,114197338,114150348,114150348,114150348,78281351,143815982,139745719,167994968,187077190],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,2014734,3437878,1744537,1744537,1744537,1744537,3437878,3439512,3439512,3439512,5112865,2690632,2780017,2271366,2029626]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739,117435739,117435739,117435739,117435739,126630302,126630302,138149816,126630302,126630302,170456466,116361187,218204570,218204570,218204570,218204570,116361187,116361187,116361187,116361187,79376470,143835503,140470498,168207375,187077190],[3340596,3340596,3340596,3340596,3340596,3083154,3083154,2815063,3083154,3083154,2230374,3370683,1712386,1712386,1712386,1712386,3370683,3370683,3370683,3370683,5037110,2690204,2764100,2267829,2029626]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841372,133784840,123841372,123841372,170456466,114210102,170456466,214529786,214529786,214529786,114210102,114210102,114210102,114210102,78594152,143815983,139765308,168055638,187077190],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,2230374,3437434,2230374,1742649,1742649,1742649,3437434,3437434,3437434,3437434,5091227,2690632,2779586,2270356,2029626]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,194744355,116914072,170456466,219608864,170456466,170456466,116914072,116914072,116914072,116914072,80335310,143933007,140651751,168393351,187077190],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,1937020,3355203,2230374,1700822,2230374,2230374,3355203,3355203,3355203,3355203,4970782,2688062,2760120,2264732,2029626]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206,111261206,111261206,111261206,111261206,122345288,122345288,156035667,122345288,122345288,170456466,116246879,213919557,213919557,170456466,213919557,116246879,116246879,116246879,116246879,78174488,143815982,143360076,167974240,187077190],[3539969,3539969,3539969,3539969,3539969,3203132,3203132,2470527,3203132,3203132,2230374,3373884,1747674,1747674,2230374,1747674,3373884,3373884,3373884,3373884,5120257,2690632,2700644,2271711,2029626]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,197088276,114197338,170456466,214417546,214417546,170456466,114197338,114150349,114150348,114150348,81083546,143815983,139745719,168538478,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4925614,2690632,2780017,2262315,2029626]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,191410230,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,79270978,143815982,139745719,168186914,187077190],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,1977291,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5044407,2690632,2780017,2268170,2029626]⟩,
⟨48940,102056948831,12974007224,0,0,0,0,[128380567,128380567,128380567,128380567,128380567,134225813,134225813,145003068,134225813,134225813,170456466,119738509,224914226,170456466,224914226,224914226,119738509,119738509,119738509,119738509,81507074,145701309,141577687,168620625,187077190],[3034147,3034147,3034147,3034147,3034147,2901236,2901236,2664563,2901236,2901236,2230374,3276120,1657131,2230374,1657131,1657131,3276120,3276120,3276120,3276120,4900424,2649230,2739786,2260947,2029626]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,197088276,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81083546,143815983,139745719,168538478,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2690632,2780017,2262315,2029626]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,142267070,142267070,170456466,142267070,142267070,170456466,127072654,233841338,233841338,233841338,233841338,127072654,127072654,127072654,127072654,83762713,147080120,145689851,169058126,187077190],[2775142,2775142,2775142,2775142,2775142,2724647,2724647,2230374,2724647,2724647,2230374,3070768,1583616,1583616,1583616,1583616,3070768,3070768,3070768,3070768,4766268,2619667,2649481,2253661,2029626]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171801,136302384,126171802,126171801,191337800,115450762,216860215,170456466,170456466,216860215,115450762,115450762,115450762,115450762,79247857,143815982,140172034,168182430,187077190],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,1978165,3396175,1723457,2230374,2230374,1723457,3396175,3396175,3396175,3396175,5046007,2690632,2770655,2268244,2029626]⟩]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 120455773949867567 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 ![5000000000000,1490000000000,0,0] 120455773949867567 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 120455773949867567 ≤ 122875834530161293 := by decide +kernel
end p_3_1_0_0_0_v

namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![835203729743,6941931323,5108279500,576862094],
![2804203881,75235283173,5561553806,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,236622492441,0,1514130878],
![9052182755245,248034484693,80535863194,0],
![41829765473686,0,0,0],
![0,799937712206,29562458783,0],
![22635039692874,0,28464945793,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891700039529,111526199318,19936599126,429854764]
  | some i => match i.val with
    | 1 => ![440665876802,119794491253,19166807545,406539177]
    | 3 => ![440665876802,119794491253,19166807545,406539177]
    | 4 => ![440665876802,119794491253,19166807545,406539177]
    | 5 => ![1844718706194,110343053320,19136786824,446824942]
    | 7 => ![1867562852906,110343053320,19136786824,446824942]
    | 9 => ![1700297449286,110343053320,21268537234,477266176]
    | 10 => ![2018624294045,110343053320,19136786824,446824942]
    | 12 => ![1927907475510,111538753333,22299342139,422086171]
    | 13 => ![2260956335156,110343053320,19136786824,446824942]
    | 15 => ![1949398302275,110343053320,19136786824,446824942]
    | 16 => ![2220270958301,114286011047,22609362001,373871981]
    | 17 => ![2103047479281,110343053320,19136786824,446824942]
    | 18 => ![2449894253869,117335082260,26729941460,342465277]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,95097288,95097288,113768089,95097288,95097288,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,133850054,130061845,166454040,187077190],[5098210,5098210,5098210,5098210,5098210,4168321,4168321,3452803,4168321,4168321,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850054,130061845,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,133850054,130061845,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618808,128920451,128920451,156591633,107168382,170456466,170456466,178204269,178204269,107168382,107168382,107168382,107168382,77313856,133850054,130061845,168453964,187077190],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,2461269,3682279,2230374,2230374,2136795,2136795,3682279,3682279,3682279,3682279,5179791,2909487,2992678,2263722,2029626]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985281,123985281,123985280,123985281,128920451,128920451,139618808,128920451,128920451,157705592,107168382,170456466,179471976,179471976,179471976,107168382,107168382,107168382,107168382,77669459,133850054,130061845,168522936,187077190],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,2442718,3682279,2230374,2121483,2121483,2121483,3682279,3682279,3682279,3682279,5155192,2909487,2992678,2262574,2029626]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,149549167,107168382,170189808,170189808,170189808,170189808,107168382,107168382,107168382,107168382,75065733,133850055,132574926,168017921,187077190],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,2578549,3682279,2234815,2234815,2234815,2234815,3682279,3682279,3682279,3682279,5335305,2909487,2937490,2270984,2029626]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,165071844,107168382,170456466,170456466,170456466,170456466,107168382,107168382,107168382,107168382,80020942,133850054,130061845,168979027,187077190],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2320046,3682279,2230374,2230374,2230374,2230374,3682279,3682279,3682279,3682279,4992528,2909487,2992678,2254978,2029626]⟩,
⟨51784,111487797850,11010113042,0,0,0,0,[127991470,127991470,127991470,127991470,127991470,136472263,136472263,162694964,136472263,136472263,160648181,118540445,182820698,182820698,170456466,182820698,118540445,118540445,118540445,118540445,78608803,135308208,133789951,168705131,187077190],[3045042,3045042,3045042,3045042,3045042,2851903,2851903,2359628,2851903,2851903,2393714,3309665,2081037,2081037,2230374,2081037,3309665,3309665,3309665,3309665,5090213,2877466,2910807,2259540,2029626]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,176888747,107168382,201302772,170456466,201302772,201302772,107168382,107168382,107168382,107168382,83793178,133850054,130061845,169710686,187077190],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2152684,3682279,1857807,2230374,1857807,1857807,3682279,3682279,3682279,3682279,4764456,2909487,2992678,2242794,2029626]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618808,128920451,128920451,161696154,107168382,170456466,184013311,184013311,170456466,107168382,107168382,107168382,107168382,78943341,133850054,130061845,168770017,187077190],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,2376262,3682279,2230374,2066632,2066632,2230374,3682279,3682279,3682279,3682279,5067071,2909487,2992678,2258459,2029626]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144,147401144,147401144,147401144,147401144,152696561,152696561,164956868,152696561,152696561,174904794,119655124,170456466,170456466,199044996,199044996,119655124,119655124,119655124,119655124,83159853,138062814,134155376,169587847,187077190],[2614320,2614320,2614320,2614320,2614320,2526134,2526134,2321960,2526134,2526134,2176646,3278455,2230374,2230374,1885077,1885077,3278455,3278455,3278455,3278455,4802123,2816974,2902782,2244840,2029626]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,169188586,107168382,192539842,192539842,170456466,192539842,107168383,107168382,107168383,107168383,81335104,133850054,130061845,169233921,187077190],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2251489,3682279,1963647,1963647,2230374,1963647,3682279,3682279,3682279,3682279,4910652,2909487,2992678,2250734,2029626]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570,162645570,162645570,162645570,162645570,165439181,165439181,195020559,165439181,165439181,170456466,134470684,211787616,170456466,211787616,211787616,134470684,134470684,134470684,134470684,86734264,142376818,139012364,170281135,187077190],[2360451,2360451,2360451,2360451,2360451,2313928,2313928,1933684,2313928,2313928,2230374,2895858,1765231,2230374,1765231,1765231,2895858,2895858,2895858,2895858,4589532,2722237,2796121,2233294,2029626]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,158882589,109948041,180811421,180811421,180811421,180811421,109948041,109948041,109948041,109948041,78045184,134787852,130973101,168595812,187077190],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,2423117,3585628,2105305,2105305,2105305,2105305,3585628,3585628,3585628,3585628,5129202,2888893,2972666,2261360,2029626]⟩]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 122916385161332089 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 ![5000000000000,1490000000000,0,0] 122916385161332089 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 122916385161332089 ≤ 125414010132038841 := by decide +kernel
end p_9_0_0_0_0_v

namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![818270773709,0,0,247940802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![366821818987,13398332908,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![923109151853,5547968992,4274231986,0],
![2804203881,76796008764,6443172816,556446942],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,484656977134,0,1375217902],
![9052182755245,0,80535863194,0],
![41829765473686,0,0,139522109],
![0,799937712206,29805249425,0],
![22635039692874,0,28222155151,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741015827539,110334355454,19089215328,496337725]
  | some i => match i.val with
    | 1 => ![440665876802,120005281110,19119236049,406539108]
    | 3 => ![440665876802,120005281110,19119236049,406539108]
    | 4 => ![440665876802,120005281110,19119236049,406539108]
    | 5 => ![1844718688297,110334355454,19089215328,472489821]
    | 7 => ![1867562835010,110334355454,19089215328,467237201]
    | 9 => ![1864813469153,110334355454,19270826125,467868810]
    | 10 => ![2018624276149,110501118716,19089215328,467237201]
    | 12 => ![1931739709584,111500276101,22216408400,452478322]
    | 13 => ![2435113292737,110334355454,19089215328,467237201]
    | 15 => ![1949398284379,110334355454,19089215328,467237201]
    | 16 => ![2293484039527,113231703242,21859149423,405822361]
    | 17 => ![2103047461385,110343053320,19136786428,465586606]
    | 18 => ![2428590462815,118168106387,26964328834,367880762]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,133850054,130061845,166454040,187077190],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,133850054,130061845,166454040,187077190],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850054,130061845,166454040,187077190],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,110283941767,12905731940,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,122726252,122726252,139271728,122726252,122726252,152855847,107168382,173952873,170456466,173952873,173952873,107168382,107168382,107168383,107168383,76121304,133850054,130061845,168222658,187077190],[3199677,3199677,3199677,3199677,3199677,3192465,3192465,2790426,3192465,3192465,2523482,3682279,2188144,2230374,2188144,2188144,3682279,3682279,3682279,3682279,5262286,2909487,2992678,2267574,2029626]⟩,
⟨49888,110283941767,10804653884,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,123993959,123993959,139271728,123993959,123993959,153969806,107168382,175220580,175220580,175220580,175220580,107168382,107168382,107168382,107168382,76476907,133850054,130061845,168291630,187077190],[3157213,3157213,3157213,3157213,3157213,3156970,3156970,2790426,3156970,3156970,2504931,3682279,2172832,2172832,2172832,2172832,3682279,3682279,3682279,3682279,5237687,2909487,2992678,2266426,2029626]⟩,
⟨53272,110283941767,13923015806,0,0,0,0,[123802736,123802736,123802736,123802736,123802736,123841372,123841372,140596761,123841372,123841372,153835725,107168383,175067993,175067993,170456466,170456466,107168382,107168383,107168383,107168383,76434105,133850054,130275913,168283329,187077190],[3162324,3162324,3162324,3162324,3162324,3161242,3161242,2761327,3161242,3161242,2507164,3682279,2174675,2174675,2230374,2230374,3682279,3682279,3682279,3682279,5240648,2909487,2987977,2266564,2029626]⟩,
⟨58946,110450630011,16446549679,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139271728,128920451,128920451,161336058,107168382,170456466,183603515,183603515,183603515,107168382,107168382,107168382,107168382,78828390,133850054,130061845,168747721,187077190],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,2382259,3682279,2230374,2071582,2071582,2071582,3682279,3682279,3682279,3682279,5075023,2909487,2992678,2258830,2029626]⟩,
⟨51784,111449337927,11018694270,0,0,0,0,[128245895,128245895,128245895,128245895,128245895,127555352,127555352,152598764,127555352,127555352,157099273,118413299,178781972,170456466,170456466,178781972,118413299,118413299,118413299,118413299,77475907,135271892,133748269,168485395,187077190],[3037918,3037918,3037918,3037918,3037918,3057253,3057253,2527763,3057253,3057253,2452815,3313225,2129817,2230374,2230374,2129817,3313225,3313225,3313225,3313225,5168581,2878263,2911723,2263199,2029626]⟩,
⟨46746,110283941767,8755326128,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,124143804,124143804,139271728,124143804,124143804,170456466,107168382,201302772,201302772,201302772,170456466,107168382,107168382,107168383,107168382,85311626,133850054,130061845,170005202,187077190],[2790426,2790426,2790426,2790426,2790426,3152774,3152774,2790426,3152774,3152774,2230374,3682279,1857807,1857807,1857807,2230374,3682279,3682279,3682279,3682279,4674145,2909487,2992678,2237889,2029626]⟩,
⟨49416,110283941767,10638195006,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,124143804,124143804,139271728,124143804,124143804,157960367,107168383,170456466,179761915,170456466,179761915,107168383,107168383,107168383,107168383,77750789,133850054,130061845,168538711,187077190],[3006812,3006812,3006812,3006812,3006812,3152774,3152774,2790426,3152774,3152774,2438475,3682279,2230374,2117981,2230374,2117981,3682279,3682279,3682279,3682279,5149566,2909487,2992678,2262311,2029626]⟩,
⟨48940,113179986189,10660292912,0,0,0,0,[152261674,152261674,152261674,152261674,152261674,147629834,147629834,159483324,147629834,147629834,174739119,117128774,198856454,198856454,170456466,198856454,117128774,117128774,117128774,117128774,83106966,137210478,133327162,169577589,187077190],[2533377,2533377,2533377,2533377,2533377,2610512,2610512,2413113,2610512,2610512,2178647,3349191,1887354,1887354,2230374,1887354,3349191,3349191,3349191,3349191,4805269,2835691,2920970,2245010,2029626]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,124392940,124392940,139618808,124392940,124392940,165452799,107339426,188288445,188288445,188288445,188288445,107339426,107339426,107339426,107339426,80142552,133860662,130117919,169002615,187077190],[2782804,2782804,2782804,2782804,2782804,3145799,3145799,2782804,3145799,3145799,2313702,3676331,2014996,2014996,2014996,2014996,3676331,3676331,3676331,3676331,4984116,2909254,2991446,2254586,2029626]⟩,
⟨50132,118114168703,9076924208,0,0,0,0,[161231230,161231230,161231230,161231230,161231230,155127371,155127371,185584100,155127371,155127371,181327354,135484467,206353992,206353992,206353992,170456466,135484467,135484467,135484467,135484467,85210088,143403297,139344713,169985508,187077190],[2384004,2384004,2384004,2384004,2384004,2485654,2485654,2047660,2485654,2485654,2099074,2873595,1809977,1809977,1809977,2230374,2873595,2873595,2873595,2873595,4680184,2699695,2788823,2238217,2029626]⟩,
⟨45067,110283941767,10752507906,0,0,0,0,[115583958,115583958,115583958,115583958,115583958,116971401,116971401,139271728,116971401,116971401,147798945,107168382,168198022,168198022,168198022,168198022,107168382,107168382,107168382,107168382,74507021,133850054,130061845,167909554,187077190],[3392445,3392445,3392445,3392445,3392445,3353598,3353598,2790426,3353598,3353598,2607696,3682279,2267985,2267985,2267985,2267985,3682279,3682279,3682279,3682279,5376610,2909487,2992678,2272789,2029626]⟩]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 121661443787135439 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 ![5000000000000,1490000000000,0,0] 121661443787135439 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 121661443787135439 ≤ 124058559195175509 := by decide +kernel
end p_9_1_1_0_0_v

namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41140233508,7419314452,707472286],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2163499844702,521462924733,0,453659272],
![7505922833384,0,79465763116,1046029738],
![1090598161629,0,0,0],
![42558250989159,804168745593,33932957474,0],
![22582938212374,0,27962388706,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891700054210,111526199318,19936599126,460220521]
  | some i => match i.val with
    | 1 => ![440665799946,119794491253,19166807545,406539900]
    | 3 => ![440665799946,119794491253,19166807545,406539900]
    | 4 => ![440665799946,119794491253,19166807545,406539900]
    | 5 => ![1844718720874,110343053320,19136786652,471128595]
    | 7 => ![1867562867586,110343053320,19136786652,465824593]
    | 9 => ![1700297372430,110343053320,21268536797,504658230]
    | 10 => ![2018624308726,110343053320,19136786652,446824670]
    | 12 => ![1924212100011,111693077945,22344033599,452672581]
    | 13 => ![2435056357367,110343053320,19136786652,446824670]
    | 15 => ![1949398316956,110343053320,19136786652,446824670]
    | 16 => ![2313872988161,113109611566,21682767457,389700598]
    | 17 => ![2103047162753,110343053320,19136786652,446824670]
    | 18 => ![2449894189076,117335082260,26729941872,342465277]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481129,95097288,95097288,95097288,95097288,95481129,95481129,95481129,95481129,60353501,113994462,124969068,165988896,186574215],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3444932,3129667,2304774,2035701]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481129,95097288,95097288,95097288,95097288,95481129,95481129,95481129,95481129,60353500,113994462,124969068,165988896,186574215],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3444932,3129667,2304774,2035701]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481129,95097288,95097288,95097288,95097288,95481129,95481129,95481129,95481129,60353500,113994462,124969068,165988896,186574215],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3444932,3129667,2304774,2035701]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618809,128920451,128920451,115864342,95481128,131855834,131855834,131855834,131855834,95481129,95481128,95481128,95481128,70664578,120660071,124969068,167988820,186574215],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,3384595,4152095,2953281,2953281,2953281,2953281,4152095,4152095,4152095,4152095,5682492,3250317,3129667,2271469,2035701]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920450,128920450,139618809,128920450,128920450,116978301,95481128,133123541,133123541,133123541,133123541,95481128,95481128,95481128,95481128,71020181,120889951,124969068,168057792,186574215],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,3353404,4152095,2925442,2925442,2925442,2925442,4152095,4152095,4152095,4152095,5654184,3243880,3129667,2270320,2035701]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,68416455,119206769,127482148,167552777,186574215],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5877563,3291009,3059303,2278730,2035701]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618809,128920451,128920450,124344553,95481128,141506476,141506476,141506476,141506476,95481128,95481129,95481129,95481128,73371664,122410070,124969068,168513883,186574215],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,3147153,4152095,2741350,2741350,2741350,2741350,4152095,4152095,4152095,4152095,5466991,3201318,3129667,2262725,2035701]⟩,
⟨51784,111642053040,10975695423,0,0,0,0,[127746136,127746136,127746136,127746136,127746136,136267191,136267191,163021031,136267191,136267191,119740689,100356340,136267191,136267191,136267191,136267191,100356340,100356340,100356340,100356340,71902001,121460005,128749852,168228829,186574215],[3051911,3051911,3051911,3051911,3051911,2856406,2856406,2354198,2856406,2856406,3276059,3946002,2856406,2856406,2856406,2856406,3946002,3946002,3946002,3946002,5583986,3227919,3023808,2267472,2035701]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920451,128920451,139618809,128920451,128920451,144651155,95481128,164615777,164615777,164615777,164615777,95481128,95481128,95481128,95481128,79854015,126600594,124969068,169771192,186574215],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2672292,4152095,2327641,2327641,2327641,2327641,4152095,4152095,4152095,4152095,5004076,3083986,3129667,2241786,2035701]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920450,128920450,139618809,128920450,128920450,120968862,95481128,137664876,137664876,137664876,137664876,95481128,95481128,95481128,95481128,72294063,121713454,124969068,168304873,186574215],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,3241671,4152095,2825713,2825713,2825713,2825713,4152095,4152095,4152095,4152095,5552775,3220823,3129667,2266205,2035701]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282,153615282,153615282,153615282,153615282,146436572,146436572,158194253,146436572,146436572,138741853,104635214,157890879,157890879,157890879,157890879,104635214,104635214,104635214,104635214,77967625,125381135,127970054,169405310,186574215],[2510835,2510835,2510835,2510835,2510835,2633083,2633083,2434580,2633083,2633083,2802062,3770358,2439632,2439632,2439632,2439632,3770358,3770358,3770358,3770358,5134567,3118130,3045642,2247879,2035701]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920450,139618808,128920450,128920450,128461294,95481128,146191406,146191406,146191406,146191406,95481128,95481128,95481128,95481128,74685826,123259612,124969068,168768776,186574215],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,3031887,4152095,2638467,2638467,2638467,2638467,4152095,4152095,4152095,4152095,5362376,3177531,3129667,2258480,2035701]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570,162645570,162645570,162645570,162645570,165439181,165439181,195020559,165439181,165439181,145374696,115389175,165439181,165439181,165439181,165439181,115389175,115389175,115389175,115389175,80084986,126749906,133919587,169815991,186574215],[2360451,2360451,2360451,2360451,2360451,2313928,2313928,1933684,2313928,2313928,2656402,3397899,2313928,2313928,2313928,2313928,3397899,3397899,3397899,3397899,4988098,3079805,2907960,2241040,2035701]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,118155298,98260787,134462985,134462985,134462985,134462985,98260787,98260787,98260787,98260787,71395906,121132839,125880324,168130668,186574215],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,3320449,4034589,2896027,2896027,2896027,2896027,4034589,4034589,4034589,4034589,5624274,3237080,3104153,2269106,2035701]⟩]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 118362886882550889 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 ![5000000000000,1490000000000,0,0] 118362886882550889 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 118362886882550889 ≤ 120871913537238930 := by decide +kernel
end p_9_8_8_0_0_v

namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443432428584,13563843167,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360520613891,3528631646,9215392348,0],
![1411538493,60675799780,0,632462663],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054221,498190457048,0,1473041813],
![8446569891641,0,75649093955,0],
![42599908295892,0,0,159090973],
![0,569254987176,60727924364,0],
![22638397592364,235217989590,3688261904,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197179074,110239647055,19089215329,458211610]
  | some i => match i.val with
    | 1 => ![440665876802,120005281110,19119236049,406539177]
    | 3 => ![440665876802,120005281110,19119236049,406539177]
    | 4 => ![440665876802,120005281110,19119236049,406539177]
    | 5 => ![1844718706194,110239647055,19089215329,458211610]
    | 7 => ![1867562852906,110312039387,19089215329,449618860]
    | 9 => ![1788202859556,110239647055,20187565420,467868810]
    | 10 => ![2018624294045,110335608457,19089215329,447948434]
    | 12 => ![1903742168475,112542194964,22555003324,442299632]
    | 13 => ![2435113310634,110326118231,19089215329,447948434]
    | 15 => ![1949398302275,110326118231,19089215329,447948434]
    | 16 => ![2302284651993,112925360933,21772002805,387810676]
    | 17 => ![2103047479281,110343053320,19136786429,445941121]
    | 18 => ![2472320742379,116458168278,26483205402,351421086]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,126100167,122531294,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,126100166,122531294,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,90219102,90219102,107932151,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,126100166,122531294,166454040,187077190],[5098210,5098210,5098210,5098210,5098210,4411425,4411425,3655722,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171802,126171802,139271728,126171802,126171802,129157959,101767890,146984224,146984224,146984224,146984224,101767890,101767890,101767890,101767890,74722124,126100166,122531294,168453964,187077190],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,3012527,3886331,2621263,2621263,2621263,2621263,3886331,3886331,3886331,3886331,5359486,3097997,3197924,2263722,2029626]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128245355,128245355,139271728,128245355,128245355,130271918,101767890,148251930,148251930,148251930,148251930,101767890,101767890,101767890,101767890,75077727,126100166,122531294,168522936,187077190],[3157213,3157213,3157213,3157213,3157213,3037933,3037933,2790426,3037933,3037933,2988064,3886331,2600152,2600152,2600152,2600152,3886331,3886331,3886331,3886331,5334476,3097997,3197924,2262574,2029626]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,126402051,101767890,143847948,143847948,143847948,143847948,101767891,101767891,101767891,101767891,73842373,126100166,123825935,168283329,187077190],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,3089545,3886331,2689930,2689930,2689930,2689930,3886331,3886331,3886331,3886331,5429520,3097997,3161675,2266564,2029626]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139271728,128920451,128920451,137638170,101767891,156634866,156634866,156634866,156634866,101767891,101767891,101767891,101767891,77429210,126100166,122531294,168979027,187077190],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,2826299,3886331,2460549,2460549,2460549,2460549,3886331,3886331,3886331,3886331,5171812,3097997,3197924,2254978,2029626]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169,126387169,126387169,126387169,126387169,130253063,130253063,155826127,130253063,130253063,132036131,114230227,150259638,150259638,150259638,150259638,114230227,114230227,114230227,114230227,75640905,130304693,126616824,168632170,187077190],[3089961,3089961,3089961,3089961,3089961,2988479,2988479,2474017,2988479,2988479,2949322,3436735,2566717,2566717,2566717,2566717,3436735,3436735,3436735,3436735,5295518,2987345,3083531,2260755,2029626]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128648619,128648619,139271728,128648619,128648619,157947545,101767891,179747323,179747323,179747323,179747323,101767891,101767891,101767891,101767891,83912446,126100167,122531294,170236508,187077190],[2790426,2790426,2790426,2790426,2790426,3026642,3026642,2790426,3026642,3026642,2438688,3886331,2118157,2118157,2118157,2118157,3886331,3886331,3886331,3886331,4757362,3097997,3197924,2234037,2029626]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128648619,128648619,139271728,128648619,128648619,134262479,101767890,152793265,152793265,152793265,152793265,101767890,101767890,101767890,101767890,76351609,126100166,122531294,168770017,187077190],[3006812,3006812,3006812,3006812,3006812,3026642,3026642,2790426,3026642,3026642,2900430,3886331,2524524,2524524,2524524,2524524,3886331,3886331,3886331,3886331,5246355,3097997,3197924,2258459,2029626]⟩,
⟨48940,112873781688,10723986822,0,0,0,0,[152845925,152845925,152845925,152845925,152845925,147041271,147041271,158847504,147041271,147041271,151470370,111414946,172376174,172376174,172376174,172376174,111414946,111414946,111414946,111414946,81844777,129354877,125693890,169835465,187077190],[2523647,2523647,2523647,2523647,2523647,2620313,2620313,2423701,2620313,2620313,2546555,3534623,2207188,2207188,2207188,2207188,3534623,3534623,3534623,3534623,4880339,3008203,3109373,2240716,2029626]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,141754911,101938934,161319796,161319796,161319796,161319796,101938934,101938934,101938934,101938934,78743372,126157873,122587367,169233921,187077190],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,2735894,3879100,2382530,2382530,2382530,2382530,3879100,3879100,3879100,3879100,5080904,3096382,3196354,2250734,2029626]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427,164134427,164134427,164134427,164134427,161805512,161805512,193220375,161805512,161805512,159761895,125332671,181812087,181812087,170456466,181812087,125332671,125332671,125332671,125332671,84491630,135069784,131247054,170348846,187077190],[2335657,2335657,2335657,2335657,2335657,2374441,2374441,1955427,2374441,2374441,2408474,3119487,2093219,2093219,2230374,2093219,3119487,3119487,3119487,3119487,4722915,2882702,2966650,2232166,2029626]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171801,139271728,126171802,126171801,128449845,101767890,146178377,146178377,146178377,146178377,101767891,101767891,101767891,101767891,74496078,126100166,122531294,168410120,187077190],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,3032208,3886331,2638753,2638753,2638753,2638753,3886331,3886331,3886331,3886331,5377481,3097997,3197924,2264453,2029626]⟩]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 119874624554486788 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 ![5000000000000,1490000000000,0,0] 119874624554486788 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 119874624554486788 ≤ 122306463537844128 := by decide +kernel
end p_9_9_0_0_0_v

namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443432428585,13579367243,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8671706468,7466885949,706696976],
![0,32564488445,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,314603339040,0,454434583],
![7506021521592,1011028331286,77810609852,1045254426],
![1093438921082,0,1679405395,0],
![42555410229707,0,33908846915,0],
![22582839524167,0,27962247135,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197193752,110224122979,19089215154,475274759]
  | some i => match i.val with
    | 1 => ![440665799945,120005281110,19119236049,406539900]
    | 3 => ![440665799945,120005281110,19119236049,406539900]
    | 4 => ![440665799945,120005281110,19119236049,406539900]
    | 5 => ![1844718720872,110224122979,19089215154,471903907]
    | 7 => ![1867562867584,110224122979,19089215154,466599905]
    | 9 => ![1788202874235,110224122979,20187565245,485024593]
    | 10 => ![2018624308724,110320084382,19089215154,447597223]
    | 12 => ![1944797492822,110815738600,21731465088,448668190]
    | 13 => ![2435113325312,110313552497,19089215154,447597223]
    | 15 => ![1949398316954,110313552497,19089215154,447599806]
    | 16 => ![2315712215531,113138853327,21639334220,390653999]
    | 17 => ![2103047162751,110343053320,19136786254,445590166]
    | 18 => ![2472617198916,116446579586,26479944525,351380664]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,113994462,124997654,165988896,186574215],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3444932,3128867,2304774,2035701]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,113994462,124997654,165988896,186574215],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3444932,3128867,2304774,2035701]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219103,90219103,107932151,90219103,90219103,79277319,95481129,90219103,90219103,90219103,90219103,95481129,95481129,95481129,95481129,60353501,113994462,124997654,165988896,186574215],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3444932,3128867,2304774,2035701]⟩,
⟨53888,110173758880,12930174289,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171802,126171802,139271728,126171802,126171802,111577784,95481128,126977649,126977649,126977649,126977649,95481128,95481128,95481128,95481128,70664578,120660071,124997654,167988820,186574215],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,3528961,4152095,3073428,3073428,3073428,3073428,4152095,4152095,4152095,4152095,5682492,3250317,3128867,2271469,2035701]⟩,
⟨49888,110173758880,10828524801,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,126171801,126171801,139271728,126171801,126171801,112691742,95481128,128245355,128245355,128245355,128245355,95481128,95481128,95481128,95481128,71020181,120889951,124997654,168057792,186574215],[3157213,3157213,3157213,3157213,3157213,3095992,3095992,2790426,3095992,3095992,3490228,4152095,3037933,3037933,3037933,3037933,4152095,4152095,4152095,4152095,5654184,3243880,3128867,2270320,2035701]⟩,
⟨53272,110173758880,13946243781,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,69784827,120091355,126292296,167818185,186574215],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5753356,3266241,3092618,2274310,2035701]⟩,
⟨58946,110269677115,16486596119,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139271728,128920451,128920451,120057994,95481128,136628290,136628290,136628290,136628290,95481128,95481128,95481128,95481128,73371664,122410070,124997654,168513883,186574215],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,3267175,4152095,2848476,2848476,2848476,2848476,4152095,4152095,4152095,4152095,5466991,3201318,3128867,2262725,2035701]⟩,
⟨51784,110765108363,11171360461,0,0,0,0,[129112783,129112783,129112783,129112783,129112783,132531369,132531369,158551741,132531369,132531369,116457948,97617572,132531369,132531369,132531369,132531369,97617572,97617572,97617572,97617572,72222443,121667155,128112468,168290982,186574215],[3013646,3013646,3013646,3013646,3013646,2938446,2938446,2428627,2938446,2938446,3367974,4061780,2938446,2938446,2938446,2938446,4061780,4061780,4061780,4061780,5558477,3222119,3041654,2266437,2035701]⟩,
⟨46746,110263148168,8759809025,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128733356,128733356,139271728,128733356,128733356,140367370,95481128,159740748,159740748,159740748,159740748,95481128,95481128,95481128,95481128,79854900,126601166,124997654,169771364,186574215],[2790426,2790426,2790426,2790426,2790426,3024270,3024270,2790426,3024270,3024270,2766365,4152095,2408826,2408826,2408826,2408826,4152095,4152095,4152095,4152095,5004014,3083970,3128867,2241783,2035701]⟩,
⟨49416,110263148168,10642673929,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128733356,128733356,139271728,128733356,128733356,116682304,95481128,132786690,132786690,132786690,132786690,95481128,95481128,95481128,95481128,72294063,121713454,124997654,168304873,186574215],[3006812,3006812,3006812,3006812,3006812,3024270,3024270,2790426,3024270,3024270,3361692,4152095,2932839,2932839,2932839,2932839,4152095,4152095,4152095,4152095,5552775,3220823,3128867,2266205,2035701]⟩,
⟨48940,113087178043,10679598029,0,0,0,0,[153737383,153737383,153737383,153737383,153737383,146143235,146143235,157877364,146143235,146143235,134544980,104650093,153114757,153114757,153114757,153114757,104650093,104650093,104650093,104650093,77996255,125399642,128003518,169410863,186574215],[2508801,2508801,2508801,2508801,2508801,2639525,2639525,2439857,2639525,2639525,2894227,3769841,2519170,2519170,2519170,2519170,3769841,3769841,3769841,3769841,5132586,3117612,3044705,2247787,2035701]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129241735,129241735,139618808,129241735,129241735,124174736,95652172,141313221,141313221,141313221,141313221,95652172,95652172,95652172,95652172,74685826,123259612,125053728,168768776,186574215],[2782804,2782804,2782804,2782804,2782804,3010688,3010688,2782804,3010688,3010688,3151908,4144864,2745594,2745594,2745594,2745594,4144864,4144864,4144864,4144864,5362376,3177531,3127297,2258480,2035701]⟩,
⟨50132,116393416327,9452234774,0,0,0,0,[164154103,164154103,164154103,164154103,164154103,161821959,161821959,193196585,161821959,161821959,142196171,113545146,161821959,161821959,161821959,161821959,113545146,113545146,113545146,113545146,80438697,126978562,133709571,169884597,186574215],[2335329,2335329,2335329,2335329,2335329,2374167,2374167,1955715,2374167,2374167,2726204,3460555,2374167,2374167,2374167,2374167,3460555,3460555,3460555,3460555,4963967,3073403,2912572,2239898,2035701]⟩,
⟨51867,110173758880,15732140808,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171802,139271728,126171802,126171802,110869670,95481128,126171801,126171801,126171801,126171801,95481128,95481128,95481128,95481128,70438532,120513943,124997654,167944976,186574215],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,3553583,4152095,3095992,3095992,3095992,3095992,4152095,4152095,4152095,4152095,5700487,3254408,3128867,2272199,2035701]⟩]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 117219051245684988 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 ![5000000000000,1490000000000,0,0] 117219051245684988 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 117219051245684988 ≤ 119656226154807303 := by decide +kernel
end p_9_9_8_0_0_v

namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,0,0,22807651],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![207306285920,64300417651,0,478292964],
![1961980564,0,9967434196,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054221,274827549343,0,1617439101],
![8449395654677,223362907707,76149858200,0],
![0,0,0,0],
![42599908295892,804472976764,34512921237,0],
![22635021387257,0,29873244312,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029233387,129583787511,26295456618,382307511]
  | some i => match i.val with
    | 1 => ![440665607419,125556479630,17866429955,406538938]
    | 3 => ![415912191065,126433473811,17866429955,432250768]
    | 4 => ![415912191065,126433472819,17866429955,432250768]
    | 5 => ![1107226622666,123707503994,18337173102,579313519]
    | 7 => ![1285034183672,123707503994,18337173102,579313519]
    | 9 => ![1127321403522,123722129800,18337173102,579313519]
    | 10 => ![1173517109125,123811629512,18716751455,568690084]
    | 12 => ![1008893653322,123707503994,20155282556,579310482]
    | 13 => ![1376605852619,123707503994,18337173102,579313519]
    | 15 => ![1109179430892,123707503994,18337173102,579313519]
    | 16 => ![1109448703804,123841228812,18337173102,579313519]
    | 17 => ![1198454496677,123707503994,18337173102,579313519]
    | 18 => ![976262280845,123724919459,21399327561,579391091]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125499218302,17857317065,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,130131271,100095183,100095183,98064565,89785933,111599348,111599348,111599348,111599348,89785933,89785933,89785933,89785933,64796372,126100166,122531294,166528777,187077190],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2991153,3957042,3957042,4042884,4433304,3528212,3528212,3528212,3528212,4433304,4433304,4433304,4433304,6215241,3097997,3197924,2295783,2029626]⟩,
⟨66736,125499218302,17857317065,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,130131271,98721512,98721512,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411047,126100166,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2991153,4015112,4015112,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,125499218302,17857317065,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,130131271,98721512,98721512,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,126100166,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2991153,4015112,4015112,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,123651074423,9940442772,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726252,133784840,122726252,122726252,117950936,101767890,134230418,134230418,134230418,134230418,101767890,101767890,101767890,101767890,71144576,126100166,123121552,167760067,187077190],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2910920,3192465,3192465,3326171,3886331,2901134,2901134,2901134,2901134,3886331,3886331,3886331,3886331,5644281,3097997,3181397,2275278,2029626]⟩,
⟨49888,123651074423,7908689486,0,0,0,0,[123505358,123505358,123505358,123505358,123505358,123422442,123422442,133784840,123422442,123422442,126621422,101767890,144097596,144097596,144097596,144097596,101767890,101767890,101767890,101767890,73912401,126100166,123121552,168296911,187077190],[3170650,3170650,3170650,3170650,3170650,3172972,3172972,2910920,3172972,3172972,3083402,3886331,2684448,2684448,2684448,2684448,3886331,3886331,3886331,3886331,5423945,3097997,3181397,2266338,2029626]⟩,
⟨53272,123665693650,11101969790,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841372,133784840,123841372,123841372,118930814,101767890,135345538,135345538,135345538,135345538,101767890,101767890,101767890,101767890,71457376,126166605,123121552,167820738,187077190],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2910920,3161242,3161242,3298735,3886331,2876646,2876646,2876646,2876646,3886331,3886331,3886331,3886331,5619381,3096137,3181397,2274268,2029626]⟩,
⟨58946,123755153101,13502143712,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,121183470,103132666,137909103,137909103,137909103,137909103,103132666,103132666,103132666,103132666,72176477,126573161,123568967,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,3235662,3828637,2820349,2820349,2820349,2820349,3828637,3828637,3828637,3828637,5562136,3084754,3168869,2271945,2029626]⟩,
⟨51784,123651074423,8296226929,0,0,0,0,[96965310,96965310,96965310,96965310,96965310,117269396,117269396,147051938,117269396,117269396,113155888,101767890,128773562,128773562,128773562,128773562,101767891,101767891,101767891,101767891,69613882,126100166,125264939,167463176,187077190],[4089353,4089353,4089353,4089353,4089353,3345254,3345254,2620136,3345254,3345254,3474090,3886331,3023144,3023144,3023144,3023144,3886331,3886331,3886331,3886331,5768873,3097997,3121383,2280222,2029626]⟩,
⟨46746,123651074423,5873502825,0,0,0,0,[132306361,132306361,132306361,132306361,132306361,123422441,123422441,133784840,123422441,123422441,131086756,101767890,149179232,149179232,149179232,149179232,101767890,101767890,101767890,101767890,75337842,126100166,123121552,168573388,187077190],[2943387,2943387,2943387,2943387,2943387,3172972,3172972,2910920,3172972,3172972,2970170,3886331,2584709,2584709,2584709,2584709,3886331,3886331,3886331,3886331,5316482,3097997,3181397,2261734,2029626]⟩,
⟨49416,123651074423,7758926658,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122834610,122834610,133784840,122834610,122834610,118046152,101767890,134338776,134338776,134338776,134338776,101767890,101767890,101767890,101767890,71174971,126100166,123121552,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3189431,3189431,2910920,3189431,3189431,3323505,3886331,2898755,2898755,2898755,2898755,3886331,3886331,3886331,3886331,5641862,3097997,3181397,2275180,2029626]⟩,
⟨48940,123784739086,8454387479,0,0,0,0,[106629731,106629731,106629731,106629731,106629731,122849564,122849564,133784840,122849564,122849564,118059292,101767890,134353729,134353729,134353729,134353729,101767890,101767890,101767890,101767890,71179166,126707617,123121552,167766776,187077190],[3701008,3701008,3701008,3701008,3701008,3189012,3189012,2910920,3189012,3189012,3323137,3886331,2898427,2898427,2898427,2898427,3886331,3886331,3886331,3886331,5641528,3080989,3181397,2275166,2029626]⟩,
⟨54848,123651074423,10469285896,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133784840,123422442,123422442,122399504,101767890,139292973,139292973,139292973,139292973,101767890,101767890,101767890,101767891,72564664,126100166,123121552,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2910920,3172972,3172972,3201614,3886331,2789959,2789959,2789959,2789959,3886331,3886331,3886331,3886331,5531234,3097997,3181397,2270691,2029626]⟩,
⟨50132,123668482055,7865481753,0,0,0,0,[93829092,93829092,93829092,93829092,93829092,115458567,115458567,156129107,115458567,115458567,111564676,102146361,126962732,126962732,126962732,126962732,102146361,102146361,102146361,102146361,69105929,126179277,126179277,167364654,187077190],[4229089,4229089,4229089,4229089,4229089,3395956,3395956,2468971,3395956,3395956,3529417,3870331,3073846,3073846,3073846,3073846,3870331,3870331,3870331,3870331,5814979,3095782,3095782,2281863,2029626]⟩,
⟨72374,129524714507,26282469223,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,191606137,141694079,141694079,134618342,123253832,153198245,153198245,153198245,153198245,123253832,123253832,123253832,123253832,76465209,133892594,132462964,168792051,187077190],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,1974924,2737230,2737230,2892616,3177693,2517780,2517780,2517780,2517780,3177693,3177693,3177693,3177693,5238496,2908553,2939948,2258092,2029626]⟩]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 124822387479505653 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 ![5000000000000,1490000000000,0,0] 124822387479505653 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 124822387479505653 ≤ 127420117281185466 := by decide +kernel
end pk1_10_10_0_0_v

namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12019784442,0,0],
![1426537156122,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![189116364317,3580635605,0,493596009],
![1818334875,60877222624,10183701615,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2051362736946,498190457048,75649093956,1496259819],
![8448220871618,0,0,0],
![0,0,0,135194219],
![42599908295892,804472976764,60727924364,0],
![22636339816006,0,3688261904,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746180698,113831506500,22613726255,461888711]
  | some i => match i.val with
    | 1 => ![440665607421,124295870852,18150926781,406538938]
    | 3 => ![415912191067,124295870852,18150926781,431587658]
    | 4 => ![415912191067,124295870852,18150926781,431587658]
    | 5 => ![757384655758,111530278975,18120906061,586817604]
    | 7 => ![991131428543,111530278975,18120906061,586817604]
    | 9 => ![742362671849,111580801965,18120906061,594757484]
    | 10 => ![829016880867,111651352275,18120906061,586817604]
    | 12 => ![663751875683,111530278975,18598115057,668099999]
    | 13 => ![1054720243241,111530278975,18120906061,586817604]
    | 15 => ![853685657926,111530278975,18120906061,586817604]
    | 16 => ![663751873243,111530278975,18120906061,668099999]
    | 17 => ![835597672363,111547226757,18120906061,586817604]
    | 18 => ![663751875683,111530278975,21020097877,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,102949786,94258742,117158822,117158822,117158822,117158822,94258742,94258742,94258742,94258742,64796372,126100166,122531294,166528777,187077190],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,3836368,4207388,3348350,3348350,3348350,3348350,4207388,4207388,4207388,4207388,6215241,3097997,3197924,2295783,2029626]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098202,58098202,58098202,58098202,58098201,105290410,105290410,132206956,105290410,105290410,101742714,93153572,115785152,115785152,115785152,115785152,93153572,93153572,93153572,93153572,64411046,126100166,122531294,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,3887395,4263208,3386812,3386812,3386812,3386812,4263208,4263208,4263208,4263208,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,101742714,93153572,115785152,115785152,115785152,115785152,93153572,93153572,93153572,93153572,64411046,126100166,122531294,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,3887395,4263208,3386812,3386812,3386812,3386812,4263208,4263208,4263208,4263208,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,111479327304,12640554368,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,115717154,101767890,131688332,131688332,131688332,131688332,101767890,101767890,101767890,101767890,68872021,126100166,122531294,167319285,187077190],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,3388716,3886331,2956960,2956960,2956960,2956960,3886331,3886331,3886331,3886331,5836211,3097997,3197924,2282618,2029626]⟩,
⟨49888,111479327304,10545675833,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912828,118912828,132206956,118912828,118912828,127115414,101767891,144659769,144659769,144659769,144659769,101767890,101767890,101767891,101767891,72510617,126100166,122531294,168025023,187077190],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,3069571,3886331,2672102,2672102,2672102,2672102,3886331,3886331,3886331,3886331,5535536,3097997,3197924,2270866,2029626]⟩,
⟨53272,111529827567,13660366999,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359972,120359972,114984637,101767890,130854713,130854713,130854713,130854713,101767890,101767890,101767890,101767890,68638184,126100166,122531294,167273930,187077190],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258719,3258719,3410503,3886331,2975266,2975266,2975266,2975266,3886331,3886331,3886331,3886331,5857436,3097997,3197924,2283374,2029626]⟩,
⟨58946,111600346139,16192107561,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380764,132206956,122380764,122380764,119210177,101767890,135663458,135663458,135663458,135663458,101767890,101767890,101767890,101767890,69987077,126100167,122531294,167535560,187077190],[3863766,3863766,3863766,3863766,3863766,3202139,3202138,2945570,3202138,3202138,3290913,3886331,2869664,2869664,2869664,2869664,3886331,3886331,3886331,3886331,5736426,3097997,3197924,2279017,2029626]⟩,
⟨51784,111479327304,11012003001,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767891,101767890,101767890,101767890,67414494,126100166,123094142,167036585,187077190],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3097997,3182164,2287326,2029626]⟩,
⟨46746,111479327304,8497612676,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912827,118912827,132206956,118912827,118912827,130216219,101767890,148188544,148188544,148188544,148188544,101767890,101767890,101767891,101767891,73500467,126100166,122531294,168217013,187077190],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,2989288,3886331,2601208,2601208,2601208,2601208,3886331,3886331,3886331,3886331,5456738,3097997,3197924,2267668,2029626]⟩,
⟨49416,111479327304,10380710037,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912827,118912827,132206956,118912827,118912827,120413106,101767890,137032414,137032414,137032414,137032414,101767890,101767891,101767891,101767891,70371080,126100166,122531294,167610041,187077190],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,3257232,3886331,2839602,2839602,2839602,2839602,3886331,3886331,3886331,3886331,5705857,3097997,3197924,2277776,2029626]⟩,
⟨48940,111479327304,11014048696,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67414494,126100166,122531294,167036585,187077190],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3097997,3197924,2287326,2029626]⟩,
⟨54848,111496267462,13177112266,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,119531070,101767890,136028640,136028640,136028640,136028640,101767890,101767890,101767890,101767890,70089513,126100166,122531294,167555429,187077190],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,3281928,3886331,2861645,2861645,2861645,2861645,3886331,3886331,3886331,3886331,5728271,3097997,3197924,2278686,2029626]⟩,
⟨50132,111479327304,10524038919,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,153361619,115997570,115997570,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767891,101767891,67414494,126100166,125948969,167036585,187077190],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2515059,3380864,3380864,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5968510,3097997,3102231,2287326,2029626]⟩,
⟨63174,113779519627,22602445679,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,164774907,131479951,131479951,124755985,114224057,141974693,141974693,141974693,141974693,114224057,114224057,114224057,114224057,71757431,130849246,127792861,167878936,187077190],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2324991,2961536,2961536,3135634,3436949,2731068,2731068,2731068,2731068,3436949,3436949,3436949,3436949,5595494,2975386,3050603,2273298,2029626]⟩]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 116849659764332969 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 ![5000000000000,1490000000000,0,0] 116849659764332969 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 116849659764332969 ≤ 119340255938197501 := by decide +kernel
end pk1_10_10_2_0_v

namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1071629732269,3106435072,0,28702667],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11788624740,0,25636572],
![0,29708484911,8109578103,452459763],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2130875119562,321967579985,0,1763182562],
![7503772008566,1003664090341,72005623717,0],
![43648849150788,0,0,0],
![0,0,40021885514,0],
![22585089037193,0,29333600066,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029156531,131126583851,26000402165,382310186]
  | some i => match i.val with
    | 1 => ![440665622100,122853057597,18476543894,406538938]
    | 3 => ![415912114209,122853057597,18476543894,432250768]
    | 4 => ![415912114209,122853057597,18476543894,432250768]
    | 5 => ![1139911003261,120576763430,18446523000,647495199]
    | 7 => ![1312168495160,120436140410,18446523000,647495199]
    | 9 => ![1160005452908,120615694729,18446523000,647495199]
    | 10 => ![1206201158511,120705194441,18716751662,636076773]
    | 12 => ![1041577865404,120436140410,20260277424,647495199]
    | 13 => ![1376475039747,120436140410,18446523000,647495199]
    | 15 => ![1109179445574,120436140410,18446523000,647495199]
    | 16 => ![1104260660808,120507694399,18446523000,647495199]
    | 17 => ![1198454511358,120601068924,18446523000,647495199]
    | 18 => ![1007548957570,120436140410,20140658158,647495199]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,122797012397,18467156546,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,98281421,98281421,132901272,98281421,98281421,86361838,95481129,98281421,98281421,98281421,98281421,95481129,95481129,95481129,95481129,60738826,114243557,116175691,166063633,186574215],[5986083,5986083,5986083,5986083,5986083,4033717,4033717,2930323,4033717,4033717,4611682,4152095,4033717,4033717,4033717,4033717,4152095,4152095,4152095,4152095,6644697,3436271,3375877,2303529,2035701]⟩,
⟨66736,122797012397,18467156546,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,96907750,96907750,131043724,96907750,96907750,85154766,95481129,96907750,96907750,96907750,96907750,95481129,95481129,95481129,95481129,60353500,113994462,116175691,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,4091787,4091787,2971115,4091787,4091787,4683474,4152095,4091787,4091787,4091787,4091787,4152095,4152095,4152095,4152095,6689122,3444932,3375877,2304774,2035701]⟩,
⟨66736,122797012397,18467156546,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,96907750,96907750,131043724,96907750,96907750,85154766,95481129,96907750,96907750,96907750,96907750,95481129,95481129,95481129,95481129,60353500,113994462,116175691,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,4091787,4091787,2971115,4091787,4091787,4683474,4152095,4091787,4091787,4091787,4091787,4152095,4152095,4152095,4152095,6689122,3444932,3375877,2304774,2035701]⟩,
⟨53888,120521742216,10634636145,0,0,0,0,[109557461,109557461,109557461,109557461,109557461,122726252,122726253,134582654,122726253,122726253,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,67595805,118676259,116175691,167393605,186574215],[3599209,3599209,3599209,3599209,3599209,3192465,3192465,2893399,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5952053,3305863,3375877,2281381,2035701]⟩,
⟨49888,120381182456,8617105491,0,0,0,0,[126113253,126113253,126113253,126113253,126113253,118698348,118698349,134582654,118698349,118698349,116241853,95481129,132285448,132285448,132285448,132285448,95481128,95481128,95481128,95481128,70277239,119559449,116175691,167913692,186574215],[3097631,3097631,3097631,3097631,3097631,3305244,3305244,2893399,3305244,3305244,3374024,4152095,2943847,2943847,2943847,2943847,4152095,4152095,4152095,4152095,5713327,3281134,3375877,2272720,2035701]⟩,
⟨53272,120560656003,11756551803,0,0,0,0,[111488763,111488763,111488763,111488763,111488763,123841372,123841373,134582654,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,67908605,118878469,116175691,167454275,186574215],[3532057,3532057,3532057,3532057,3532057,3161242,3161242,2893399,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5923660,3300201,3375877,2280370,2035701]⟩,
⟨58946,120650115454,14189315384,0,0,0,0,[115928660,115928660,115928660,115928660,115928660,126404937,126404937,136554239,126404937,126404937,111074531,96452737,126404937,126404937,126404937,126404937,96452737,96452737,96452737,96452737,68627707,119343333,116494214,167593751,186574215],[3382794,3382794,3382794,3382794,3382794,3089464,3089464,2850103,3089464,3089464,3546460,4111022,3089464,3089464,3089464,3089464,4111022,4111022,4111022,4111022,5858387,3287185,3366959,2278048,2035701]⟩,
⟨51784,120381182456,9025809484,0,0,0,0,[100106606,100106606,100106606,100106606,100106606,117269396,117269396,147817977,117269396,117269396,103046950,95481128,117269396,117269396,117269396,117269396,95481128,95481128,95481128,95481128,66065112,117686740,118313945,167096713,186574215],[3956559,3956559,3956559,3956559,3956559,3345254,3345254,2607379,3345254,3345254,3832260,4152095,3345254,3345254,3345254,3345254,4152095,4152095,4152095,4152095,6090993,3333568,3316007,2286325,2035701]⟩,
⟨46746,120381182456,6578459610,0,0,0,0,[132293795,132293795,132293795,132293795,132293795,118698348,118698348,134582654,118698348,118698348,119377653,95481128,135854049,135854049,135854049,135854049,95481128,95481128,95481128,95481128,71278261,119559449,116175691,168107849,186574215],[2943663,2943663,2943663,2943663,2943663,3305244,3305244,2893399,3305244,3305244,3286224,4152095,2865479,2865479,2865479,2865479,4152095,4152095,4152095,4152095,5633639,3281134,3375877,2269486,2035701]⟩,
⟨49416,120381182456,8463258446,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,118698348,118698348,134582654,118698348,118698348,106343425,95481128,121020849,121020849,121020849,121020849,95481128,95481128,95481128,95481128,67117425,118367010,116175691,167300819,186574215],[3701908,3701908,3701908,3701908,3701908,3305244,3305244,2893399,3305244,3305244,3710963,4152095,3240215,3240215,3240215,3240215,4152095,4152095,4152095,4152095,5995475,3314521,3375877,2282926,2035701]⟩,
⟨48940,120452704256,9147487432,0,0,0,0,[106131088,106131088,106131088,106131088,106131088,120747889,120747889,134582654,120747889,120747889,106103570,95481128,120747889,120747889,120747889,120747889,95481128,95481128,95481128,95481128,67040858,118317513,116175691,167285968,186574215],[3718346,3718346,3718346,3718346,3718346,3247858,3247858,2893399,3247858,3247858,3719303,4152095,3247858,3247858,3247858,3247858,4152095,4152095,4152095,4152095,6002425,3315907,3375877,2283173,2035701]⟩,
⟨54848,120546036776,11161020684,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,134582654,123422442,123422442,110696776,95481128,125975045,125975045,125975045,125975045,95481128,95481128,95481128,95481128,68507118,119265379,116175691,167570362,186574215],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2893399,3172972,3172972,3559594,4152095,3101501,3101501,3101501,3101501,4152095,4152095,4152095,4152095,5869333,3289367,3375877,2278437,2035701]⟩,
⟨50132,120381182456,8582469443,0,0,0,0,[96836056,96836056,96836056,96836056,96836056,115381004,115381004,146945236,115381004,115381004,101387582,95481128,115381004,115381004,115381004,115381004,95481128,95481128,95481128,95481128,65535402,117344309,118172948,166993971,186574215],[4094817,4094817,4094817,4094817,4094817,3398128,3398128,2621913,3398128,3398128,3902408,4152095,3398128,3398128,3398128,3398128,4152095,4152095,4152095,4152095,6139369,3343156,3319955,2288036,2035701]⟩,
⟨72374,131066816822,25987547499,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,139880317,139880317,189153474,139880317,139880317,122915615,122521760,139880317,139880317,139880317,139880317,122521760,122521760,122521760,122521760,72407663,121786890,125040426,168326907,186574215],[2790530,2790530,2790530,2790530,2790530,2777061,2777061,2004548,2777061,2777061,3187163,3198191,2777061,2777061,2777061,2777061,3198191,3198191,3198191,3198191,5543732,3218767,3127669,2265838,2035701]⟩]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 122225421308004805 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 ![5000000000000,1490000000000,0,0] 122225421308004805 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 122225421308004805 ≤ 124825772581309140 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,22807651],
![1104313912991,3900808483,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![788352007444,82393467617,1943393447,477580867],
![3676506730,0,9146474830,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1736994525401,484656977134,80535863194,523779497],
![9054686757311,0,0,990351383],
![41829765473686,0,0,0],
![0,567441483257,28623774186,0],
![22631663387959,232496228951,29403630391,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029233387,126172256347,26947900132,382307510]
  | some i => match i.val with
    | 1 => ![440665607419,121655671148,18746772573,406538938]
    | 3 => ![415912191065,121655671148,18746772573,432250768]
    | 4 => ![415912191065,121655671148,18746772573,432250768]
    | 5 => ![1107226622666,119782390017,18716751852,523298519]
    | 7 => ![1294133157146,119782390017,18716751852,523298519]
    | 9 => ![1127321403522,119821321317,18716751852,523298519]
    | 10 => ![1173517109125,119910821030,18716751852,523298519]
    | 12 => ![1010760479088,119782390017,20132704854,559207940]
    | 13 => ![1376152096297,119782390017,18716751852,523298519]
    | 15 => ![1109179430892,119782390017,18716751852,523298519]
    | 16 => ![1091439214772,119782390017,18716751852,523298519]
    | 17 => ![1198454496677,119806695511,18716751852,523298519]
    | 18 => ![1010760479088,119782390017,21754238745,559207940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,135353936,100095183,100095183,126398273,95676211,143843649,143843649,143843649,143843649,95676211,95676211,95676211,95676211,67388104,133850054,130061845,166528777,187077190],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2876462,3957042,3957042,3089651,4143848,2690025,2690025,2690025,2690025,4143848,4143848,4143848,4143848,5970905,2909487,2992678,2295783,2029626]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841801,64841802,64841801,64841801,64841801,98721512,98721512,133496387,98721512,98721512,125191202,94762528,142469978,142469978,142469978,142469978,94762528,94762528,94762528,94762528,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,3123448,4182473,2720191,2720191,2720191,2720191,4182473,4182473,4182473,4182473,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,125191202,94762528,142469978,142469978,142469978,142469978,94762528,94762528,94762528,94762528,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,3123448,4182473,2720191,2720191,2720191,2720191,4182473,4182473,4182473,4182473,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726252,136554239,122726252,122726252,146284644,107168382,166474718,166474718,166474718,166474718,107168382,107168382,107168382,107168382,73736308,133850054,130061845,167760067,187077190],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2850103,3192465,3192465,2636420,3682279,2296683,2296683,2296683,2296683,3682279,3682279,3682279,3682279,5437963,2909487,2992678,2275278,2029626]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841,124379841,124379841,124379841,124379841,122726252,122726252,136554239,122726252,122726252,150733211,107168382,176846817,176846817,176846817,176846817,107168382,107168382,107168382,107168382,76645768,133850054,130061845,168324383,187077190],[3146165,3146165,3146165,3146165,3146165,3192465,3192465,2850103,3192465,3192465,2558831,3682279,2153190,2153190,2153190,2153190,3682279,3682279,3682279,3682279,5226006,2909487,2992678,2265880,2029626]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841372,136554239,123841372,123841372,147264522,107168382,167589838,167589838,167589838,167589838,107168382,107168382,107168382,107168382,74049108,133850054,130061845,167820738,187077190],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2850103,3161242,3161242,2616596,3682279,2278113,2278113,2278113,2278113,3682279,3682279,3682279,3682279,5413063,2909487,2992678,2274268,2029626]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,149517178,107168382,170153403,170153403,170153403,170153403,107168382,107168382,107168382,107168382,74768209,133850054,130061845,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,2579082,3682279,2235421,2235421,2235421,2235421,3682279,3682279,3682279,3682279,5355886,2909487,2992678,2271945,2029626]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,146887212,117372997,117372997,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72234675,133850054,131731205,167468812,187077190],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2623187,3342353,3342353,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5557503,2909487,2956018,2280128,2029626]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741,132262741,132262741,132262741,132262741,122726253,122726253,136554239,122726253,122726253,150733211,107168382,170456466,181398347,181398347,170456466,107168382,107168382,107168382,107168382,77922510,133850054,130061845,168572018,187077190],[2944345,2944345,2944345,2944345,2944345,3192465,3192465,2850103,3192465,3192465,2558831,3682279,2230374,2098216,2098216,2230374,3682279,3682279,3682279,3682279,5137688,2909487,2992678,2261756,2029626]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122726252,122726252,136554239,122726252,122726252,146379860,107168382,166583076,166583076,166583076,166583076,107168382,107168382,107168383,107168383,73766703,133850054,130061845,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3192465,3192465,2850103,3192465,3192465,2634329,3682279,2294879,2294879,2294879,2294879,3682279,3682279,3682279,3682279,5435544,2909487,2992678,2275180,2029626]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824,104898824,104898824,104898824,104898824,121850151,121850151,136554239,121850151,121850151,145514796,107168382,165598617,165598617,165598617,165598617,107168382,107168382,107168382,107168382,73490554,133850054,130061845,167712401,187077190],[3761192,3761192,3761192,3761192,3761192,3216995,3216995,2850103,3216995,3216995,2653326,3682279,2311273,2311273,2311273,2311273,3682279,3682279,3682279,3682279,5457527,2909487,2992678,2276072,2029626]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,136554239,123422442,123422442,150733211,107168382,171537273,171537273,171537273,171537273,107168382,107168382,107168382,107168382,75156396,133850054,130061845,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2850103,3172972,3172972,2558831,3682279,2217320,2217320,2217320,2217320,3682279,3682279,3682279,3682279,5329034,2909487,2992678,2270691,2029626]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,158717900,117372997,117372997,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168383,107168383,107168383,72234675,133850054,133642531,167468812,187077190],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2425860,3342353,3342353,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5557503,2909487,2914045,2280128,2029626]⟩,
⟨72374,126114718013,26934619237,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,191606137,141694079,141694079,162952050,123345315,185442545,185442545,185442545,170456466,123345315,123345315,123345315,123345315,79056941,141642482,139724888,168792051,187077190],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,1974924,2737230,2737230,2355347,3175132,2049369,2049369,2049369,2230374,3175132,3175132,3175132,3175132,5059213,2738363,2780474,2258092,2029626]⟩]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 126779784825876162 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 ![5000000000000,1490000000000,0,0] 126779784825876162 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 126779784825876162 ≤ 129371106967098186 := by decide +kernel
end pk1_10_2_0_0_v

namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,0,0,45545029],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698929951986,14649115878,10097525790,0],
![1913184010,60807541765,0,479407738],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,260797050790,0,549056436],
![8449444451232,237562054692,76668435292,1039325316],
![0,0,0,0],
![42599908295892,571037218321,35017106136,0],
![22635021387257,233435758444,29399080132,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029233387,133581083066,25530987694,382310347]
  | some i => match i.val with
    | 1 => ![440665607419,128430738193,17217761270,406538938]
    | 3 => ![415912191065,129307731381,17217761270,432250768]
    | 4 => ![415912191065,129307731381,17217761270,432250768]
    | 5 => ![1119084898267,112382615572,17187740550,598533134]
    | 7 => ![1263679483804,112382615572,17187740550,598533134]
    | 9 => ![1135584736705,112410473137,17187740550,598533134]
    | 10 => ![1173517109125,112565159854,17187740550,598533134]
    | 12 => ![1045540524820,112382615572,18022224241,598530733]
    | 13 => ![1377980369943,112382615572,17187740550,598533134]
    | 15 => ![1109179430892,112382615572,17187740550,598533134]
    | 16 => ![1163984914287,112484552643,17187740550,598533134]
    | 17 => ![1198454496677,112400007538,17187740550,598533134]
    | 18 => ![1068084675001,112616318460,19320101410,538846091]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128372183885,17208940183,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,84037095,84037095,93311459,84037095,84037095,94717737,86721645,131272764,131272764,131272764,131272764,86721645,86721645,86721645,86721645,64796372,126100166,122531294,166528777,187077190],[5986083,5986083,5986083,5986083,5986083,4749949,4749949,4255234,4749949,4749949,4184366,4590283,2966086,2966086,2966086,2966086,4590283,4590283,4590283,4590283,6215241,3097997,3197924,2295783,2029626]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100167,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,128372183885,17208940183,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,112331280479,12451561890,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,124804219,112399742,112399742,115182346,98102844,159635411,159635411,159635411,159635411,98102845,98102845,98102845,98102845,71329163,126100166,122531294,167795870,187077190],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3134283,3500381,3500381,3403690,4041266,2410580,2410580,2410580,2410580,4041266,4041266,4041266,4041266,5629587,3097997,3197924,2274682,2029626]⟩,
⟨49888,112331280479,10361101764,0,0,0,0,[121452922,121452922,121452922,121452922,121452922,112399742,112399742,125398593,112399742,112399742,122233256,98102844,169407524,169407524,169407524,169407524,98102844,98102844,98102844,98102844,73579981,126100166,122531294,168232436,187077190],[3228118,3228118,3228118,3228118,3228118,3500381,3500381,3117641,3500381,3500381,3206269,4041266,2247842,2247842,2247842,2247842,4041266,4041266,4041266,4041266,5450408,3097997,3197924,2267412,2029626]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,125398593,113514862,113514862,115986943,98102844,160750531,160750531,160750531,160750531,98102844,98102844,98102844,98102844,71586010,126100166,122531294,167845687,187077190],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3117641,3461608,3461608,3381162,4041266,2392010,2392010,2392010,2392010,4041266,4041266,4041266,4041266,5609141,3097997,3197924,2273852,2029626]⟩,
⟨58946,112513742644,15989965019,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,125398593,116078427,116078427,117836642,98102844,163314096,163314096,163314096,163314096,98102844,98102844,98102844,98102844,72176477,126100166,122531294,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3117641,3378600,3378600,3329371,4041266,2349318,2349318,2349318,2349318,4041266,4041266,4041266,4041266,5562136,3097997,3197924,2271945,2029626]⟩,
⟨51784,112331280479,10821914099,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,111596082,98102844,154665077,154665077,154665077,154665077,98102845,98102845,98102845,98102845,70184342,126100166,123514912,167573821,187077190],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,3528325,4041266,2493352,2493352,2493352,2493352,4041266,4041266,4041266,4041266,5720722,3097997,3170383,2278380,2029626]⟩,
⟨46746,112331280479,8313939889,0,0,0,0,[125398593,125398593,125398593,125398593,125398593,112399742,112399742,125398593,112399742,112399742,127806945,98102844,177132302,177132302,177132302,177132302,98102844,98102844,98102845,98102844,75359236,126100166,122531294,168577538,187077190],[3117641,3117641,3117641,3117641,3117641,3500381,3500381,3117641,3500381,3500381,3050208,4041266,2149742,2149742,2149742,2149742,4041266,4041266,4041266,4041266,5315002,3097997,3197924,2261664,2029626]⟩,
⟨49416,112331280479,10197200090,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,124060902,111730305,111730305,114699324,98102844,158965974,158965974,158965974,158965974,98102845,98102845,98102845,98102845,71174971,126100166,122531294,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3155096,3523658,3523658,3420424,4041266,2421728,2421728,2421728,2421728,4041266,4041266,4041266,4041266,5641862,3097997,3197924,2275180,2029626]⟩,
⟨48940,112433171694,10815638555,0,0,0,0,[111871235,111871235,111871235,111871235,111871235,115434225,115434225,125398593,115434225,115434225,117371828,98102845,162669894,162669894,162669894,162669894,98102845,98102845,98102845,98102845,72028098,126100166,122531294,167931434,187077190],[3518758,3518758,3518758,3518758,3518758,3396638,3396638,3117641,3396638,3396638,3342386,4041266,2360046,2360046,2360046,2360046,4041266,4041266,4041266,4041266,5573948,3097997,3197924,2272424,2029626]⟩,
⟨54848,112348664622,12987216736,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,125398593,113095932,113095932,119052676,98102844,164999442,164999442,164999442,164999442,98102844,98102844,98102844,98102844,72564664,126100166,122531294,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3117641,3476175,3476175,3295323,4041266,2321251,2321251,2321251,2321251,4041266,4041266,4041266,4041266,5531234,3097997,3197924,2270691,2029626]⟩,
⟨50132,112564878237,10287271130,0,0,0,0,[102654210,102654210,102654210,102654210,102654210,108953018,108953018,120977112,108953018,108953018,112695418,103181646,156188687,156188687,156188687,156188687,103181646,103181646,103181646,103181646,70535276,127161771,125045094,167641888,187077190],[3848863,3848863,3848863,3848863,3848863,3620226,3620226,3241440,3620226,3620226,3490101,3826566,2467979,2467979,2467979,2467979,3826566,3826566,3826566,3826566,5692785,3068273,3127539,2277246,2029626]⟩,
⟨72374,133520211886,25518344194,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,134698307,134698307,149563661,134698307,134698307,131271514,120189544,181933976,181933976,181933976,181933976,120189544,120189544,120189544,120189544,76465209,133892594,132326469,168792051,187077190],[2790530,2790530,2790530,2790530,2790530,2890859,2890859,2578307,2890859,2890859,2966113,3263491,2091747,2091747,2091747,2091747,3263491,3263491,3263491,3263491,5238496,2908553,2942946,2258092,2029626]⟩]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 122954746874753240 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 ![5000000000000,1490000000000,0,0] 122954746874753240 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 122954746874753240 ≤ 125552407875002668 := by decide +kernel
end pk1_14_10_0_0_v

namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849920281185,0,0,17122283],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22611502661,33010577269,8944865183,544374038],
![0,19175325367,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,306167341770,72560731129,1699122177],
![7502453568696,788983145149,0,0],
![43648849150788,0,0,0],
![0,0,40102161390,0],
![22586407477063,231094379368,29717558113,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746114960,116513185161,22096962026,461888995]
  | some i => match i.val with
    | 1 => ![440665622099,131070937896,16621915479,406538938]
    | 3 => ![415912114208,131070937896,16621915479,431587658]
    | 4 => ![415912114208,131070937896,16621915479,431587658]
    | 5 => ![757384670435,112287349832,16591894585,642468243]
    | 7 => ![981363758788,112240586535,16591894585,642468243]
    | 9 => ![778207448659,112323501911,16591894585,642468243]
    | 10 => ![829016895545,112373984679,16591894585,642468243]
    | 12 => ![700030533835,112240586535,16983731952,642468243]
    | 13 => ![1018360465801,112240586535,16591894585,642468243]
    | 15 => ![823398597385,112240586535,16591894585,642468243]
    | 16 => ![682247260545,112456870859,16591894585,649502925]
    | 17 => ![835597355831,112299476935,16591894585,642468243]
    | 18 => ![687028269696,112240586535,19747399697,644695762]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,114243557,115628492,166063633,186574215],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3436271,3391198,2303529,2035701]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994463,115628492,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3391198,2304774,2035701]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,115628492,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3391198,2304774,2035701]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,79480085,91816082,110154346,110154346,110154346,110154346,91816082,91816082,91816082,91816082,64814475,116878265,115628492,166854141,186574215],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,5029942,4330763,3578455,3578455,3578455,3578455,4330763,4330763,4330763,4330763,6213383,3356205,3391198,2290365,2035701]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,90402036,91816082,125291476,125291476,125291476,125291476,91816082,91816082,91816082,91816082,68301022,118996312,115628492,167530388,186574215],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,4402185,4330763,3120640,3120640,3120640,3120640,4330763,4330763,4330763,4330763,5888040,3296901,3391198,2279103,2035701]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,80495474,91816083,111561611,111561611,111561611,111561611,91816083,91816083,91816083,91816083,65138611,117087803,115628492,166917010,186574215],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,4960590,4330763,3529524,3529524,3529524,3529524,4330763,4330763,4330763,4330763,6180105,3350338,3391198,2289318,2035701]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,82973108,91816082,114995454,114995454,114995454,114995454,91816082,91816082,91816082,91816082,65929531,117599094,115628492,167070416,186574215],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,4813230,4330763,3410127,3410127,3410127,3410127,4330763,4330763,4330763,4330763,6103299,3336023,3391198,2286763,2035701]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,76683307,91816082,106278189,106278189,106278189,106278189,91816083,91816083,91816083,91816083,63921676,116301114,116090356,166680975,186574215],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,5223409,4330763,3713231,3713231,3713231,3713231,4330763,4330763,4330763,4330763,6305041,3372365,3378266,2293248,2035701]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714414,106714414,121051310,106714414,106714414,92206133,91816082,127791839,127791839,127791839,127791839,91816082,91816082,91816082,91816082,68876932,118996312,115628492,167642090,186574215],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,4311062,4330763,3050631,3050631,3050631,3050631,4330763,4330763,4330763,4330763,5835765,3296901,3391198,2277243,2035701]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[101608375,101608375,101608375,101608375,101608375,106714414,106714414,121051310,106714414,106714414,82699147,91816082,114615762,114615762,114615762,114615762,91816083,91816082,91816082,91816082,65842076,117542559,115628492,167053453,186574215],[3893074,3893074,3893074,3893074,3893074,3698063,3698063,3239362,3698063,3698063,4829524,4330763,3423329,3423329,3423329,3423329,4330763,4330763,4330763,4330763,6111237,3337605,3391198,2287045,2035701]⟩,
⟨48940,112405502363,10821394080,0,0,0,0,[84190090,84190090,84190090,84190090,84190090,103548187,103548187,114975802,103548187,103548187,75816129,91816082,105076336,105076336,105076336,105076336,91816082,91816083,91816083,91816083,63644853,116122161,115628492,166627283,186574215],[4740849,4740849,4740849,4740849,4740849,3811071,3811071,3410810,3811071,3811071,5283397,4330763,3755020,3755020,3755020,3755020,4330763,4330763,4330763,4330763,6333461,3377376,3391198,2294143,2035701]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,83294000,91816082,115440190,115440190,115440190,115440190,91816082,91816082,91816082,91816082,66031967,117665314,115628492,167090284,186574215],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,4794145,4330763,3396471,3396471,3396471,3396471,4330763,4330763,4330763,4330763,6094001,3334168,3391198,2286432,2035701]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[84780052,84780052,84780052,84780052,84780052,103871289,103871289,115334562,103871289,103871289,76049259,91816082,105399439,105399439,105399439,105399439,91816083,91816083,91816083,91816083,63719273,116170270,119348287,166641717,186574215],[4705761,4705761,4705761,4705761,4705761,3797412,3797412,3399428,3797412,3797412,5267270,4330763,3743786,3743786,3743786,3743786,4330763,4330763,4330763,4330763,6325821,3376029,3287046,2293902,2035701]⟩,
⟨63174,116459991940,22085913915,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,88518916,107199618,122681591,122681591,122681591,122681591,107199618,107199618,107199618,107199618,67699885,118743542,122083210,167413792,186574215],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,4497299,3681193,3193715,3193715,3193715,3193715,3681193,3681193,3681193,3681193,5942605,3303979,3210470,2281045,2035701]⟩]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 112174064643694728 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 ![5000000000000,1490000000000,0,0] 112174064643694728 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 112174064643694728 ≤ 114666976483326590 := by decide +kernel
end pk1_14_10_10_0_v

namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228790756897,0,0,39971203],
![0,0,0,2898047],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![961047699770,84989947454,0,0],
![1875397879,0,8167645578,500553686],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2273326796463,255095254202,0,1470940447],
![8449482237363,243361714384,77733616097,0],
![42599908295892,0,0,71458930],
![0,804472976764,60727924364,0],
![22635021387257,0,3688261904,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029233388,109629128195,30111716070,382309889]
  | some i => match i.val with
    | 1 => ![440665607420,124599244967,18082460676,406538938]
    | 3 => ![415912191066,125476238157,18082460676,432250768]
    | 4 => ![415912191066,125476238157,18082460676,432250768]
    | 5 => ![1072235717319,102751462655,18052439957,626045341]
    | 7 => ![1234465856935,102751462655,18052439957,626045341]
    | 9 => ![1068997155779,102876099305,18052439957,626045341]
    | 10 => ![1173517109126,103162628251,18079069658,626045341]
    | 12 => ![998784691806,102751462655,18802071935,605057228]
    | 13 => ![1376946335465,102751462655,18052439957,626045341]
    | 15 => ![1109179430893,102751462655,18052439957,626045341]
    | 16 => ![1122958387449,103366460719,18052439957,626045341]
    | 17 => ![1198454496678,102829275506,18052439957,626045341]
    | 18 => ![1138330666276,103506153648,22147732813,511422195]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,75466498,75466498,69653538,75466498,75466498,92126086,84348781,153603424,153603424,153603424,153603424,84348781,84348781,84348781,84348781,64796372,126100166,122531294,166528777,187077190],[5986083,5986083,5986083,5986083,5986083,5307582,5307582,5765273,5307582,5307582,4315105,4731411,2511032,2511032,2511032,2511032,4731411,4731411,4731411,4731411,6215241,3097997,3197924,2295783,2029626]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,126100166,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,90919014,83243610,151590853,151590853,151590853,151590853,83243610,83243610,83243610,83243610,64411046,126100166,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,4376073,4797142,2544548,2544548,2544548,2544548,4797142,4797142,4797142,4797142,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,97630684,104400062,104400062,110306180,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70599892,126100166,122531294,167654421,187077190],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4061226,3778535,3778535,3573176,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5687642,3097997,3197924,2277037,2029626]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210,118645210,118645210,118645210,118645210,104400062,104400062,109804656,104400062,104400062,118217065,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,73125235,126100166,122531294,168144233,187077190],[3306732,3306732,3306732,3306732,3306732,3778535,3778535,3590614,3778535,3778535,3318720,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5486609,3097997,3197924,2268880,2029626]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905,102741905,102741905,102741905,102741905,105515182,105515183,97387662,105515182,105515182,110148260,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,70549480,126100166,122531294,167644643,187077190],[3845156,3845156,3845156,3845156,3845156,3739761,3739761,4071499,3739761,3739761,3578667,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5691655,3097997,3197924,2277200,2029626]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,108078747,108078748,105230963,108078748,108078748,115244990,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72176477,126100166,122531294,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3650625,3650625,3749644,3650625,3650625,3401936,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5562136,3097997,3197924,2271945,2029626]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731,95993731,95993731,95993731,95993731,99806624,99806624,92118817,99806624,99806624,106724462,95976096,177943551,177943551,177943551,177943551,95976096,95976096,95976096,95976096,69456522,126100166,123415251,167432654,187077190],[4130426,4130426,4130426,4130426,4130426,3969241,3969241,4315473,3969241,3969241,3697714,4131171,2139944,2139944,2139944,2139944,4131171,4131171,4131171,4131171,5783156,3097997,3173173,2280731,2029626]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428,131707428,131707428,131707428,131707428,104400062,104400062,120496567,104400062,104400062,125164877,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,75343142,126100166,122531294,168574416,187077190],[2956540,2956540,2956540,2956540,2956540,3778535,3778535,3254895,3778535,3778535,3124185,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5316115,3097997,3197924,2261716,2029626]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,104400062,104400062,100402980,104400062,104400062,112107673,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,71174971,126100166,122531294,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3778535,3778535,3944031,3778535,3778535,3510537,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5641862,3097997,3197924,2275180,2029626]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138,107928138,107928138,107928138,107928138,109902430,109902430,101436972,109902430,109902430,112779581,94272983,177080332,177080332,177080332,177080332,94272983,94272983,94272983,94272983,71389460,126100166,122531294,167807565,187077190],[3655861,3655861,3655861,3655861,3655861,3587214,3587214,3900320,3587214,3587214,3487174,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5624787,3097997,3197924,2274487,2029626]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,107102304,105096252,105096252,116461024,94272982,177080332,177080332,177080332,177080332,94272982,94272982,94272982,94272982,72564664,126100166,122531294,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3684576,3754328,3754328,3367888,4206668,2150370,2150370,2150370,2150370,4206668,4206668,4206668,4206668,5531234,3097997,3197924,2270691,2029626]⟩,
⟨50132,103458811614,12273380846,0,0,0,0,[109405579,109405579,109405579,109405579,109405579,111152258,111152258,102590530,111152258,111152258,113529185,103945026,189289184,189289184,189289184,189289184,103945026,103945026,103945026,103945026,71628752,129239653,127358831,167853977,187077190],[3604490,3604490,3604490,3604490,3604490,3543757,3543757,3851555,3543757,3543757,3461110,3794356,2002909,2002909,2002909,2002909,3794356,3794356,3794356,3794356,5605738,3010733,3062755,2273714,2029626]⟩,
⟨72374,109579031753,30097011939,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,136413246,136413246,125905739,136413246,136413246,128679863,117816680,214550172,214550172,214550172,202924354,117816680,117816680,117816680,117816680,76465209,133892594,136706607,168792051,187077190],[2790530,2790530,2790530,2790530,2790530,2853199,2853199,3103441,2853199,2853199,3025767,3329930,1742481,1742481,1742481,1838221,3329930,3329930,3329930,3329930,5238496,2908553,2846757,2258092,2029626]⟩]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 121565291365482343 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 ![5000000000000,1490000000000,0,0] 121565291365482343 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 121565291365482343 ≤ 124162990110268930 := by decide +kernel
end pk1_14_14_0_0_v

namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![479784449328,0,0,39898300],
![0,0,0,4694114],
![0,591635448,0,0],
![0,0,0,0],
![0,0,0,0],
![352566163035,60673866197,6319598800,580192772],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,304897676066,0,565389649],
![7502453568695,1021873900209,73038221073,1070443665],
![43648849150788,0,0,0],
![0,0,66718804269,0],
![22586407477063,0,3688606095,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746114962,105367587394,24244738465,461888995]
  | some i => match i.val with
    | 1 => ![440665622101,124158180373,18182001057,406538938]
    | 3 => ![415912114210,124158180373,18182001057,431587658]
    | 4 => ![415912114210,124158180373,18182001057,431587658]
    | 5 => ![757384670437,102634277536,18151980163,632959775]
    | 7 => ![1016492115869,102634277536,18151980163,632959775]
    | 9 => ![775183841758,102662533887,18151980163,632959775]
    | 10 => ![829016895547,102712847446,18178610038,632959775]
    | 12 => ![714835907063,102634277536,18151980163,632959775]
    | 13 => ![1061835620732,102634277536,18151980163,632959775]
    | 15 => ![859358289040,102634277536,18151980163,632959775]
    | 16 => ![672401079584,104547133039,18151980163,659403026]
    | 17 => ![835597355833,102643756042,18151980163,632959775]
    | 18 => ![705163627851,102634277536,18679280768,632956538]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124101548067,18172746208,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,79299382,79299382,73191187,79299382,79299382,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,114243557,114935772,166063633,186574215],[6596965,6596965,6596965,6596965,6596965,5042442,5042442,5481358,5042442,5042442,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3436271,3412202,2303529,2035701]⟩,
⟨66736,124101548067,18172746208,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,77286811,77286811,71333638,77286811,77286811,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,113994462,114935772,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,5181662,5181662,5629231,5181662,5181662,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3444932,3412202,2304774,2035701]⟩,
⟨66736,124101548067,18172746208,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,77286811,77286811,71333638,77286811,77286811,63546279,76956848,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,113994462,114935772,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,5181662,5181662,5629231,5181662,5181662,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3444932,3412202,2304774,2035701]⟩,
⟨53888,102587327713,14613105306,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,100586637,100586638,92838748,100586637,100586637,77520718,87986220,129251642,129251642,129251642,129251642,87986220,87986220,87986220,87986220,64814475,116878265,114935772,166854141,186574215],[4247622,4247622,4247622,4247622,4247622,3936267,3936267,4279110,3936267,3936267,5165482,4524205,3010470,3010470,3010470,3010470,4524205,4524205,4524205,4524205,6213383,3356205,3412202,2290365,2035701]⟩,
⟨49888,102587327713,12472110987,0,0,0,0,[125436334,125436334,125436334,125436334,125436334,100586637,100586637,112282502,108644954,108644954,90155649,87986220,150318081,150318081,150318081,150318081,87986220,87986220,87986220,87986220,68847845,118283416,114935772,167636449,186574215],[3116584,3116584,3116584,3116584,3116584,3936267,3936267,3504458,3630937,3630937,4414630,4524205,2565744,2565744,2565744,2565744,4524205,4524205,4524205,4524205,5838406,3316862,3412202,2277337,2035701]⟩,
⟨53272,102615571353,15539607266,0,0,0,0,[95658604,95658604,95658604,95658604,95658604,102033781,102033781,94174423,102033781,102033781,78388666,87986220,130698786,130698786,130698786,130698786,87986220,87986220,87986220,87986220,65091544,117057377,114935772,166907881,186574215],[4144593,4144593,4144593,4144593,4144593,3875091,3875091,4211646,3875091,3875091,5105441,4524205,2978690,2978690,2978690,2978690,4524205,4524205,4524205,4524205,6184937,3351190,3412202,2289470,2035701]⟩,
⟨58946,102665862278,18169386071,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,104054573,104054574,98214122,106410615,106410615,81013741,87986220,135075619,135075619,135075619,135075619,87986220,87986220,87986220,87986220,65929531,117599094,114935772,167070416,186574215],[3863766,3863766,3863766,3863766,3863766,3790547,3790547,4036562,3708627,3708627,4929765,4524205,2882574,2882574,2882574,2882574,4524205,4524205,4524205,4524205,6103299,3336023,3412202,2286763,2035701]⟩,
⟨51784,102587327713,12995997532,0,0,0,0,[88211587,88211587,88211587,88211587,88211587,97127255,97127255,89645832,97127255,97127255,75445899,87986220,125792260,125792260,125792260,125792260,87986220,87986220,87986220,87986220,64152143,116450100,114935772,166725676,186574215],[4512822,4512822,4512822,4512822,4512822,4082507,4082507,4440380,4082507,4082507,5309007,4524205,3106619,3106619,3106619,3106619,4524205,4524205,4524205,4524205,6281381,3368194,3412202,2292504,2035701]⟩,
⟨46746,102587327713,10414640979,0,0,0,0,[131031796,131031796,131031796,131031796,131031796,100586637,100586637,115685148,108644954,108644954,92366755,87986220,154004696,154004696,154004696,154004696,87986220,87986220,87986220,87986220,69553683,118283416,114935772,167773352,186574215],[2971377,2971377,2971377,2971377,2971377,3936267,3936267,3389612,3630937,3630937,4302950,4524205,2504350,2504350,2504350,2504350,4524205,4524205,4524205,4524205,5774337,3316862,3412202,2275057,2035701]⟩,
⟨49416,102587327713,12296038749,0,0,0,0,[106045839,106045839,106045839,106045839,106045839,100586638,100586638,100490985,108644954,108644954,82493291,87986220,137542498,137542498,137542498,137542498,87986220,87986220,87986220,87986220,66401838,117904418,114935772,167162024,186574215],[3721310,3721310,3721310,3721310,3721310,3936267,3936267,3940310,3630937,3630937,4841768,4524205,2828400,2828400,2828400,2828400,4524205,4524205,4524205,4524205,6060428,3327474,3412202,2285237,2035701]⟩,
⟨48940,103096387827,12757792461,0,0,0,0,[82975087,82975087,82975087,82975087,82975087,93677145,93677145,86461474,93677145,93677145,73376641,87986220,122342150,122342150,122342150,122342150,87986220,87986220,87986220,87986220,63491586,116023082,114935772,166597555,186574215],[4813113,4813113,4813113,4813113,4813113,4236763,4236763,4605757,4236763,4236763,5466595,4524205,3203220,3203220,3203220,3203220,4524205,4524205,4524205,4524205,6349196,3380150,3412202,2294638,2035701]⟩,
⟨54848,102596801955,15159719431,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,101072077,101072078,98707940,106945645,106945645,81334634,87986220,135610649,135610649,135610649,135610649,87986220,87986220,87986220,87986220,66031967,117665314,114935772,167090284,186574215],[3829438,3829438,3829438,3829438,3829438,3915745,3915745,4015686,3690023,3690023,4910680,4524205,2870824,2870824,2870824,2870824,4524205,4524205,4524205,4524205,6094001,3334168,3412202,2286432,2035701]⟩,
⟨50132,102587327713,12463458814,0,0,0,0,[87018010,87018010,87018010,87018010,87018010,96340857,96340857,88920008,96340857,96340857,74974245,87986220,125005862,125005862,125005862,125005862,87986220,87986220,87986220,87986220,64001579,116352768,115557309,166696473,186574215],[4573108,4573108,4573108,4573108,4573108,4115751,4115751,4477041,4115751,4115751,5341634,4524205,3128637,3128637,3128637,3128637,4524205,4524205,4524205,4524205,6296838,3370919,3393191,2292990,2035701]⟩,
⟨63174,105319407997,24232724181,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,115657237,115657237,106748504,115657237,115657237,86559549,101235231,144322241,144322241,144322241,144322241,101235231,101235231,101235231,101235231,67699885,118743542,122083210,167413792,186574215],[3371389,3371389,3371389,3371389,3371389,3390393,3390393,3696878,3390393,3390393,4599923,3908848,2679515,2679515,2679515,2679515,3908848,3908848,3908848,3908848,5942605,3303979,3210470,2281045,2035701]⟩]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 110825825415739989 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 ![5000000000000,1490000000000,0,0] 110825825415739989 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 110825825415739989 ≤ 113318352316287307 := by decide +kernel
end pk1_14_14_10_0_v

namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![10543246980,16435973876,0,228172272],
![0,0,0,0],
![0,0,0,0],
![570619178338,36921839146,0,0],
![0,19909180177,1120084686,617135800],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,1326368712395,77340452649,1424673488],
![7503772008565,0,0,0],
![725574217600,0,0,0],
![42926424921293,0,65225919475,0],
![22581939049088,0,3688606095,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029156530,104658632886,31062306076,382310148]
  | some i => match i.val with
    | 1 => ![440665622099,113567320850,20572168388,406538938]
    | 3 => ![415912114208,113801825932,20572168388,433499974]
    | 4 => ![415912114208,113801825932,20572168388,433499974]
    | 5 => ![1072235731999,91035649865,20542147495,583700872]
    | 7 => ![1243886449021,91035649865,20542147495,583700872]
    | 9 => ![1001984979602,91035649865,20542147495,583700872]
    | 10 => ![1173517123804,91555585943,20647808454,578238837]
    | 12 => ![985730342510,91561613381,21900081657,573140531]
    | 13 => ![1373969443708,91035649865,20542147495,583700872]
    | 15 => ![1109179445573,91035649865,20542147495,583700872]
    | 16 => ![1004831389694,92278934587,20542147495,583700872]
    | 17 => ![1198454511357,91864579596,20542147495,583700872]
    | 18 => ![1232807489657,92521690790,23436385432,538085845]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,113515452820,20561838327,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,74737790,74737790,53275960,75864421,75864421,62445033,75623200,136839670,136839670,136839670,136839670,75623200,75623200,75623200,75623200,60738826,114243557,116695457,166063633,186574215],[5986083,5986083,5986083,5986083,5986083,5358239,5358239,7602357,5280056,5280056,6456640,5296742,2843834,2843834,2843834,2843834,5296742,5296742,5296742,5296742,6644697,3436271,3361324,2303529,2035701]⟩,
⟨66736,113515452820,20561838327,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,113994462,116695457,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3361324,2304774,2035701]⟩,
⟨66736,113515452820,20561838327,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,72092659,72092659,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,113994462,116695457,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,5568808,5568808,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3361324,2304774,2035701]⟩,
⟨53888,90993917661,17184921875,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,100406547,100406547,81253106,115703589,115703589,80625128,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66542346,117995249,116695457,167189277,186574215],[3831998,3831998,3831998,3831998,3831998,3943880,3943880,4915529,3389096,3389096,4952878,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6047674,3324930,3361324,2284784,2035701]⟩,
⟨49888,90993917661,14983801686,0,0,0,0,[108744431,108744431,108744431,108744431,108744431,100406547,100406547,94134004,134045855,134045855,88995386,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69214332,119722558,116695457,167707532,186574215],[3627479,3627479,3627479,3627479,3627479,3943880,3943880,4213688,2905188,2905188,4473233,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5805140,3276567,3361324,2276153,2035701]⟩,
⟨53272,90993917661,17989601866,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,100406547,100406547,75981388,108196717,108196717,77199463,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65448792,117288320,116695457,166977173,186574215],[4117423,4117423,4117423,4117423,4117423,3943880,3943880,5271965,3646523,3646523,5187704,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6148261,3344724,3361324,2288316,2035701]⟩,
⟨58946,91513619847,20637473723,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,103994052,103994052,88853386,126526309,126526309,85563937,78169359,146831634,146831634,146831634,146831634,78169359,78169359,78169359,78169359,68118931,119014435,116788612,167495070,186574215],[3486904,3486904,3486904,3486904,3486904,3792652,3792652,4480406,3086066,3086066,4659138,5120612,2624408,2624408,2624408,2624408,5120612,5120612,5120612,5120612,5904569,3296394,3358716,2279691,2035701]⟩,
⟨51784,91519644574,15465433411,0,0,0,0,[94739065,94739065,94739065,94739065,94739065,104022218,104022218,74761620,106459780,106459780,76406834,82768741,155471013,155471013,155471013,155471013,82768741,82768741,82768741,82768741,65195766,117124751,118296429,166928096,186574215],[4183465,4183465,4183465,4183465,4183465,3791672,3791672,5356342,3706917,3706917,5242534,4825385,2479931,2479931,2479931,2479931,4825385,4825385,4825385,4825385,6174237,3349304,3316498,2289133,2035701]⟩,
⟨46746,90993917661,12914067005,0,0,0,0,[108744431,108744431,108744431,108744431,108744431,100406547,100406547,103895605,138733145,138733145,95338665,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,71239257,120094354,116695457,168100284,186574215],[3627479,3627479,3627479,3627479,3627479,3943880,3943880,3796385,2802253,2802253,4158118,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5636744,3266157,3361324,2269612,2035701]⟩,
⟨49416,90993917661,14793248844,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,100406547,100406547,84025403,119651311,119651311,82426620,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,67117425,118367010,116695457,167300819,186574215],[3701908,3701908,3701908,3701908,3701908,3943880,3943880,4750644,3278562,3278562,4845733,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5995475,3314521,3361324,2282926,2035701]⟩,
⟨48940,92236643094,15016739006,0,0,0,0,[96574877,96574877,96574877,96574877,96574877,107374248,107374248,76194987,108500879,108500879,77338263,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,65493100,117316963,116695457,166985767,186574215],[4105858,4105858,4105858,4105858,4105858,3675121,3675121,5257189,3635947,3635947,5178103,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6143712,3343922,3361324,2288173,2035701]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105437974,105437974,90724727,129191079,129191079,86779971,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,68507118,119265379,116695457,167570362,186574215],[3403640,3403640,3403640,3403640,3403640,3742446,3742446,4385886,3011800,3011800,4586814,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5869333,3289367,3361324,2278437,2035701]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,108508644,108508644,93302609,132861957,132861957,88455129,88292530,165846779,165846779,165846779,165846779,88292530,88292530,88292530,88292530,69041869,119611069,120107293,167674081,186574215],[3311195,3311195,3311195,3311195,3311195,3635677,3635677,4255681,2931186,2931186,4500521,4508734,2307140,2307140,2307140,2307140,4508734,4508734,4508734,4508734,5820794,3279688,3265794,2276710,2035701]⟩,
⟨72374,104610772411,31047174324,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,149274338,149274338,109528162,155966978,155966978,98998810,115591104,202924354,216942228,216942228,216942228,115591104,115591104,115591104,115591104,72407663,121786890,129056590,168326907,186574215],[2790530,2790530,2790530,2790530,2790530,2583126,2583126,3600228,2471671,2471671,4003390,3392245,1838221,1722782,1722782,1722782,3392245,3392245,3392245,3392245,5543732,3218767,3015219,2265838,2035701]⟩]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 117618687343292680 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 ![5000000000000,1490000000000,0,0] 117618687343292680 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 117618687343292680 ≤ 120218531718528624 := by decide +kernel
end pk1_14_14_12_0_v

namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![228790756897,0,0,39971203],
![0,0,0,2898047],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![399708851211,39435860772,6419139180,554305264],
![0,21712455755,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,303676620810,71974388173,561690927],
![7503772008566,216891329312,0,1111116124],
![326448014080,0,0,0],
![43323818377926,806203626156,42138815971,0],
![22583671795975,0,29332427293,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029156530,122047795681,27736688944,382310146]
  | some i => match i.val with
    | 1 => ![440665622099,124599244967,18082460676,406538938]
    | 3 => ![415912114208,124599244967,18082460676,432250768]
    | 4 => ![415912114208,124599244967,18082460676,432250768]
    | 5 => ![1072235731999,102751462655,18052439783,660570032]
    | 7 => ![1234465871613,102751462655,18052439783,660570032]
    | 9 => ![1068997170458,102876099305,18052439783,660570032]
    | 10 => ![1173517123804,103162628251,18079069658,660570032]
    | 12 => ![998784614947,102751462655,19766625508,660567210]
    | 13 => ![1376946350144,102751462655,18052439783,660570032]
    | 15 => ![1109179445573,102751462655,18052439783,660570032]
    | 16 => ![1122958402127,103366460719,18052439783,660570032]
    | 17 => ![1198454511357,102829275506,18052439783,660570032]
    | 18 => ![1134024757024,103674521299,22867836245,566322569]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124542414249,18073250605,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,75466498,75466498,69653538,75466498,75466498,64753350,78418656,107964386,107964386,107964386,107964386,78418656,78418656,78418656,78418656,60738826,114243557,113681816,166063633,186574215],[5986083,5986083,5986083,5986083,5986083,5307582,5307582,5765273,5307582,5307582,6219658,5103367,3654601,3654601,3654601,3654601,5103367,5103367,5103367,5103367,6644697,3436271,3455803,2303529,2035701]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,113994463,113681816,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3444932,3455803,2304774,2035701]⟩,
⟨66736,124542414249,18073250605,128310011,3036123,94698049,4185199,[64841801,64841801,64841801,64841802,64841801,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,113994462,113681816,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3444932,3455803,2304774,2035701]⟩,
⟨53888,102704460117,14587121316,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,104400062,104400062,97630684,104400062,104400062,82933445,87986220,138276375,138276375,138276375,138276375,87986220,87986220,87986221,87986220,66542346,116992937,113681816,167189277,186574215],[3831998,3831998,3831998,3831998,3831998,3778535,3778535,4061226,3778535,3778535,4815589,4524205,2812284,2812284,2812284,2812284,4524205,4524205,4524205,4524205,6047674,3352995,3455803,2284784,2035701]⟩,
⟨49888,102704460117,12446734469,0,0,0,0,[118645210,118645210,118645210,118645210,118645210,104400062,104400062,109804656,104400062,104400062,90844330,87986221,151466330,151466330,151466330,151466330,87986220,87986220,87986220,87986220,69067689,116992937,113681816,167679089,186574215],[3306732,3306732,3306732,3306732,3306732,3778535,3778535,3590614,3778535,3778535,4379845,4524205,2546622,2546622,2546622,2546622,4524205,4524205,4524205,4524205,5818451,3352995,3455803,2276627,2035701]⟩,
⟨53272,102829040700,15494605172,0,0,0,0,[102741905,102741905,102741905,102741905,102741905,105515182,105515183,97387662,105515183,105515183,82775524,87986220,138013071,138013071,138013071,138013071,87986220,87986220,87986220,87986220,66491934,116992937,113681816,167179499,186574215],[3845156,3845156,3845156,3845156,3845156,3739761,3739761,4071499,3739761,3739761,4824982,4524205,2818066,2818066,2818066,2818066,4524205,4524205,4524205,4524205,6052250,3352995,3455803,2284946,2035701]⟩,
⟨58946,103115440751,18069890469,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,108078747,108078748,105230963,108078748,108078748,87872255,87986220,146510938,146510938,146510938,146510938,87986220,87986220,87986220,87986220,68118931,116992937,113681816,167495070,186574215],[3486904,3486904,3486904,3486904,3486904,3650625,3650625,3749644,3650625,3650625,4529961,4524205,2631450,2631450,2631450,2631450,4524205,4524205,4524205,4524205,5904569,3352995,3455803,2279691,2035701]⟩,
⟨51784,102704460117,12969862798,0,0,0,0,[95993731,95993731,95993731,95993731,95993731,99806624,99806624,92118817,99806624,99806624,79351726,87986220,132304513,132304513,132304513,132304513,87986220,87986220,87986220,87986220,65398976,117256116,115702707,166967510,186574215],[4130426,4130426,4130426,4130426,4130426,3969241,3969241,4315473,3969241,3969241,5038821,4524205,2943428,2943428,2943428,2943428,4524205,4524205,4524205,4524205,6153375,3345626,3389120,2288477,2035701]⟩,
⟨46746,102704460117,10389388376,0,0,0,0,[131707428,131707428,131707428,131707428,131707428,104400062,104400062,120496567,104400062,104400062,97792142,87986221,163050538,163050538,163050538,163050538,87986221,87986221,87986221,87986221,71285596,116992937,113681816,168109272,186574215],[2956540,2956540,2956540,2956540,2956540,3778535,3778535,3254895,3778535,3778535,4054400,4524205,2353707,2353707,2353707,2353707,4524205,4524205,4524205,4524205,5633055,3352995,3455803,2269463,2035701]⟩,
⟨49416,102704460117,12270808535,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,104400062,104400062,100402980,104400062,104400062,84734937,87986221,141280034,141280034,141280034,141280034,87986221,87986221,87986221,87986221,67117425,116992937,113681816,167300819,186574215],[3701908,3701908,3701908,3701908,3701908,3778535,3778535,3944031,3778535,3778535,4708444,4524205,2746323,2746323,2746323,2746323,4524205,4524205,4524205,4524205,5995475,3352995,3455803,2282926,2035701]⟩,
⟨48940,103319181525,12711448917,0,0,0,0,[107928138,107928138,107928138,107928138,107928138,109902430,109902430,101436972,109902430,109902430,85406846,87986221,142400318,142400318,142400318,142400318,87986221,87986221,87986221,87986221,67331914,116992937,113681816,167342421,186574215],[3655861,3655861,3655861,3655861,3655861,3587214,3587214,3900320,3587214,3587214,4668481,4524205,2721721,2721721,2721721,2721721,4524205,4524205,4524205,4524205,5976006,3352995,3455803,2282233,2035701]⟩,
⟨54848,102782237963,15118408326,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,105096251,105096252,107102304,105096252,105096252,89088288,87986221,148538452,148538452,148538452,148538452,87986221,87986221,87986221,87986221,68507118,116992937,113681816,167570362,186574215],[3403640,3403640,3403640,3403640,3403640,3754328,3754328,3684576,3754328,3754328,4468541,4524205,2595381,2595381,2595381,2595381,4524205,4524205,4524205,4524205,5869333,3352995,3455803,2278437,2035701]⟩,
⟨50132,103627103524,12236674965,0,0,0,0,[108991740,108991740,108991740,108991740,108991740,110802175,110802175,102267413,110802175,110802175,85946482,94698049,143300063,143300063,143300063,143300063,94698049,94698049,94698049,94698049,67504179,118617027,119358150,167375833,186574215],[3618879,3618879,3618879,3618879,3618879,3555930,3555930,3865214,3555930,3555930,4636386,4185199,2701962,2701962,2701962,2701962,4185199,4185199,4185199,4185199,5960369,3307521,3286770,2281677,2035701]⟩,
⟨72374,121992112727,27723053214,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,136413246,136413246,125905739,136413246,136413246,101307127,122686606,168911134,168911134,168911134,168911134,122686606,122686606,122686606,122686606,72407663,121786890,125057650,168326907,186574215],[2790530,2790530,2790530,2790530,2790530,2853199,2853199,3103441,2853199,2853199,3905809,3193575,2256109,2256109,2256109,2256109,3193575,3193575,3193575,3193575,5543732,3218767,3127187,2265838,2035701]⟩]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 118881918977010088 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 ![5000000000000,1490000000000,0,0] 118881918977010088 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 118881918977010088 ≤ 121480458722211651 := by decide +kernel
end pk1_14_14_8_0_v

namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849920281185,0,0,17122283],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1254181453021,14422798209,12195384034,0],
![3352198962,79323714188,0,493504253],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1729409715886,484755260858,81555204531,1338991311],
![9053692636330,0,0,0],
![41829765473686,0,0,138807821],
![0,799937712206,28271892702,0],
![22632981816708,0,29755511875,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746180696,124243753135,20607267879,461888848]
  | some i => match i.val with
    | 1 => ![440665607419,131070937896,16621915479,406538938]
    | 3 => ![415912191065,131070937896,16621915479,431587658]
    | 4 => ![415912191065,131070937896,16621915479,431587658]
    | 5 => ![757384655756,112287349832,16591894758,581930158]
    | 7 => ![981363744109,112240586535,16591894758,549392249]
    | 9 => ![778207433980,112323501911,16591894758,565654086]
    | 10 => ![829016880865,112373984679,16591894758,549392249]
    | 12 => ![700030519155,112240586535,16983732125,631621587]
    | 13 => ![1030924864297,112240586535,16591894758,549392249]
    | 15 => ![833363667698,112240586535,16591894758,549392249]
    | 16 => ![700030519155,112240586535,16591894758,631621587]
    | 17 => ![835597672361,112299476935,16591894758,549392249]
    | 18 => ![700030595589,112240586535,17107645868,631621587]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,131011195900,16613362431,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,90931436,90931436,100966662,90931436,90931436,126768133,95956174,175692576,175692576,175692576,175692576,95956174,95956174,95956174,95956174,67388104,133850054,130061845,166528777,187077190],[6596965,6596965,6596965,6596965,6596965,4375446,4375446,3920202,4375446,4375446,3079295,4132013,2167131,2167131,2167131,2167131,4132013,4132013,4132013,4132013,5970905,2909487,2992678,2295783,2029626]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,125561062,95042491,174019651,174019651,174019651,174019651,95042491,95042491,95042491,95042491,67002779,133850054,130061845,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,3113092,4170638,2187337,2187337,2187337,2187337,4170638,4170638,4170638,4170638,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,131011195900,16613362431,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,89258511,89258511,99109113,89258511,89258511,125561062,95042491,174019651,174019651,174019651,174019651,95042491,95042491,95042491,95042491,67002779,133850054,130061845,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,4459943,4459943,3998727,4459943,4459943,3113092,4170638,2187337,2187337,2187337,2187337,4170638,4170638,4170638,4170638,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,112236057594,12472685597,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120614223,108586318,108586318,139535502,103503336,193387337,193387337,193387337,193387337,103503336,103503336,103503336,103503336,71463753,133850054,130061845,167319285,187077190],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3251601,3632976,3632976,2784633,3812967,1953411,1953411,1953411,1953411,3812967,3812967,3812967,3812967,5618873,2909487,2992678,2282618,2029626]⟩,
⟨49888,112189315334,10391858249,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,150457453,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,74950300,133850054,130061845,167995532,187077190],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,2563423,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343290,2909487,2992678,2271357,2029626]⟩,
⟨53272,112272193411,13503866697,0,0,0,0,[96031722,96031722,96031722,96031722,96031722,110033461,110033461,121051310,110033461,110033461,140550891,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,71787889,133850054,130061845,167382154,187077190],[4128820,4128820,4128820,4128820,4128820,3582658,3582658,3239362,3582658,3582658,2762335,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5593070,2909487,2992678,2281571,2029626]⟩,
⟨58946,112322653468,16032254706,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112054253,112054253,121051310,112054253,112054253,143028525,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72578809,133850054,130061845,167535560,187077190],[3863766,3863766,3863766,3863766,3863766,3512394,3512394,3239362,3512394,3512394,2707925,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5530108,2909487,2992678,2279017,2029626]⟩,
⟨51784,112189315334,10853589547,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,133850054,130523710,167146119,187077190],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,2909487,2982535,2285502,2029626]⟩,
⟨46746,112189315334,8344546188,0,0,0,0,[121051310,121051310,121051310,121051310,121051310,106714413,106714413,121051310,106714413,106714413,152874229,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75721792,133850055,130061845,168145169,187077190],[3239362,3239362,3239362,3239362,3239362,3698063,3698063,3239362,3698063,3698063,2523176,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5289922,2909487,2992678,2268865,2029626]⟩,
⟨49416,112189315334,10227779254,0,0,0,0,[102838049,102838049,102838049,102838049,102838049,106714413,106714413,121051310,106714413,106714413,143240483,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72646471,133850054,130061845,167548684,187077190],[3841091,3841091,3841091,3841091,3841091,3698063,3698063,3239362,3698063,3698063,2703270,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5524721,2909487,2992678,2278798,2029626]⟩,
⟨48940,112189315334,10866363364,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,133850054,130061845,167146119,187077190],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,2909487,2992678,2285502,2029626]⟩,
⟨54848,112248179242,13009602691,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,121051310,109071757,109071757,143349417,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72681245,133850054,130061845,167555429,187077190],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3239362,3616097,3616097,2700878,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5521953,2909487,2992678,2278686,2029626]⟩,
⟨50132,112189315334,10369184558,0,0,0,0,[86384585,86384585,86384585,86384585,86384585,104750039,104750039,116310292,104750039,104750039,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70570954,133850054,130669769,167146119,187077190],[4610330,4610330,4610330,4610330,4610330,3766366,3766366,3372108,3766366,3766366,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5689945,2909487,2979328,2285502,2029626]⟩,
⟨63174,124187082334,20596889904,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,121153441,121153441,134523979,121153441,121153441,148574332,112462211,202924354,205914582,205914582,205914582,112462211,112462211,112462211,112462211,74349163,138599134,134760639,167878936,187077190],[3371389,3371389,3371389,3371389,3371389,3236503,3236503,2894688,3236503,3236503,2594783,3498209,1838221,1813596,1813596,1813596,3498209,3498209,3498209,3498209,5389176,2805196,2889491,2273298,2029626]⟩]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 116865524142501846 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 ![5000000000000,1490000000000,0,0] 116865524142501846 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 116865524142501846 ≤ 119349741881423620 := by decide +kernel
end pk1_14_2_2_0_v

namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,3900808483,0,22807651],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1670256380563,12378485597,13031728366,0],
![10360268456,91376067816,0,446278252],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1069266738700,207200297580,0,1593750546],
![4976962609067,173621978700,78041404246,0],
![0,0,0,0],
![41626062180798,680465808442,19196692009,0],
![21282158688364,202087291640,27678829174,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1449029059012,132092930513,25815591714,382307519]
  | some i => match i.val with
    | 1 => ![440665661626,121655671148,18746772573,406538938]
    | 3 => ![415912303648,121655671148,18746772573,432250768]
    | 4 => ![415912303648,121655671148,18746772573,432250768]
    | 5 => ![1107226676873,119782390017,18716752105,508060641]
    | 7 => ![1294132880145,119782390017,18716752105,487111628]
    | 9 => ![1127321126520,119821321317,18716752105,498860788]
    | 10 => ![1173516832123,119910821030,18716752105,487111628]
    | 12 => ![1010760591672,119782390017,20132673978,559207940]
    | 13 => ![1376152150505,119782390017,18716752105,487111628]
    | 15 => ![1109179153891,119782390017,18716752105,507166725]
    | 16 => ![1091439268980,119782390017,18716752105,515288724]
    | 17 => ![1198454550884,119806695511,18716752105,487111628]
    | 18 => ![1010760591672,119782390017,21754207870,559207940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,121600164590,18737263663,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,100095183,100095183,135353936,100095183,100095183,169402842,104761342,192783669,192783669,192783669,192783669,104761342,104761342,104761342,104761342,70722064,133179726,129410489,154422962,174072210],[5986083,5986083,5986083,5986083,5986083,3957042,3957042,2876462,3957042,3957042,2247920,3765973,1960702,1960702,1960702,1960702,3765973,3765973,3765973,3765973,5677916,2924208,3006982,2497384,2186703]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133496387,98721512,98721512,168195770,104014871,191409999,191409999,191409999,191409999,104014871,104014871,104014871,104014871,70336738,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,2268022,3791928,1977293,1977293,1977293,1977293,3791928,3791928,3791928,3791928,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,121600164590,18737263663,128310011,3036123,94698049,4185199,[64841801,64841801,64841801,64841801,64841802,98721512,98721512,133496387,98721512,98721512,168195770,104014871,191409999,191409999,191409999,191409999,104014871,104014871,104014871,104014871,70336738,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2917254,4015112,4015112,2268022,3791928,1977293,1977293,1977293,1977293,3791928,3791928,3791928,3791928,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,119727726151,10810776181,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726252,136554239,122726253,122726253,170456466,114197338,214417546,170456466,170456466,214417546,114197338,114150349,114150349,114150349,77070268,133179726,129410489,155654252,174072210],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2850103,3192465,3192465,2230374,3437878,1743573,2230374,2230374,1743573,3437878,3439512,3439512,3439512,5196641,2924208,3006982,2476879,2186703]⟩,
⟨49888,119727726151,8758675583,0,0,0,0,[124379841,124379841,124379841,124379841,124379841,122726253,122726253,136554239,122726253,122726253,198403381,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,79979728,133179727,129410489,156218567,174072210],[3146165,3146165,3146165,3146165,3146165,3192465,3192465,2850103,3192465,3192465,1892826,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4995379,2924208,3006982,2467482,2186703]⟩,
⟨53272,119766639938,11923940638,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841372,136554239,123841373,123841373,170456466,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,77383068,133179726,129410489,155714922,174072210],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2850103,3161242,3161242,2230374,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5175003,2924208,3006982,2475869,2186703]⟩,
⟨58946,119856099389,14365038003,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,192521746,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,78102169,133179726,129410489,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,1963866,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5125260,2924208,3006982,2473546,2186703]⟩,
⟨51784,119727726151,9171609506,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,146887212,117372997,117372997,170456466,114197338,210061484,210061484,210061484,210061484,114197338,114150348,114150348,114150348,75568635,133179727,131079849,155362997,174072210],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2623187,3342353,3342353,2230374,3437878,1779446,1779446,1779446,1779446,3437878,3439512,3439512,3439512,5300517,2924208,2970322,2481730,2186703]⟩,
⟨46746,119727726151,6719338410,0,0,0,0,[132262741,132262741,132262741,132262741,132262741,122726253,122726253,136554239,122726253,122726253,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81256470,133179726,129410489,156466203,174072210],[2944345,2944345,2944345,2944345,2944345,3192465,3192465,2850103,3192465,3192465,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4915329,2924208,3006982,2463358,2186703]⟩,
⟨49416,119727726151,8604012346,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122726252,122726252,136554239,122726252,122726252,189384429,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,77100663,133179726,129410489,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3192465,3192465,2850103,3192465,3192465,2001759,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,5194539,2924208,3006982,2476781,2186703]⟩,
⟨48940,119727726151,9298290865,0,0,0,0,[104898824,104898824,104898824,104898824,104898824,121850151,121850151,136554239,121850151,121850151,188519365,114197338,214417546,214417546,170456466,170456466,114197338,114150348,114150348,114150348,76824514,133179726,129410489,155606586,174072210],[3761192,3761192,3761192,3761192,3761192,3216995,3216995,2850103,3216995,3216995,2012207,3437878,1743573,1743573,2230374,2230374,3437878,3439512,3439512,3439512,5213641,2924208,3006982,2477673,2186703]⟩,
⟨54848,119752020711,11337910177,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,136554239,123422442,123422442,170456466,114197338,214417546,170456466,170456466,170456466,114197338,114150348,114150348,114150348,78490356,133179726,129410489,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2850103,3172972,3172972,2230374,3437878,1743573,2230374,2230374,2230374,3437878,3439512,3439512,3439512,5098407,2924208,3006982,2472292,2186703]⟩,
⟨50132,119727726151,8724993758,0,0,0,0,[97144739,97144739,97144739,97144739,97144739,117372997,117372997,158717900,117372997,117372997,184585201,114197338,210061484,210061484,170456466,210061484,114197338,114150348,114150348,114150348,75568635,133179726,132991175,155362997,174072210],[4081768,4081768,4081768,4081768,4081768,3342353,3342353,2425860,3342353,3342353,2059725,3437878,1779446,1779446,2230374,1779446,3437878,3439512,3439512,3439512,5300517,2924208,2928349,2481730,2186703]⟩,
⟨72374,132032728775,25802820185,0,0,0,0,[139266981,139266981,139266981,139266981,139266981,141694079,141694079,188105049,141694079,141694079,205956619,127366765,234382566,234382566,170456466,234382566,127366765,127366765,127366765,127366765,82390901,141750674,137738863,156686236,174072210],[2790530,2790530,2790530,2790530,2790530,2737230,2737230,2017211,2737230,2737230,1813250,3062533,1579158,1579158,2230374,1579158,3062533,3062533,3062533,3062533,4847858,2735987,2824088,2459693,2186703]⟩]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 124474349515453806 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 ![5000000000000,1490000000000,0,0] 124474349515453806 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 124474349515453806 ≤ 127052981353722328 := by decide +kernel
end pk1_18_18_0_0_v

namespace pk1_18_18_18_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3185588712,0,0],
![1426537156122,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1695041715231,103745915681,9792117123,426894182],
![10360338895,141772815,3835457035,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![926109165155,205142182565,0,1512047482],
![4976962609066,175680093715,78041404246,0],
![0,0,0,81703065],
![39537648033386,882553100080,13706026218,0],
![20472423474290,2486957904,26899460438,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746304328,121058439675,21221083426,461888908]
  | some i => match i.val with
    | 1 => ![440665677613,124295870852,18150926781,406538938]
    | 3 => ![415912314698,124295870852,18150926781,431587658]
    | 4 => ![415912314698,124295870852,18150926781,431587658]
    | 5 => ![757384725949,120364474705,18120906340,581930158]
    | 7 => ![991131498735,120364474705,18120906340,529303348]
    | 9 => ![742362742041,120414997697,18120906340,594757484]
    | 10 => ![829016951058,120485548005,18120906340,529341519]
    | 12 => ![663751999313,120364474705,18598067577,668099999]
    | 13 => ![1054720313432,120364474705,18120906340,529303348]
    | 15 => ![853685728117,120364474705,18120906340,529303348]
    | 16 => ![663751943434,120364474705,18120906340,668099999]
    | 17 => ![835597411345,120381422488,18120906340,529303348]
    | 18 => ![663751999313,120364474705,21020050396,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,176383678,109078400,200727994,200727994,200727994,200727994,109078400,109078400,109078400,109078400,70722064,133179726,129410489,148117535,167105505],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,2158784,3615866,1864749,1864749,1864749,1864749,3615866,3615866,3615866,3615866,5677916,2924208,3006982,2602390,2286179]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,175176606,108331928,199354323,199354323,199354323,199354323,108331928,108331928,108331928,108331928,70336738,133179726,129410489,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2173363,3641822,1881340,1881340,1881340,1881340,3641822,3641822,3641822,3641822,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,175176606,108331928,199354323,199354323,199354323,199354323,108331928,108331928,108331928,108331928,70336738,133179726,129410489,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2173363,3641822,1881340,1881340,1881340,1881340,3641822,3641822,3641822,3641822,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,189151046,114197338,214417546,214417546,170456466,170456466,114197338,114150349,114150349,114150349,74797713,133179726,129410489,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,2004578,3437878,1743573,1743573,2230374,2230374,3437878,3439512,3439512,3439512,5353846,2924208,3006982,2589226,2286179]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912827,118912827,132206956,118912827,118912827,200549306,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,78436309,133179726,129410489,149613781,167105505],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,1866907,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5102145,2924208,3006982,2577473,2286179]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150349,114150349,114150349,74563876,133179726,129410489,148862688,167105505],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5372084,2924208,3006982,2589981,2286179]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380764,132206956,122380764,122380764,170456466,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,75912769,133179726,129410489,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3202139,3202138,2945570,3202138,3202138,2230374,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5276711,2924208,3006982,2585624,2286179]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,184585201,114197338,210061484,210061484,170456466,170456466,114197338,114150348,114150348,114150348,73340186,133179727,129973337,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,2059725,3437878,1779446,1779446,2230374,2230374,3437878,3439512,3439512,3439512,5469497,2924208,2994621,2593934,2286179]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912827,118912827,132206956,118912827,118912827,203650111,114197338,214417546,170456466,214417546,170456466,114197338,114150348,114150348,114150348,79426159,133179726,129410489,149805771,167105505],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,1832244,3437878,1743573,2230374,1743573,2230374,3437878,3439512,3439512,3439512,5033673,2924208,3006982,2574276,2286179]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912827,118912827,132206956,118912827,118912827,193846997,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,76296772,133179726,129410489,149198799,167105505],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,1947859,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5250148,2924208,3006982,2584384,2286179]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,170456466,114197338,210061484,210061484,170456466,210061484,114197338,114150348,114150348,114150348,73340186,133179726,129410489,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,2230374,3437878,1779446,1779446,2230374,1779446,3437878,3439512,3439512,3439512,5469497,2924208,3006982,2593934,2286179]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,76015205,133179726,129410489,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5269625,2924208,3006982,2585293,2286179]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,153361619,115997570,115997570,184585201,114197338,170456466,210061484,210061484,210061484,114197338,114150348,114150348,114150348,73340186,133179727,132828164,148625343,167105505],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2515059,3380864,3380864,2059725,3437878,2230374,1779446,1779446,1779446,3437878,3439512,3439512,3439512,5469497,2924208,2931928,2593934,2286179]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,154614204,131479951,131479951,170456466,122563691,170456466,170456466,225543865,170456466,122563691,122563691,122563691,122563691,77683123,133662885,133030528,149467694,167105505],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2494199,2961536,2961536,2230374,3197017,2230374,2230374,1651946,2230374,3197017,3197017,3197017,3197017,5154247,2913598,2927484,2579906,2286179]⟩]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 114519197453565150 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 ![5000000000000,1490000000000,0,0] 114519197453565150 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 114519197453565150 ≤ 117011169169477176 := by decide +kernel
end pk1_18_18_18_0_v

namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![54895689157,0,0,520961333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1426537156122,3185588712,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1695041715231,103745915681,13627574158,0],
![10360354879,141772815,0,426894182],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![926109165155,380822276279,0,1593750546],
![4976962609066,0,78041404246,0],
![41626062180798,0,0,0],
![0,882553100080,18904036420,0],
![21282158601942,0,27971484761,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![942746293282,121058439675,21221083426,461888398]
  | some i => match i.val with
    | 1 => ![440665661628,124295870852,18150926781,406538938]
    | 3 => ![415912303650,124295870852,18150926781,431587658]
    | 4 => ![415912303650,124295870852,18150926781,431587658]
    | 5 => ![757384709965,120364474705,18120906315,581930158]
    | 7 => ![991131482750,120364474705,18120906315,529303348]
    | 9 => ![742362726057,120414997697,18120906315,594757484]
    | 10 => ![829016935074,120485548005,18120906315,529341519]
    | 12 => ![663751988267,120364474705,18598083718,668099999]
    | 13 => ![1054720297449,120364474705,18120906315,529303348]
    | 15 => ![853685712133,120364474705,18120906315,529303348]
    | 16 => ![663751927450,120364474705,18120906315,668099999]
    | 17 => ![835597395360,120381422488,18120906315,529303348]
    | 18 => ![663751988267,120364474705,18555030305,668099999]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124239176606,18141685911,135946600,2863447,100334165,3946940,[61152837,61152837,61152837,61152837,61152837,106664081,106664081,132206956,106664081,106664081,176383678,109078400,200727994,200727994,200727994,200727994,109078400,109078400,109078400,109078400,70722064,133179726,129410489,154422962,174072210],[6596965,6596965,6596965,6596965,6596965,3699813,3699813,2945570,3699813,3699813,2158784,3615866,1864749,1864749,1864749,1864749,3615866,3615866,3615866,3615866,5677916,2924208,3006982,2497384,2186703]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,175176606,108331928,199354323,170456466,199354323,199354323,108331928,108331928,108331928,108331928,70336738,133179726,129410489,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2173363,3641822,1881340,2230374,1881340,1881340,3641822,3641822,3641822,3641822,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,124239176606,18141685911,128310011,3036123,94698049,4185199,[58098201,58098201,58098201,58098201,58098201,105290410,105290410,132206956,105290410,105290410,175176606,108331928,199354323,199354323,199354323,199354323,108331928,108331928,108331928,108331928,70336738,133179726,129410489,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3747577,3747577,2945570,3747577,3747577,2173363,3641822,1881340,1881340,1881340,1881340,3641822,3641822,3641822,3641822,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,120309548990,10681707891,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,132206956,118912828,118912828,170456466,114197338,214417546,170456466,170456466,214417546,114197338,114150348,114150348,114150348,74797713,133179726,129410489,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2945570,3299239,3299239,2230374,3437878,1743573,2230374,2230374,1743573,3437878,3439512,3439512,3439512,5353846,2924208,3006982,2484220,2186703]⟩,
⟨49888,120309548990,8632624748,0,0,0,0,[122306794,122306794,122306794,122306794,122306794,118912827,118912827,132206956,118912827,118912827,200549306,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,78436309,133179726,129410489,155919208,174072210],[3204210,3204210,3204210,3204210,3204210,3299239,3299239,2945570,3299239,3299239,1866907,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5102145,2924208,3006982,2472467,2186703]⟩,
⟨53272,120360049253,11798842295,0,0,0,0,[91608441,91608441,91608441,91608441,91608441,120359971,120359971,132206956,120359971,120359971,188418529,114197338,214417546,214417546,170456466,170456466,114197338,114150348,114150348,114150348,74563876,133179727,129410489,155168115,174072210],[4341251,4341251,4341251,4341251,4341251,3258720,3258720,2945570,3258720,3258720,2013425,3437878,1743573,1743573,2230374,2230374,3437878,3439512,3439512,3439512,5372084,2924208,3006982,2484975,2186703]⟩,
⟨58946,120430567825,14237903172,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380763,132206956,122380763,122380763,192644069,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,75912769,133179727,129410489,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3202139,3202139,2945570,3202139,3202139,1962388,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5276711,2924208,3006982,2480618,2186703]⟩,
⟨51784,120309548990,9041792436,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135690864,115997570,115997570,184585201,114197338,210061484,170456466,210061484,210061484,114197338,114150348,114150348,114150348,73340186,133179727,129973337,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2869063,3380864,3380864,2059725,3437878,1779446,2230374,1779446,1779446,3437878,3439512,3439512,3439512,5469497,2924208,2994621,2488928,2186703]⟩,
⟨46746,120309548990,6593903086,0,0,0,0,[130153744,130153744,130153744,130153744,130153744,118912828,118912828,132206956,118912828,118912828,203650111,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,79426159,133179726,129410489,156111198,174072210],[2990660,2990660,2990660,2990660,2990660,3299239,3299239,2945570,3299239,3299239,1832244,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5033673,2924208,3006982,2469270,2186703]⟩,
⟨49416,120309548990,8478688230,0,0,0,0,[105345816,105345816,105345816,105345816,105345816,118912828,118912828,132206956,118912828,118912828,193846997,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,76296772,133179727,129410489,155504226,174072210],[3745650,3745650,3745650,3745650,3745650,3299239,3299239,2945570,3299239,3299239,1947859,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5250148,2924208,3006982,2479378,2186703]⟩,
⟨48940,120309548990,9177265304,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,132206956,115997570,115997570,184585201,114197338,210061484,210061484,170456466,210061484,114197338,114150348,114150348,114150348,73340186,133179727,129410489,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2945570,3380864,3380864,2059725,3437878,1779446,1779446,2230374,1779446,3437878,3439512,3439512,3439512,5469497,2924208,3006982,2488928,2186703]⟩,
⟨54848,120326489148,11209931116,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,132206956,119398268,119398268,192964961,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,76015205,133179726,129410489,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2945570,3285647,3285647,1958512,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5269625,2924208,3006982,2480287,2186703]⟩,
⟨50132,120309548990,8598093304,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,115997570,115997570,135374322,115997570,115997570,184585201,114197338,170456466,170456466,210061484,210061484,114197338,114150348,114150348,114150348,73340186,133179727,129922198,154930770,174072210],[4876593,4876593,4876593,4876593,4876593,3380864,3380864,2876014,3380864,3380864,2059725,3437878,2230374,2230374,1779446,1779446,3437878,3439512,3439512,3439512,5469497,2924208,2995744,2488928,2186703]⟩,
⟨63174,121003201781,21210429328,0,0,0,0,[116335981,116335981,116335981,116335981,116335981,131479951,131479951,154614204,131479951,131479951,170456466,122563691,225543865,225543865,225543865,225543865,122563691,122563691,122563691,122563691,77683123,133662885,133030528,155773121,174072210],[3371389,3371389,3371389,3371389,3371389,2961536,2961536,2494199,2961536,2961536,2230374,3197017,1651946,1651946,1651946,1651946,3197017,3197017,3197017,3197017,5154247,2913598,2927484,2474900,2186703]⟩]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 116533051717763775 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 ![5000000000000,1490000000000,0,0] 116533051717763775 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 116533051717763775 ≤ 119004046658362650 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80
