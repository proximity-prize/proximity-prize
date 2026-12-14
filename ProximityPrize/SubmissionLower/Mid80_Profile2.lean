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

section Prof_p_27_25_25_0_0
def p_27_25_25_0_0 : Profile := ⟨HS88, ML170, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_25_25_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML133).getD i (fun _ => 0)
private theorem p_27_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 0) i k = p_27_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_seedLimit_eq : p_27_25_25_0_0.seedLimit = (3727196863057594576290631 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0.history p_27_25_25_0_0_seedTab p_27_25_25_0_0_seedRun]; decide +kernel
private def p_27_25_25_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML134).getD i (fun _ => 0)
private theorem p_27_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 2) i k = p_27_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 2) p_27_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_pointLimit_eq : p_27_25_25_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 2) (fun _ => p_27_25_25_0_0.initialMass) p_27_25_25_0_0_pointTab p_27_25_25_0_0_pointRun]; decide +kernel
theorem p_27_25_25_0_0_valid : p_27_25_25_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_25_0_0 W60 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_25_0_0

section Prof_p_27_25_8_0_0
def p_27_25_8_0_0 : Profile := ⟨HS89, ML171, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_25_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML160).getD i (fun _ => 0)
private theorem p_27_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 0) i k = p_27_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_seedLimit_eq : p_27_25_8_0_0.seedLimit = (3736451140322535192198631 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0.history p_27_25_8_0_0_seedTab p_27_25_8_0_0_seedRun]; decide +kernel
private def p_27_25_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML161).getD i (fun _ => 0)
private theorem p_27_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 2) i k = p_27_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 2) p_27_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_pointLimit_eq : p_27_25_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 2) (fun _ => p_27_25_8_0_0.initialMass) p_27_25_8_0_0_pointTab p_27_25_8_0_0_pointRun]; decide +kernel
theorem p_27_25_8_0_0_valid : p_27_25_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_8_0_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_8_0_0

section Prof_p_27_25_9_0_0
def p_27_25_9_0_0 : Profile := ⟨HS90, ML172, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_25_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML160).getD i (fun _ => 0)
private theorem p_27_25_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 0) i k = p_27_25_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_seedLimit_eq : p_27_25_9_0_0.seedLimit = (3727196863057594576290631 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0.history p_27_25_9_0_0_seedTab p_27_25_9_0_0_seedRun]; decide +kernel
private def p_27_25_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML161).getD i (fun _ => 0)
private theorem p_27_25_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 2) i k = p_27_25_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 2) p_27_25_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_pointLimit_eq : p_27_25_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 2) (fun _ => p_27_25_9_0_0.initialMass) p_27_25_9_0_0_pointTab p_27_25_9_0_0_pointRun]; decide +kernel
theorem p_27_25_9_0_0_valid : p_27_25_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_9_0_0 W61 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_9_0_0

section Prof_p_27_26_24_0_0
def p_27_26_24_0_0 : Profile := ⟨HS91, ML175, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_26_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML173).getD i (fun _ => 0)
private theorem p_27_26_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 0) i k = p_27_26_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_seedLimit_eq : p_27_26_24_0_0.seedLimit = (3519760317809197769548231 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0.history p_27_26_24_0_0_seedTab p_27_26_24_0_0_seedRun]; decide +kernel
private def p_27_26_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML174).getD i (fun _ => 0)
private theorem p_27_26_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 2) i k = p_27_26_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 2) p_27_26_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_pointLimit_eq : p_27_26_24_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 2) (fun _ => p_27_26_24_0_0.initialMass) p_27_26_24_0_0_pointTab p_27_26_24_0_0_pointRun]; decide +kernel
theorem p_27_26_24_0_0_valid : p_27_26_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_26_24_0_0 W62 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_26_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_26_24_0_0

section Prof_p_27_27_0_0_0
def p_27_27_0_0_0 : Profile := ⟨HS92, ML178, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML176).getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = (36301061213121773762563 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML177).getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
theorem p_27_27_0_0_0_valid : p_27_27_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_27_0_0_0 W63 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_0_0_0

section Prof_p_27_27_11_0_0
def p_27_27_11_0_0 : Profile := ⟨HS93, ML181, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_27_11_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML179).getD i (fun _ => 0)
private theorem p_27_27_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 0) i k = p_27_27_11_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_seedLimit_eq : p_27_27_11_0_0.seedLimit = (3271769991521795875066231 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0.history p_27_27_11_0_0_seedTab p_27_27_11_0_0_seedRun]; decide +kernel
private def p_27_27_11_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML180).getD i (fun _ => 0)
private theorem p_27_27_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 2) i k = p_27_27_11_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 2) p_27_27_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_pointLimit_eq : p_27_27_11_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 2) (fun _ => p_27_27_11_0_0.initialMass) p_27_27_11_0_0_pointTab p_27_27_11_0_0_pointRun]; decide +kernel
theorem p_27_27_11_0_0_valid : p_27_27_11_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_27_11_0_0 W64 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_11_0_0

section Prof_p_27_27_19_0_0
def p_27_27_19_0_0 : Profile := ⟨HS94, ML184, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_27_19_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML182).getD i (fun _ => 0)
private theorem p_27_27_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 0) i k = p_27_27_19_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_seedLimit_eq : p_27_27_19_0_0.seedLimit = (34030874985841990154963 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0.history p_27_27_19_0_0_seedTab p_27_27_19_0_0_seedRun]; decide +kernel
private def p_27_27_19_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML183).getD i (fun _ => 0)
private theorem p_27_27_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 2) i k = p_27_27_19_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 2) p_27_27_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_pointLimit_eq : p_27_27_19_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 2) (fun _ => p_27_27_19_0_0.initialMass) p_27_27_19_0_0_pointTab p_27_27_19_0_0_pointRun]; decide +kernel
theorem p_27_27_19_0_0_valid : p_27_27_19_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_27_19_0_0 W65 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_19_0_0

section Prof_p_27_27_3_0_0
def p_27_27_3_0_0 : Profile := ⟨HS95, ML185, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_27_3_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML179).getD i (fun _ => 0)
private theorem p_27_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 0) i k = p_27_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_seedLimit_eq : p_27_27_3_0_0.seedLimit = (34030874985841990154963 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0.history p_27_27_3_0_0_seedTab p_27_27_3_0_0_seedRun]; decide +kernel
private def p_27_27_3_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML180).getD i (fun _ => 0)
private theorem p_27_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 2) i k = p_27_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 2) p_27_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_pointLimit_eq : p_27_27_3_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 2) (fun _ => p_27_27_3_0_0.initialMass) p_27_27_3_0_0_pointTab p_27_27_3_0_0_pointRun]; decide +kernel
theorem p_27_27_3_0_0_valid : p_27_27_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_27_3_0_0 W66 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_3_0_0

section Prof_p_27_2_0_0_0
def p_27_2_0_0_0 : Profile := ⟨HS96, ML186, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_2_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML136).getD i (fun _ => 0)
private theorem p_27_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 0) i k = p_27_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_seedLimit_eq : p_27_2_0_0_0.seedLimit = (7813329615942624729017427 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0.history p_27_2_0_0_0_seedTab p_27_2_0_0_0_seedRun]; decide +kernel
private def p_27_2_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML137).getD i (fun _ => 0)
private theorem p_27_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 2) i k = p_27_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 2) p_27_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_pointLimit_eq : p_27_2_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 2) (fun _ => p_27_2_0_0_0.initialMass) p_27_2_0_0_0_pointTab p_27_2_0_0_0_pointRun]; decide +kernel
theorem p_27_2_0_0_0_valid : p_27_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_2_0_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_2_0_0_0

section Prof_p_27_3_0_0_0
def p_27_3_0_0_0 : Profile := ⟨HS97, ML187, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_3_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML136).getD i (fun _ => 0)
private theorem p_27_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 0) i k = p_27_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_seedLimit_eq : p_27_3_0_0_0.seedLimit = (7763969945966317936405827 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0.history p_27_3_0_0_0_seedTab p_27_3_0_0_0_seedRun]; decide +kernel
private def p_27_3_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML137).getD i (fun _ => 0)
private theorem p_27_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 2) i k = p_27_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 2) p_27_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_pointLimit_eq : p_27_3_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 2) (fun _ => p_27_3_0_0_0.initialMass) p_27_3_0_0_0_pointTab p_27_3_0_0_0_pointRun]; decide +kernel
theorem p_27_3_0_0_0_valid : p_27_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_3_0_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_0_0_0

section Prof_p_27_3_1_0_0
def p_27_3_1_0_0 : Profile := ⟨HS98, ML188, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_3_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML136).getD i (fun _ => 0)
private theorem p_27_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 0) i k = p_27_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_seedLimit_eq : p_27_3_1_0_0.seedLimit = (7744316291471835466762827 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0.history p_27_3_1_0_0_seedTab p_27_3_1_0_0_seedRun]; decide +kernel
private def p_27_3_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML137).getD i (fun _ => 0)
private theorem p_27_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 2) i k = p_27_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 2) p_27_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_pointLimit_eq : p_27_3_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 2) (fun _ => p_27_3_1_0_0.initialMass) p_27_3_1_0_0_pointTab p_27_3_1_0_0_pointRun]; decide +kernel
theorem p_27_3_1_0_0_valid : p_27_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_3_1_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_1_0_0

section Prof_p_27_8_0_0_0
def p_27_8_0_0_0 : Profile := ⟨HS99, ML191, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML189).getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = (4873884526819655375933 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]; decide +kernel
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML190).getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]; decide +kernel
theorem p_27_8_0_0_0_valid : p_27_8_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_8_0_0_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_0_0_0

section Prof_p_27_8_8_0_0
def p_27_8_8_0_0 : Profile := ⟨HS100, ML192, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_8_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML189).getD i (fun _ => 0)
private theorem p_27_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 0) i k = p_27_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_seedLimit_eq : p_27_8_8_0_0.seedLimit = (376282991316460590746383 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0.history p_27_8_8_0_0_seedTab p_27_8_8_0_0_seedRun]; decide +kernel
private def p_27_8_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML190).getD i (fun _ => 0)
private theorem p_27_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 2) i k = p_27_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 2) p_27_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_pointLimit_eq : p_27_8_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 2) (fun _ => p_27_8_8_0_0.initialMass) p_27_8_8_0_0_pointTab p_27_8_8_0_0_pointRun]; decide +kernel
theorem p_27_8_8_0_0_valid : p_27_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_8_8_0_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_8_0_0

section Prof_p_27_9_0_0_0
def p_27_9_0_0_0 : Profile := ⟨HS101, ML193, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_9_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML189).getD i (fun _ => 0)
private theorem p_27_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 0) i k = p_27_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_seedLimit_eq : p_27_9_0_0_0.seedLimit = (4844538706381898662133 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0.history p_27_9_0_0_0_seedTab p_27_9_0_0_0_seedRun]; decide +kernel
private def p_27_9_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML190).getD i (fun _ => 0)
private theorem p_27_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 2) i k = p_27_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 2) p_27_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_pointLimit_eq : p_27_9_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 2) (fun _ => p_27_9_0_0_0.initialMass) p_27_9_0_0_0_pointTab p_27_9_0_0_0_pointRun]; decide +kernel
theorem p_27_9_0_0_0_valid : p_27_9_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_9_0_0_0 W67 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_0_0_0

section Prof_p_27_9_1_0_0
def p_27_9_1_0_0 : Profile := ⟨HS102, ML194, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_9_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML189).getD i (fun _ => 0)
private theorem p_27_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 0) i k = p_27_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_seedLimit_eq : p_27_9_1_0_0.seedLimit = (4832854012865559500633 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0.history p_27_9_1_0_0_seedTab p_27_9_1_0_0_seedRun]; decide +kernel
private def p_27_9_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML190).getD i (fun _ => 0)
private theorem p_27_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 2) i k = p_27_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 2) p_27_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_pointLimit_eq : p_27_9_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 2) (fun _ => p_27_9_1_0_0.initialMass) p_27_9_1_0_0_pointTab p_27_9_1_0_0_pointRun]; decide +kernel
theorem p_27_9_1_0_0_valid : p_27_9_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_9_1_0_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_1_0_0

section Prof_p_27_9_8_0_0
def p_27_9_8_0_0 : Profile := ⟨HS103, ML195, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_9_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML189).getD i (fun _ => 0)
private theorem p_27_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 0) i k = p_27_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_seedLimit_eq : p_27_9_8_0_0.seedLimit = (373958802337790259013423 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0.history p_27_9_8_0_0_seedTab p_27_9_8_0_0_seedRun]; decide +kernel
private def p_27_9_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML190).getD i (fun _ => 0)
private theorem p_27_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 2) i k = p_27_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 2) p_27_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_pointLimit_eq : p_27_9_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 2) (fun _ => p_27_9_8_0_0.initialMass) p_27_9_8_0_0_pointTab p_27_9_8_0_0_pointRun]; decide +kernel
theorem p_27_9_8_0_0_valid : p_27_9_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_9_8_0_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_8_0_0

section Prof_p_27_9_9_0_0
def p_27_9_9_0_0 : Profile := ⟨HS104, ML196, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_9_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML189).getD i (fun _ => 0)
private theorem p_27_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 0) i k = p_27_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_seedLimit_eq : p_27_9_9_0_0.seedLimit = (373033374611296197422623 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0.history p_27_9_9_0_0_seedTab p_27_9_9_0_0_seedRun]; decide +kernel
private def p_27_9_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML190).getD i (fun _ => 0)
private theorem p_27_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 2) i k = p_27_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 2) p_27_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_pointLimit_eq : p_27_9_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 2) (fun _ => p_27_9_9_0_0.initialMass) p_27_9_9_0_0_pointTab p_27_9_9_0_0_pointRun]; decide +kernel
theorem p_27_9_9_0_0_valid : p_27_9_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_9_9_0_0 W70 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_9_0_0

section Prof_p_30_16_16_0_0
def p_30_16_16_0_0 : Profile := ⟨HS105, ML199, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_30_16_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML197).getD i (fun _ => 0)
private theorem p_30_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 0) i k = p_30_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_seedLimit_eq : p_30_16_16_0_0.seedLimit = (832079322625977283646429 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0.history p_30_16_16_0_0_seedTab p_30_16_16_0_0_seedRun]; decide +kernel
private def p_30_16_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML198).getD i (fun _ => 0)
private theorem p_30_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 2) i k = p_30_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 2) p_30_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_pointLimit_eq : p_30_16_16_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 2) (fun _ => p_30_16_16_0_0.initialMass) p_30_16_16_0_0_pointTab p_30_16_16_0_0_pointRun]; decide +kernel
theorem p_30_16_16_0_0_valid : p_30_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_16_16_0_0 W71 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_16_16_0_0

section Prof_p_30_24_24_0_0
def p_30_24_24_0_0 : Profile := ⟨HS106, ML202, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_30_24_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML200).getD i (fun _ => 0)
private theorem p_30_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 0) i k = p_30_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_seedLimit_eq : p_30_24_24_0_0.seedLimit = (752287583942394708519287 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0.history p_30_24_24_0_0_seedTab p_30_24_24_0_0_seedRun]; decide +kernel
private def p_30_24_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML201).getD i (fun _ => 0)
private theorem p_30_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 2) i k = p_30_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 2) p_30_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_pointLimit_eq : p_30_24_24_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 2) (fun _ => p_30_24_24_0_0.initialMass) p_30_24_24_0_0_pointTab p_30_24_24_0_0_pointRun]; decide +kernel
theorem p_30_24_24_0_0_valid : p_30_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_24_24_0_0 W72 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_24_0_0

section Prof_p_30_24_8_0_0
def p_30_24_8_0_0 : Profile := ⟨HS107, ML205, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_30_24_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML203).getD i (fun _ => 0)
private theorem p_30_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 0) i k = p_30_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_seedLimit_eq : p_30_24_8_0_0.seedLimit = (752287583942394708519287 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0.history p_30_24_8_0_0_seedTab p_30_24_8_0_0_seedRun]; decide +kernel
private def p_30_24_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML204).getD i (fun _ => 0)
private theorem p_30_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 2) i k = p_30_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 2) p_30_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_pointLimit_eq : p_30_24_8_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 2) (fun _ => p_30_24_8_0_0.initialMass) p_30_24_8_0_0_pointTab p_30_24_8_0_0_pointRun]; decide +kernel
theorem p_30_24_8_0_0_valid : p_30_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_24_8_0_0 W73 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_8_0_0

section Prof_p_30_8_8_0_0
def p_30_8_8_0_0 : Profile := ⟨HS108, ML208, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_30_8_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML206).getD i (fun _ => 0)
private theorem p_30_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 0) i k = p_30_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_seedLimit_eq : p_30_8_8_0_0.seedLimit = (1882287401383670470266017 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0.history p_30_8_8_0_0_seedTab p_30_8_8_0_0_seedRun]; decide +kernel
private def p_30_8_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML207).getD i (fun _ => 0)
private theorem p_30_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 2) i k = p_30_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 2) p_30_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_pointLimit_eq : p_30_8_8_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 2) (fun _ => p_30_8_8_0_0.initialMass) p_30_8_8_0_0_pointTab p_30_8_8_0_0_pointRun]; decide +kernel
theorem p_30_8_8_0_0_valid : p_30_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_30_8_8_0_0 W74 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_8_8_0_0

section Prof_p_31_0_0_0_0
def p_31_0_0_0_0 : Profile := ⟨HS109, ML211, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML209).getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = (33081709299607088964548501 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]; decide +kernel
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML210).getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]; decide +kernel
theorem p_31_0_0_0_0_valid : p_31_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_0_0_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_0_0_0_0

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

section Prof_p_31_11_0_0_0
def p_31_11_0_0_0 : Profile := ⟨HS110, ML214, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_11_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML212).getD i (fun _ => 0)
private theorem p_31_11_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 0) i k = p_31_11_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_seedLimit_eq : p_31_11_0_0_0.seedLimit = (36036792247781851671261 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0.history p_31_11_0_0_0_seedTab p_31_11_0_0_0_seedRun]; decide +kernel
private def p_31_11_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML213).getD i (fun _ => 0)
private theorem p_31_11_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 2) i k = p_31_11_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 2) p_31_11_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_pointLimit_eq : p_31_11_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 2) (fun _ => p_31_11_0_0_0.initialMass) p_31_11_0_0_0_pointTab p_31_11_0_0_0_pointRun]; decide +kernel
theorem p_31_11_0_0_0_valid : p_31_11_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_11_0_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_0_0_0

section Prof_p_31_11_1_0_0
def p_31_11_1_0_0 : Profile := ⟨HS111, ML215, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_11_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML212).getD i (fun _ => 0)
private theorem p_31_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 0) i k = p_31_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_seedLimit_eq : p_31_11_1_0_0.seedLimit = (35943314699651138379261 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0.history p_31_11_1_0_0_seedTab p_31_11_1_0_0_seedRun]; decide +kernel
private def p_31_11_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML213).getD i (fun _ => 0)
private theorem p_31_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 2) i k = p_31_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 2) p_31_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_pointLimit_eq : p_31_11_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 2) (fun _ => p_31_11_1_0_0.initialMass) p_31_11_1_0_0_pointTab p_31_11_1_0_0_pointRun]; decide +kernel
theorem p_31_11_1_0_0_valid : p_31_11_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_11_1_0_0 W76 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_1_0_0

section Prof_p_31_11_8_0_0
def p_31_11_8_0_0 : Profile := ⟨HS112, ML218, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_11_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML216).getD i (fun _ => 0)
private theorem p_31_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 0) i k = p_31_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_seedLimit_eq : p_31_11_8_0_0.seedLimit = (1737273812832966564433217 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0.history p_31_11_8_0_0_seedTab p_31_11_8_0_0_seedRun]; decide +kernel
private def p_31_11_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML217).getD i (fun _ => 0)
private theorem p_31_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 2) i k = p_31_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 2) p_31_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_pointLimit_eq : p_31_11_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 2) (fun _ => p_31_11_8_0_0.initialMass) p_31_11_8_0_0_pointTab p_31_11_8_0_0_pointRun]; decide +kernel
theorem p_31_11_8_0_0_valid : p_31_11_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_11_8_0_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_8_0_0

section Prof_p_31_11_9_0_0
def p_31_11_9_0_0 : Profile := ⟨HS113, ML219, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_11_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML216).getD i (fun _ => 0)
private theorem p_31_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 0) i k = p_31_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_seedLimit_eq : p_31_11_9_0_0.seedLimit = (1732646674200496256479217 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0.history p_31_11_9_0_0_seedTab p_31_11_9_0_0_seedRun]; decide +kernel
private def p_31_11_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML217).getD i (fun _ => 0)
private theorem p_31_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 2) i k = p_31_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 2) p_31_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_pointLimit_eq : p_31_11_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 2) (fun _ => p_31_11_9_0_0.initialMass) p_31_11_9_0_0_pointTab p_31_11_9_0_0_pointRun]; decide +kernel
theorem p_31_11_9_0_0_valid : p_31_11_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_11_9_0_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_9_0_0

section Prof_p_31_13_9_0_0
def p_31_13_9_0_0 : Profile := ⟨HS114, ML222, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_13_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML220).getD i (fun _ => 0)
private theorem p_31_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 0) i k = p_31_13_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_seedLimit_eq : p_31_13_9_0_0.seedLimit = (10246013207217177447409 / 8488078454700 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0.history p_31_13_9_0_0_seedTab p_31_13_9_0_0_seedRun]; decide +kernel
private def p_31_13_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML221).getD i (fun _ => 0)
private theorem p_31_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 2) i k = p_31_13_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 2) p_31_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_pointLimit_eq : p_31_13_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 2) (fun _ => p_31_13_9_0_0.initialMass) p_31_13_9_0_0_pointTab p_31_13_9_0_0_pointRun]; decide +kernel
theorem p_31_13_9_0_0_valid : p_31_13_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_13_9_0_0 W78 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_13_9_0_0

section Prof_p_31_15_11_0_0
def p_31_15_11_0_0 : Profile := ⟨HS115, ML225, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_15_11_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML223).getD i (fun _ => 0)
private theorem p_31_15_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 0) i k = p_31_15_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_seedLimit_eq : p_31_15_11_0_0.seedLimit = (438464547029003493295441 / 415915844280300 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0.history p_31_15_11_0_0_seedTab p_31_15_11_0_0_seedRun]; decide +kernel
private def p_31_15_11_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML224).getD i (fun _ => 0)
private theorem p_31_15_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 2) i k = p_31_15_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 2) p_31_15_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_pointLimit_eq : p_31_15_11_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 2) (fun _ => p_31_15_11_0_0.initialMass) p_31_15_11_0_0_pointTab p_31_15_11_0_0_pointRun]; decide +kernel
theorem p_31_15_11_0_0_valid : p_31_15_11_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_15_11_0_0 W79 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_11_0_0

section Prof_p_31_15_15_0_0
def p_31_15_15_0_0 : Profile := ⟨HS116, ML228, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML226).getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = (173471063727770967830129 / 166366337712120 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]; decide +kernel
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML227).getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]; decide +kernel
theorem p_31_15_15_0_0_valid : p_31_15_15_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_15_15_0_0 W80 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_15_0_0

section Prof_p_31_15_7_0_0
def p_31_15_7_0_0 : Profile := ⟨HS117, ML231, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_15_7_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML229).getD i (fun _ => 0)
private theorem p_31_15_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 0) i k = p_31_15_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_seedLimit_eq : p_31_15_7_0_0.seedLimit = (894284829548442031046749 / 831831688560600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0.history p_31_15_7_0_0_seedTab p_31_15_7_0_0_seedRun]; decide +kernel
private def p_31_15_7_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML230).getD i (fun _ => 0)
private theorem p_31_15_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 2) i k = p_31_15_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 2) p_31_15_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_pointLimit_eq : p_31_15_7_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 2) (fun _ => p_31_15_7_0_0.initialMass) p_31_15_7_0_0_pointTab p_31_15_7_0_0_pointRun]; decide +kernel
theorem p_31_15_7_0_0_valid : p_31_15_7_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_15_7_0_0 W81 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_7_0_0

section Prof_p_31_16_0_0_0
def p_31_16_0_0_0 : Profile := ⟨HS118, ML234, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_16_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML232).getD i (fun _ => 0)
private theorem p_31_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 0) i k = p_31_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_seedLimit_eq : p_31_16_0_0_0.seedLimit = (826376540912004501471329 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0.history p_31_16_0_0_0_seedTab p_31_16_0_0_0_seedRun]; decide +kernel
private def p_31_16_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML233).getD i (fun _ => 0)
private theorem p_31_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 2) i k = p_31_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 2) p_31_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_pointLimit_eq : p_31_16_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 2) (fun _ => p_31_16_0_0_0.initialMass) p_31_16_0_0_0_pointTab p_31_16_0_0_0_pointRun]; decide +kernel
theorem p_31_16_0_0_0_valid : p_31_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_16_0_0_0 W82 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_16_0_0_0

section Prof_p_31_17_0_0_0
def p_31_17_0_0_0 : Profile := ⟨HS119, ML235, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_17_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML232).getD i (fun _ => 0)
private theorem p_31_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 0) i k = p_31_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_seedLimit_eq : p_31_17_0_0_0.seedLimit = (821440573914373822210169 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0.history p_31_17_0_0_0_seedTab p_31_17_0_0_0_seedRun]; decide +kernel
private def p_31_17_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML233).getD i (fun _ => 0)
private theorem p_31_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 2) i k = p_31_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 2) p_31_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_pointLimit_eq : p_31_17_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 2) (fun _ => p_31_17_0_0_0.initialMass) p_31_17_0_0_0_pointTab p_31_17_0_0_0_pointRun]; decide +kernel
theorem p_31_17_0_0_0_valid : p_31_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_17_0_0_0 W82 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_0_0_0

section Prof_p_31_17_17_0_0
def p_31_17_17_0_0 : Profile := ⟨HS120, ML236, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_17_17_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML197).getD i (fun _ => 0)
private theorem p_31_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 0) i k = p_31_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_seedLimit_eq : p_31_17_17_0_0.seedLimit = (819475208464925575245869 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0.history p_31_17_17_0_0_seedTab p_31_17_17_0_0_seedRun]; decide +kernel
private def p_31_17_17_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML198).getD i (fun _ => 0)
private theorem p_31_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 2) i k = p_31_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 2) p_31_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_pointLimit_eq : p_31_17_17_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 2) (fun _ => p_31_17_17_0_0.initialMass) p_31_17_17_0_0_pointTab p_31_17_17_0_0_pointRun]; decide +kernel
theorem p_31_17_17_0_0_valid : p_31_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_17_17_0_0 W83 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_17_0_0

section Prof_p_31_19_0_0_0
def p_31_19_0_0_0 : Profile := ⟨HS121, ML239, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_19_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML237).getD i (fun _ => 0)
private theorem p_31_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 0) i k = p_31_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_seedLimit_eq : p_31_19_0_0_0.seedLimit = (770485167084996483239669 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0.history p_31_19_0_0_0_seedTab p_31_19_0_0_0_seedRun]; decide +kernel
private def p_31_19_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML238).getD i (fun _ => 0)
private theorem p_31_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 2) i k = p_31_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 2) p_31_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_pointLimit_eq : p_31_19_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 2) (fun _ => p_31_19_0_0_0.initialMass) p_31_19_0_0_0_pointTab p_31_19_0_0_0_pointRun]; decide +kernel
theorem p_31_19_0_0_0_valid : p_31_19_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_19_0_0_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_0_0_0

section Prof_p_31_19_16_0_0
def p_31_19_16_0_0 : Profile := ⟨HS122, ML242, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_19_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML240).getD i (fun _ => 0)
private theorem p_31_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 0) i k = p_31_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_seedLimit_eq : p_31_19_16_0_0.seedLimit = (770485167084996483239669 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0.history p_31_19_16_0_0_seedTab p_31_19_16_0_0_seedRun]; decide +kernel
private def p_31_19_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML241).getD i (fun _ => 0)
private theorem p_31_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 2) i k = p_31_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 2) p_31_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_pointLimit_eq : p_31_19_16_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 2) (fun _ => p_31_19_16_0_0.initialMass) p_31_19_16_0_0_pointTab p_31_19_16_0_0_pointRun]; decide +kernel
theorem p_31_19_16_0_0_valid : p_31_19_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_19_16_0_0 W85 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_16_0_0

section Prof_p_31_19_17_0_0
def p_31_19_17_0_0 : Profile := ⟨HS123, ML243, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_19_17_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML240).getD i (fun _ => 0)
private theorem p_31_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 0) i k = p_31_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_seedLimit_eq : p_31_19_17_0_0.seedLimit = (768519801635548236275369 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0.history p_31_19_17_0_0_seedTab p_31_19_17_0_0_seedRun]; decide +kernel
private def p_31_19_17_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML241).getD i (fun _ => 0)
private theorem p_31_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 2) i k = p_31_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 2) p_31_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_pointLimit_eq : p_31_19_17_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 2) (fun _ => p_31_19_17_0_0.initialMass) p_31_19_17_0_0_pointTab p_31_19_17_0_0_pointRun]; decide +kernel
theorem p_31_19_17_0_0_valid : p_31_19_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_19_17_0_0 W85 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_17_0_0

section Prof_p_31_19_1_0_0
def p_31_19_1_0_0 : Profile := ⟨HS124, ML244, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_19_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML237).getD i (fun _ => 0)
private theorem p_31_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 0) i k = p_31_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_seedLimit_eq : p_31_19_1_0_0.seedLimit = (768519801635548236275369 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0.history p_31_19_1_0_0_seedTab p_31_19_1_0_0_seedRun]; decide +kernel
private def p_31_19_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML238).getD i (fun _ => 0)
private theorem p_31_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 2) i k = p_31_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 2) p_31_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_pointLimit_eq : p_31_19_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 2) (fun _ => p_31_19_1_0_0.initialMass) p_31_19_1_0_0_pointTab p_31_19_1_0_0_pointRun]; decide +kernel
theorem p_31_19_1_0_0_valid : p_31_19_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_19_1_0_0 W84 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_1_0_0

section Prof_p_31_19_3_0_0
def p_31_19_3_0_0 : Profile := ⟨HS125, ML247, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_19_3_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML245).getD i (fun _ => 0)
private theorem p_31_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 0) i k = p_31_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_seedLimit_eq : p_31_19_3_0_0.seedLimit = (720467532857623115364869 / 647750416740245 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0.history p_31_19_3_0_0_seedTab p_31_19_3_0_0_seedRun]; decide +kernel
private def p_31_19_3_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML246).getD i (fun _ => 0)
private theorem p_31_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 2) i k = p_31_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 2) p_31_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_pointLimit_eq : p_31_19_3_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 2) (fun _ => p_31_19_3_0_0.initialMass) p_31_19_3_0_0_pointTab p_31_19_3_0_0_pointRun]; decide +kernel
theorem p_31_19_3_0_0_valid : p_31_19_3_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_19_3_0_0 W86 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_3_0_0

section Prof_p_31_1_0_0_0
def p_31_1_0_0_0 : Profile := ⟨HS126, ML248, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_1_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML209).getD i (fun _ => 0)
private theorem p_31_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 0) i k = p_31_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_seedLimit_eq : p_31_1_0_0_0.seedLimit = (32884270619701861794102101 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0.history p_31_1_0_0_0_seedTab p_31_1_0_0_0_seedRun]; decide +kernel
private def p_31_1_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML210).getD i (fun _ => 0)
private theorem p_31_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 2) i k = p_31_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 2) p_31_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_pointLimit_eq : p_31_1_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 2) (fun _ => p_31_1_0_0_0.initialMass) p_31_1_0_0_0_pointTab p_31_1_0_0_0_pointRun]; decide +kernel
theorem p_31_1_0_0_0_valid : p_31_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_1_0_0_0 W75 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_0_0_0

section Prof_p_31_1_1_0_0
def p_31_1_1_0_0 : Profile := ⟨HS127, ML249, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_1_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML209).getD i (fun _ => 0)
private theorem p_31_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 0) i k = p_31_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_seedLimit_eq : p_31_1_1_0_0.seedLimit = (32805656001723931915530101 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0.history p_31_1_1_0_0_seedTab p_31_1_1_0_0_seedRun]; decide +kernel
private def p_31_1_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML210).getD i (fun _ => 0)
private theorem p_31_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 2) i k = p_31_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 2) p_31_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_pointLimit_eq : p_31_1_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 2) (fun _ => p_31_1_1_0_0.initialMass) p_31_1_1_0_0_pointTab p_31_1_1_0_0_pointRun]; decide +kernel
theorem p_31_1_1_0_0_valid : p_31_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_1_1_0_0 W87 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_1_0_0

section Prof_p_31_20_0_0_0
def p_31_20_0_0_0 : Profile := ⟨HS128, ML252, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML250).getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = (2265308162742846748553941 / 1784618495100675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML251).getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
theorem p_31_20_0_0_0_valid : p_31_20_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_20_0_0_0 W88 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_0_0_0

section Prof_p_31_21_0_0_0
def p_31_21_0_0_0 : Profile := ⟨HS129, ML253, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_21_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML250).getD i (fun _ => 0)
private theorem p_31_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 0) i k = p_31_21_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_seedLimit_eq : p_31_21_0_0_0.seedLimit = (2251709069994272428140541 / 1784618495100675 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0.history p_31_21_0_0_0_seedTab p_31_21_0_0_0_seedRun]; decide +kernel
private def p_31_21_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML251).getD i (fun _ => 0)
private theorem p_31_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 2) i k = p_31_21_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 2) p_31_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_pointLimit_eq : p_31_21_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 2) (fun _ => p_31_21_0_0_0.initialMass) p_31_21_0_0_0_pointTab p_31_21_0_0_0_pointRun]; decide +kernel
theorem p_31_21_0_0_0_valid : p_31_21_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_21_0_0_0 W88 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_21_0_0_0

section Prof_p_31_24_0_0_0
def p_31_24_0_0_0 : Profile := ⟨HS130, ML256, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_24_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML254).getD i (fun _ => 0)
private theorem p_31_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 0) i k = p_31_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_seedLimit_eq : p_31_24_0_0_0.seedLimit = (966585896859035347179 / 770214526445 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0.history p_31_24_0_0_0_seedTab p_31_24_0_0_0_seedRun]; decide +kernel
private def p_31_24_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML255).getD i (fun _ => 0)
private theorem p_31_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 2) i k = p_31_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 2) p_31_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_pointLimit_eq : p_31_24_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 2) (fun _ => p_31_24_0_0_0.initialMass) p_31_24_0_0_0_pointTab p_31_24_0_0_0_pointRun]; decide +kernel
theorem p_31_24_0_0_0_valid : p_31_24_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_24_0_0_0 W89 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_0_0_0

section Prof_p_31_24_8_0_0
def p_31_24_8_0_0 : Profile := ⟨HS131, ML257, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_24_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML203).getD i (fun _ => 0)
private theorem p_31_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 0) i k = p_31_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_seedLimit_eq : p_31_24_8_0_0.seedLimit = (746917068939461957648087 / 610009904944440 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0.history p_31_24_8_0_0_seedTab p_31_24_8_0_0_seedRun]; decide +kernel
private def p_31_24_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML204).getD i (fun _ => 0)
private theorem p_31_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 2) i k = p_31_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 2) p_31_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_pointLimit_eq : p_31_24_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 2) (fun _ => p_31_24_8_0_0.initialMass) p_31_24_8_0_0_pointTab p_31_24_8_0_0_pointRun]; decide +kernel
theorem p_31_24_8_0_0_valid : p_31_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_31_24_8_0_0 W90 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_8_0_0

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

namespace p_27_25_25_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737870882427,23160536920,572457912,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41321473877,8235546794,685959706],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,417349868673,0,2189199992],
![3492077870854,0,58649791649,0],
![41663864952020,0,0,0],
![0,908281801652,61435337955,0],
![20482783813185,2636475513,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369966834292,100557674335,17748096852,496337725]
  | some i => match i.val with
    | 1 => ![440666000434,125947794068,17778117294,406539197]
    | 3 => ![440666000434,125947794068,17778117294,406539197]
    | 4 => ![440666000434,125947794068,17778117294,406539197]
    | 5 => ![1473669695051,100557674335,17748096852,472489821]
    | 7 => ![1533505249432,100899343421,18091257422,458729843]
    | 9 => ![1493764144698,100561592881,17764715628,468168174]
    | 10 => ![1585289775595,101064574357,18543387120,446822072]
    | 12 => ![1440314630924,101755601964,21086579344,480160263]
    | 13 => ![1821958142914,100557674335,17748096852,468337419]
    | 15 => ![1461830960781,100557674335,17748096852,475212321]
    | 16 => ![1654975485448,101659668511,18854901746,439208297]
    | 17 => ![1578272119436,100557674335,17748096852,468337419]
    | 18 => ![1750384210587,103305403314,22563156183,416853940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,90219103,90219103,121998984,90219103,90219103,79277319,95481128,90219103,90219103,90219103,90219103,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504,117840504,117840504,117840504,117840504,122726252,122726252,133663588,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,69472026,103358207,100432974,149811416,167105505],[3329263,3329263,3329263,3329263,3329263,3192465,3192465,2913582,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5781749,3819102,3942763,2574182,2286179]⟩,
⟨49888,100853174055,12847812147,0,0,0,0,[122625199,122625199,122625199,122625199,122625199,126046743,126046743,136167285,126046743,126046743,110759779,96714964,126046743,126046743,126046743,126046743,96714964,96714964,96714964,96714964,70403452,103774476,100837463,149992074,167105505],[3195294,3195294,3195294,3195294,3195294,3099493,3099493,2858600,3099493,3099493,3557404,4099936,3099493,3099493,3099493,3099493,4099936,4099936,4099936,4099936,5703280,3801505,3925663,2571173,2286179]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348,119447348,119447348,119447348,119447348,123841372,123841372,133784840,123841372,123841372,108821875,95495279,123841372,123841372,123841372,123841372,95495279,95495279,95495279,95495279,69784827,103378366,100452563,149872086,167105505],[3284272,3284272,3284272,3284272,3284272,3161242,3161242,2910920,3161242,3161242,3624786,4151497,3161242,3161242,3161242,3161242,4151497,4151497,4151497,4151497,5753356,3818250,3941934,2573171,2286179]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096,126766096,126766096,126766096,126766096,128920450,128920450,139271728,128920450,128920450,113284962,97311647,128920450,128920450,128920450,128920450,97311647,97311647,97311647,97311647,71209550,104290628,101339006,150148424,167105505],[3079352,3079352,3079352,3079352,3079352,3019031,3019031,2790426,3019031,3019031,3469602,4074712,3019031,3019031,3019031,3019031,4074712,4074712,4074712,4074712,5639109,3782340,3904461,2568569,2286179]⟩,
⟨51784,101709047412,13191960577,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,120875261,120875261,158023658,120875261,120875261,106215494,99807087,120875261,120875261,120875261,120875261,99807087,99807087,99807087,99807087,68952808,106238303,104368504,149710709,167105505],[3403943,3403943,3403943,3403943,3403943,3244292,3244292,2437421,3244292,3244292,3715411,3969221,3244292,3244292,3244292,3244292,3969221,3969221,3969221,3969221,5828878,3714618,3779632,2575859,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729133,123729133,133663588,123729132,123729133,124825684,95481128,142054013,142054013,142054013,142054013,95481128,95481128,95481129,95481129,74893624,103358207,100432974,150862983,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3133682,4152095,2729326,2729326,2729326,2729326,4152095,4152095,4152095,4152095,5347211,3819102,3942763,2556670,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,122069279,122069279,133663588,122069279,122069279,107264702,95481128,122069279,122069279,122069279,122069279,95481128,95481128,95481128,95481128,69287740,103358207,100432974,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3210860,3210860,2913582,3210860,3210860,3678930,4152095,3210860,3210860,3210860,3210860,4152095,4152095,4152095,4152095,5798477,3819102,3942763,2574777,2286179]⟩,
⟨48940,101613157114,13066320790,0,0,0,0,[132338444,132338444,132338444,132338444,132338444,131204183,131204183,141738825,131204183,131204183,116683067,99460652,132787559,132787559,132787559,132787559,99460652,99460652,99460652,99460652,72294306,104700813,101737582,150358822,167105505],[2942683,2942683,2942683,2942683,2942683,2967592,2967592,2736247,2967592,2967592,3361671,3983866,2932820,2932820,2932820,2932820,3983866,3983866,3983866,3983866,5552756,3768077,3887612,2565065,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,112942749,95481128,128531005,128531005,128531005,128531005,95481128,95481128,95481128,95481128,71100308,103358207,100432974,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3481501,4152095,3029935,3029935,3029935,3029935,4152095,4152095,4152095,4152095,5647805,3819102,3942763,2568922,2286179]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,138082121,138082121,168796599,138082121,138082121,121335504,104942525,138082121,138082121,138082121,138082121,104942525,104942525,104942525,104942525,73779475,109199496,106108944,150646884,167105505],[2775142,2775142,2775142,2775142,2775142,2816550,2816550,2258016,2816550,2816550,3231405,3759673,2816550,2816550,2816550,2816550,3759673,3759673,3759673,3759673,5434527,3611656,3719116,2560268,2286179]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994,109547994,109547994,109547994,109547994,116971401,116971401,133663588,116971401,116971401,102785095,95481128,116971401,116971401,116971401,116971401,95481128,95481128,95481128,95481128,67857743,103358206,100432974,149498312,167105505],[3599538,3599538,3599538,3599538,3599538,3353598,3353598,2913582,3353598,3353598,3843330,4152095,3353598,3353598,3353598,3353598,4152095,4152095,4152095,4152095,5928277,3819102,3942763,2579396,2286179]⟩]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 106485910676582123 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 ![5000000000000,1490000000000,0,0] 106485910676582123 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 106485910676582123 ≤ 108893681132745915 := by decide +kernel
end p_27_25_25_0_0_v

namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23160536920,572457912,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4148850655,8235546794,685959706],
![0,37172623224,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175992044028,298994377438,61622442296,469146257],
![3492077870855,118348922586,0,1594444331],
![0,0,0,0],
![43752279099431,704203660483,41386911820,0],
![21292518956821,204084709822,27099950252,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345803669,100642953301,18109774226,464715529]
  | some i => match i.val with
    | 1 => ![440665989387,125947794068,17778117294,406539197]
    | 3 => ![440665989387,125947794068,17778117294,406539197]
    | 4 => ![440665989387,125947794068,17778117294,406539197]
    | 5 => ![1398256372085,100557674335,17748096826,482365829]
    | 7 => ![1472396180486,101697467598,18208789968,456504487]
    | 9 => ![1418351152941,100561592881,17764715602,474711484]
    | 10 => ![1530204735826,101064574357,18543387120,446822072]
    | 12 => ![1355558080216,102370165854,19568168538,498631133]
    | 13 => ![1821958126930,100557674335,17748096826,468337136]
    | 15 => ![1461830944797,100557674335,17748096826,468337136]
    | 16 => ![1614898187601,103096707887,19251767849,430496798]
    | 17 => ![1578272103453,100557674335,17748096826,468337136]
    | 18 => ![1750384194604,103305403314,22790657129,403252098]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,82954716,95481129,94404051,94404051,94404051,94404051,95481129,95481129,95481129,95481129,60353500,103358207,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,82954716,95481129,94404051,94404051,94404051,94404051,95481129,95481129,95481129,95481129,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,82954716,95481129,94404051,94404051,94404051,94404051,95481129,95481129,95481129,95481129,60353500,103358207,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,68298113,103936882,103936882,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5888304,3794640,3794640,2472967,2186703]⟩,
⟨49888,101650939197,12674977815,0,0,0,0,[117738667,117738667,117738667,117738667,117738667,126840528,126840528,137024804,126840528,126840528,111457293,97137555,126840528,126840528,126840528,126840528,97137555,97137555,97137555,97137555,69452202,106114675,104479908,156112998,174072210],[3332115,3332115,3332115,3332115,3332115,3077268,3077268,2839769,3077268,3077268,3533151,4082072,3077268,3077268,3077268,3077268,4082072,4082072,4082072,4082072,5783549,3718917,3775758,2469240,2186703]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841372,133784840,123841372,123841372,108821875,95495279,123841372,123841372,123841372,123841372,95495279,95495279,95495279,95495279,68610914,103944369,103956471,155949823,174072210],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,3624786,4151497,3161242,3161242,3161242,3161242,4151497,4151497,4151497,4151497,5859912,3794379,3793958,2471957,2186703]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,114276225,97311647,130048527,130048527,130048527,130048527,97311647,97311647,97311647,97311647,70352072,104905411,104842913,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3435135,4074712,2992970,2992970,2992970,2992970,4074712,4074712,4074712,4074712,5707370,3760963,3763136,2466333,2186703]⟩,
⟨51784,102323334841,13054899966,0,0,0,0,[108395822,108395822,108395822,108395822,108395822,120356764,120356764,146945236,120356764,120356764,105759881,102026401,120356764,120356764,120356764,120356764,102026401,102026401,102026401,102026401,67633452,107399995,106082619,155760235,174072210],[3639600,3639600,3639600,3639600,3639600,3258809,3258809,2621913,3258809,3258809,3731253,3875403,3258809,3258809,3258809,3258809,3875403,3875403,3875403,3875403,5948635,3674225,3720031,2475114,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729132,123729133,133663588,123729133,123729133,128503082,95481128,146238962,146238962,146238962,146238962,95481128,95481128,95481128,95481128,74893624,103936882,103936882,157168410,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3030717,4152095,2637423,2637423,2637423,2637423,4152095,4152095,4152095,4152095,5347211,3794640,3794640,2451664,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729133,123729133,110942100,95481128,126254228,126254228,126254228,126254228,95481128,95481128,95481128,95481128,69287740,103936882,103936882,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3551064,4152095,3093684,3093684,3093684,3093684,4152095,4152095,4152095,4152095,5798477,3794640,3794640,2469771,2186703]⟩,
⟨48940,103049550040,12767535237,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,133884505,133884505,144634356,133884505,133884505,118406159,100887586,134748471,134748471,134748471,134748471,100887586,100887586,100887586,100887586,71670446,108788193,105709281,156543246,174072210],[3013060,3013060,3013060,3013060,3013060,2908731,2908731,2672660,2908731,2908731,3313425,3923544,2889758,2889758,2889758,2889758,3923544,3923544,3923544,3923544,5602419,3625957,3733012,2462075,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,116620146,95481128,132715954,132715954,132715954,132715954,95481128,95481128,95481128,95481128,71100308,103936882,103936882,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3363432,4152095,2934393,2934393,2934393,2934393,4152095,4152095,4152095,4152095,5647805,3794640,3794640,2463916,2186703]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,142267070,142267070,170456466,142267070,142267070,125012902,104942525,142267070,142267070,142267070,142267070,104942525,104942525,104942525,104942525,73779475,109186945,109881014,156952311,174072210],[2775142,2775142,2775142,2775142,2775142,2724647,2724647,2230374,2724647,2724647,3128440,3759673,2724647,2724647,2724647,2724647,3759673,3759673,3759673,3759673,5434527,3612092,3587959,2455262,2186703]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171802,136302384,126171801,126171801,110869670,95789088,126171801,126171801,126171801,126171801,95789088,95789088,95789088,95789088,69264619,104099823,104363196,156076615,174072210],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,3553583,4139077,3095992,3095992,3095992,3095992,4139077,4139077,4139077,4139077,5800575,3788974,3779816,2469846,2186703]⟩]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 109109157972522346 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 ![5000000000000,1490000000000,0,0] 109109157972522346 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 109109157972522346 ≤ 111524393756792302 := by decide +kernel
end p_27_25_8_0_0_v

namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737870882427,23160536920,572457912,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5451219041,8235546794,685959706],
![0,35870254838,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,417343300022,61622442296,465779253],
![3492077870854,0,0,1506739161],
![0,0,0,91072176],
![43752279099431,908288370303,41386911820,0],
![21292518956821,0,27099950252,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369966818307,100557674335,17748096826,496338291]
  | some i => match i.val with
    | 1 => ![440665989387,125947794068,17778117294,406539197]
    | 3 => ![440665989387,125947794068,17778117294,406539197]
    | 4 => ![440665989387,125947794068,17778117294,406539197]
    | 5 => ![1473669679067,100557674335,17748096826,472489821]
    | 7 => ![1533505233448,102131591594,18091257396,458729843]
    | 9 => ![1493764459923,100561592881,17764715602,468168174]
    | 10 => ![1585289759610,101064574357,18543387120,446822072]
    | 12 => ![1425598787884,102370165854,19568168538,483544474]
    | 13 => ![1821958126930,100557674335,17748096826,468337134]
    | 15 => ![1461830944797,100557674335,17748096826,475212321]
    | 16 => ![1689294351763,102628992598,18515060943,446868819]
    | 17 => ![1578272103453,100557674335,17748096826,468337134]
    | 18 => ![1750384194604,103305403314,23281792048,416853940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,125890356708,17769044132,135946601,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,125890356708,17769044132,135946601,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504,117840504,117840504,117840504,117840504,122726252,122726252,133663588,122726252,122726252,107841997,95481129,122726252,122726252,122726252,122726252,95481129,95481129,95481129,95481129,69472026,103936882,103936882,156116843,174072210],[3329263,3329263,3329263,3329263,3329263,3192465,3192465,2913582,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5781749,3794640,3794640,2469176,2186703]⟩,
⟨49888,102084867903,12580967969,0,0,0,0,[122625199,122625199,122625199,122625199,122625199,126046743,126046743,136167285,126046743,126046743,110759779,96714964,126046743,126046743,126046743,126046743,96714964,96714964,96714964,96714964,70403452,106944153,104341370,156297501,174072210],[3195294,3195294,3195294,3195294,3195294,3099493,3099493,2858600,3099493,3099493,3557404,4099936,3099493,3099493,3099493,3099493,4099936,4099936,4099936,4099936,5703280,3690075,3780575,2466167,2186703]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348,119447348,119447348,119447348,119447348,123841372,123841372,133784840,123841372,123841372,108821875,95495279,123841372,123841372,123841372,123841372,95495279,95495279,95495279,95495279,69784827,103944369,103956471,156177514,174072210],[3284272,3284272,3284272,3284272,3284272,3161242,3161242,2910920,3161242,3161242,3624786,4151497,3161242,3161242,3161242,3161242,4151497,4151497,4151497,4151497,5753356,3794379,3793958,2468165,2186703]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096,126766096,126766096,126766096,126766096,128920450,128920450,139271728,128920450,128920450,113284962,97311647,128920450,128920450,128920450,128920450,97311647,97311647,97311647,97311647,71209550,104905411,104842913,156453851,174072210],[3079352,3079352,3079352,3079352,3079352,3019031,3019031,2790426,3019031,3019031,3469602,4074712,3019031,3019031,3019031,3019031,4074712,4074712,4074712,4074712,5639109,3760963,3763136,2463563,2186703]⟩,
⟨51784,102323334841,13054899966,0,0,0,0,[113996536,113996536,113996536,113996536,113996536,120058608,120058608,146945236,120058608,120058608,105497885,102026401,120058608,120058608,120058608,120058608,102026401,102026401,102026401,102026401,68723730,107399995,106082619,155971704,174072210],[3444860,3444860,3444860,3444860,3444860,3267158,3267158,2621913,3267158,3267158,3740363,3875403,3267158,3267158,3267158,3267158,3875403,3875403,3875403,3875403,5849671,3674225,3720031,2471593,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,124825684,95481128,142054013,142054013,142054013,142054013,95481128,95481128,95481128,95481128,74893624,103936882,103936882,157168410,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3133682,4152095,2729326,2729326,2729326,2729326,4152095,4152095,4152095,4152095,5347211,3794640,3794640,2451664,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,122069279,122069279,133663588,122069279,122069279,107264702,95481128,122069279,122069279,122069279,122069279,95481128,95481128,95481128,95481128,69287740,103936882,103936882,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3210860,3210860,2913582,3210860,3210860,3678930,4152095,3210860,3210860,3210860,3210860,4152095,4152095,4152095,4152095,5798477,3794640,3794640,2469771,2186703]⟩,
⟨48940,102582045152,12864781404,0,0,0,0,[135082705,135082705,135082705,135082705,135082705,128908993,128908993,139259350,128908993,128908993,118356560,98238752,134692026,134692026,134692026,134692026,98238752,98238752,98238752,98238752,72828525,107894533,104840914,156767866,174072210],[2882418,2882418,2882418,2882418,2882418,3019352,3019352,2790697,3019352,3019352,3314814,4035520,2890997,2890997,2890997,2890997,4035520,4035520,4035520,4035520,5510229,3657030,3763206,2458334,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,112942749,95481128,128531005,128531005,128531005,128531005,95481128,95481129,95481128,95481128,71100308,103936882,103936882,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3481501,4152095,3029935,3029935,3029935,3029935,4152095,4152095,4152095,4152095,5647805,3794640,3794640,2463916,2186703]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,138082121,138082121,174039783,138082121,138082121,121335504,104942525,138082121,138082121,138082121,138082121,104942525,104942525,104942525,104942525,73779475,109186945,110459922,156952311,174072210],[2775142,2775142,2775142,2775142,2775142,2816550,2816550,2187094,2816550,2816550,3231405,3759673,2816550,2816550,2816550,2816550,3759673,3759673,3759673,3759673,5434527,3612092,3567830,2455262,2186703]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994,109547994,109547994,109547994,109547994,116971401,116971401,133663588,116971401,116971401,102785095,95481128,116971401,116971401,116971401,116971401,95481128,95481128,95481128,95481128,67857743,103936882,103936882,155803739,174072210],[3599538,3599538,3599538,3599538,3599538,3353598,3353598,2913582,3353598,3353598,3843330,4152095,3353598,3353598,3353598,3353598,4152095,4152095,4152095,4152095,5928277,3794640,3794640,2474390,2186703]⟩]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 108629095710163437 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 ![5000000000000,1490000000000,0,0] 108629095710163437 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 108629095710163437 ≤ 111015730270696630 := by decide +kernel
end p_27_25_9_0_0_v

namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1257453309521,31842924400,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41332181137,0,597718127],
![0,0,8280957488,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1945051542310,417349868673,0,567171973],
![3492077870854,0,58649791649,1622028021],
![0,0,0,0],
![41663864952020,908281801652,38583987548,0],
![20482783813184,2636475512,26605490647,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1129491613623,113097445143,19640032964,500034361]
  | some i => match i.val with
    | 1 => ![440666000435,123612441670,18305164509,407709847]
    | 3 => ![440666000435,123612441670,18305164509,407709847]
    | 4 => ![440666000435,123612441670,18305164509,407709847]
    | 5 => ![1072235787513,91864579596,18275144068,556578997]
    | 7 => ![1138707114083,93272324046,19688705042,496835113]
    | 9 => ![1001984703908,91879205402,18337172971,564092817]
    | 10 => ![1173517018361,93722864176,20168171047,477714287]
    | 12 => ![1016094207039,91960406168,21163939326,556239184]
    | 13 => ![1376680113629,91864579596,18275144068,556578997]
    | 15 => ![1109179169878,91864579596,18275144068,556578997]
    | 16 => ![1112391897117,91864579596,18275144068,556578997]
    | 17 => ![1198454566872,91864579596,18275144068,556578997]
    | 18 => ![1190666518594,94169485563,22392704879,469859950]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,94216138,95481128,107219764,107219764,107219764,107219764,95481128,95481128,95481128,95481128,60353501,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,4209539,4152095,3680492,3680492,3680492,3680492,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,94216138,95481128,107219764,107219764,107219764,107219764,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,4209539,4152095,3680492,3680492,3680492,3680492,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,94216138,95481128,107219764,107219764,107219764,107219764,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,4209539,4152095,3680492,3680492,3680492,3680492,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,123422442,123422442,133332273,123422442,123422442,113603304,95481128,129282729,129282729,129282729,129282729,95481128,95481128,95481128,95481128,66542346,103358206,100432974,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,3172972,3172972,2920858,3172972,3172972,3458533,4152095,3009787,3009787,3009787,3009787,4152095,4152095,4152095,4152095,6047674,3819102,3942763,2583645,2286179]⟩,
⟨49888,93229585679,14499448373,0,0,0,0,[109441754,109441754,109441754,109441754,109441754,132971458,132971458,143647998,132971458,132971458,116844663,100564777,132971458,132971458,132971458,132971458,100564777,100564777,100564777,100564777,67577065,105073321,102099548,149443872,167105505],[3603232,3603232,3603232,3603232,3603232,2928782,2928782,2694321,2928782,2928782,3357146,3937191,2928782,2928782,2928782,2928782,3937191,3937191,3937191,3937191,5953754,3755125,3872310,2580302,2286179]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,123841372,123841373,133784840,123841372,123841372,110177639,95533945,125384257,125384257,125384257,125384257,95533945,95533945,95533945,95533945,65448792,103433451,100506090,149031074,167105505],[4117423,4117423,4117423,4117423,4117423,3161242,3161242,2910920,3161242,3161242,3577645,4149862,3118042,3118042,3118042,3118042,4149862,4149862,4149862,4149862,6148261,3815921,3939672,2587177,2286179]⟩,
⟨58946,93679923134,20158052080,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,134903189,134903189,146949484,134903189,134903189,118542114,102191769,134903189,134903189,134903189,134903189,102191769,102191769,102191769,102191769,68118931,105622233,102632925,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,2886360,2886360,2621842,2886360,2886360,3309618,3868412,2886360,2886360,2886360,2886360,3868412,3868412,3868412,3868412,5904569,3736039,3849763,2578552,2286179]⟩,
⟨51784,91918257964,15376494272,0,0,0,0,[97657353,97657353,97657353,97657353,97657353,126167229,126167229,154411430,126167229,126167229,110865651,95827178,126167229,126167229,126167229,126167229,95827178,95827178,95827178,95827178,65668422,104132527,103838451,149073674,167105505],[4060098,4060098,4060098,4060098,4060098,3096120,3096120,2497576,3096120,3096120,3553723,4137466,3096120,3096120,3096120,3096120,4137466,4137466,4137466,4137466,6127000,3787837,3798801,2586467,2286179]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422442,123422442,133332273,123422442,123422442,128449016,95481128,146177434,146177434,146177434,146177434,95481128,95481128,95481128,95481128,71281451,103358206,100432974,150162370,167105505],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3032231,4152095,2638774,2638774,2638774,2638774,4152095,4152095,4152095,4152095,5633385,3819102,3942763,2568337,2286179]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,123422442,123422442,133332273,123422442,123422442,115404796,95481128,131332862,131332862,131332862,131332862,95481128,95481129,95481129,95481129,67117425,103358207,100432974,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3172972,3172972,2920858,3172972,3172972,3397462,4152095,2964766,2964766,2964766,2964766,4152095,4152095,4152095,4152095,5995475,3819102,3942763,2581787,2286179]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591,106912591,106912591,106912591,106912591,123422441,123422441,133332273,123422441,123422441,115561450,95481128,131511137,131511137,131511137,131511137,95481128,95481128,95481128,95481128,67167433,103358206,100432974,149364420,167105505],[3691173,3691173,3691173,3691173,3691173,3172972,3172972,2920858,3172972,3172972,3393075,4152095,2960851,2960851,2960851,2960851,4152095,4152095,4152095,4152095,5990936,3819102,3942763,2581625,2286179]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,119758147,95481128,136287059,136287059,136287059,136287059,95481128,95481128,95481128,95481128,68507118,103358206,100432974,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3275570,4152095,2855970,2855970,2855970,2855970,4152095,4152095,4152095,4152095,5869333,3819102,3942763,2577298,2286179]⟩,
⟨50132,94126343610,14308870606,0,0,0,0,[114435602,114435602,114435602,114435602,114435602,135854869,135854869,163376341,135854869,135854869,119378374,103804608,135854869,135854869,135854869,135854869,103804608,103804608,103804608,103804608,68385886,108353398,105286792,149600750,167105505],[3429594,3429594,3429594,3429594,3429594,2865461,2865461,2348281,2865461,2865461,3286204,3800231,2865461,2865461,2865461,2865461,3800231,3800231,3800231,3800231,5880337,3641075,3747703,2577690,2286179]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055,108556055,108556055,108556055,108556055,132460061,132460061,143095541,132460061,132460061,116395289,100292523,132460061,132460061,132460061,132460061,100292523,100292523,100292523,100292523,67433614,104981468,102010295,149416048,167105505],[3634028,3634028,3634028,3634028,3634028,2940012,2940012,2706453,2940012,2940012,3369728,3948700,2940012,2940012,2940012,2940012,3948700,3948700,3948700,3948700,5966774,3758319,3876083,2580766,2286179]⟩]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 106919009599175587 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 ![5000000000000,1490000000000,0,0] 106919009599175587 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 106919009599175587 ≤ 109427433855639436 := by decide +kernel
end p_27_26_24_0_0_v

namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1223423609411,31842924400,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![88196589501,2972418150,10029463887,0],
![1786394860,61327999501,0,532004510],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,251908432298,0,539469388],
![4094530840596,148639774994,66880874645,1354476737],
![0,0,0,0],
![42889165728390,699356885981,33802408356,0],
![21290732561959,202758340540,27677514969,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206067731,94581240497,18706156153,537251348]
  | some i => match i.val with
    | 1 => ![440665989387,123612441670,18305164509,407709847]
    | 3 => ![440665989387,123612441670,18305164509,407709847]
    | 4 => ![440665989387,123612441670,18305164509,407709847]
    | 5 => ![1072235771528,91864579596,18275144043,548409691]
    | 7 => ![1150461435811,93366515628,19505674931,505630895]
    | 9 => ![1008211417004,91879205402,18337172946,560626801]
    | 10 => ![1173517007313,92965148210,20335860140,477714048]
    | 12 => ![1002716172908,91936342508,21454713896,563685744]
    | 13 => ![1376680097643,91864579596,18275144043,548409691]
    | 15 => ![1109179153893,91864579596,18275144043,548409691]
    | 16 => ![1112391881131,91864579596,18275144043,548409691]
    | 17 => ![1198454550886,91864579596,18275144043,548409691]
    | 18 => ![1201760512596,93735685471,22270643244,465085471]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411047,115463911,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411047,115463910,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463911,112196064,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,123422442,123422442,133332273,123422442,123422442,116244660,101767891,132288643,132288643,132288643,132288643,101767891,101767891,101767891,101767891,70599892,115463910,112196064,155548606,174072210],[3831998,3831998,3831998,3831998,3831998,3172972,3172972,2920858,3172972,3172972,3373946,3886331,2943777,2943777,2943777,2943777,3886331,3886331,3886331,3886331,5687642,3395806,3507463,2478639,2186703]⟩,
⟨49888,93323734889,14479051122,0,0,0,0,[110571478,110571478,110571478,110571478,110571478,131735323,131735323,142312611,131735323,131735323,120059203,106193453,136629666,136629666,136629666,136629666,106193453,106193453,106193453,106193453,71817585,116957001,113646897,155784788,174072210],[3563951,3563951,3563951,3563951,3563951,2955928,2955928,2723647,2955928,2955928,3267141,3716177,2848446,2848446,2848446,2848446,3716177,3716177,3716177,3716177,5590706,3354001,3457017,2474705,2186703]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764,96899764,96899764,96899764,96899764,123841372,123841372,133784840,123841372,123841372,113122632,101990919,128735716,128735716,128735716,128735716,101990919,101990919,101990919,101990919,69603266,115478450,112269179,155355301,174072210],[4092124,4092124,4092124,4092124,4092124,3161242,3161242,2910920,3161242,3161242,3475246,3876903,3024203,3024203,3024203,3024203,3876903,3876903,3876903,3876903,5769837,3395399,3504921,2481858,2186703]⟩,
⟨58946,92922548025,20325665738,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,133014760,133014760,148172941,133014760,133014760,121183470,108613412,137909103,137909103,137909103,137909103,108613412,108613412,108613412,108613412,72176477,116557997,114593672,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,2927831,2927831,2601467,2927831,2927831,3235662,3632034,2820349,2820349,2820349,2820349,3632034,3632034,3632034,3632034,5562136,3365173,3424097,2473546,2186703]⟩,
⟨51784,91894205129,15381860972,0,0,0,0,[96371576,96371576,96371576,96371576,96371576,123536401,123536401,156532799,123536401,123536401,112854648,103327433,128430744,128430744,128430744,128430744,103327433,103327433,103327433,103327433,69517719,115535251,115944262,155338709,174072210],[4114453,4114453,4114453,4114453,4114453,3169781,3169781,2462249,3169781,3169781,3484564,3820403,3032742,3032742,3032742,3032742,3820403,3820403,3820403,3820403,5777602,3393809,3382357,2482134,2186703]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422441,133332273,123422441,123422441,131090373,101767891,149183348,149183348,149183348,149183348,101767891,101767891,101767891,101767891,75338997,115463910,112196064,156467797,174072210],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2970091,3886331,2584641,2584641,2584641,2584641,3886331,3886331,3886331,3886331,5316402,3395806,3507463,2463331,2186703]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,123422442,123422442,133332273,123422442,123422442,118046152,101767890,134338776,134338776,134338776,134338776,101767890,101767890,101767891,101767890,71174971,115463910,112196064,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3172972,3172972,2920858,3172972,3172972,3323505,3886331,2898755,2898755,2898755,2898755,3886331,3886331,3886331,3886331,5641862,3395806,3507463,2476781,2186703]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591,106912591,106912591,106912591,106912591,123422442,123422442,133332273,123422442,123422442,118202806,101767890,134517051,134517051,134517051,134517051,101767890,101767890,101767890,101767890,71224979,115463910,112196064,155669847,174072210],[3691173,3691173,3691173,3691173,3691173,3172972,3172972,2920858,3172972,3172972,3319119,3886331,2894840,2894840,2894840,2894840,3886331,3886331,3886331,3886331,5637881,3395806,3507463,2476620,2186703]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,122399504,101767890,139292973,139292973,139292973,139292973,101767890,101767891,101767891,101767890,72564664,115463910,112196064,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3201614,3886331,2789959,2789959,2789959,2789959,3886331,3886331,3886331,3886331,5531234,3395806,3507463,2472292,2186703]⟩,
⟨50132,93692738661,14403443492,0,0,0,0,[115501859,115501859,115501859,115501859,115501859,134582089,134582089,162485809,134582089,134582089,122560714,112214111,139476433,139476433,139476433,139476433,112214111,112214111,112214111,112214111,72616126,117323996,116906010,155939672,174072210],[3394744,3394744,3394744,3394744,3394744,2893412,2893412,2363112,2893412,2893412,3197100,3506836,2785930,2785930,2785930,2785930,3506836,3506836,3506836,3506836,5527137,3343725,3355428,2472126,2186703]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,126171801,126171801,136302384,126171801,126171801,115170427,103231579,131066145,131066145,131066145,131066145,103231579,103231579,103231579,103231579,70256971,115957728,112675905,155482093,174072210],[3921503,3921503,3921503,3921503,3921503,3095992,3095992,2855633,3095992,3095992,3404043,3824455,2970623,2970623,2970623,2970623,3824455,3824455,3824455,3824455,5714940,3381980,3490779,2479746,2186703]⟩]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 108663936084772831 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 ![5000000000000,1490000000000,0,0] 108663936084772831 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 108663936084772831 ≤ 111081824373656581 := by decide +kernel
end p_27_27_0_0_0_v

namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,33997005822,0,0],
![1376297949562,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41482530343,0,566497188],
![0,0,8734407033,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2030057906524,307090762356,61622442296,600894664],
![3492077870854,110252537667,0,1371623750],
![43752279099431,0,0,91072176],
![0,706558780882,40440844752,0],
![21292518956821,201729589424,28046017321,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750514773019,89560148967,17821694498,587799652]
  | some i => match i.val with
    | 1 => ![440665989388,125621681924,17851714966,407046737]
    | 3 => ![440665989388,125621681924,17851714966,407046737]
    | 4 => ![440665989388,125621681924,17851714966,407046737]
    | 5 => ![766524422147,89560148967,17821694498,587799652]
    | 7 => ![966372948055,92051033969,19249197364,538175264]
    | 9 => ![792602162264,91760385436,17845947649,587799652]
    | 10 => ![829017132453,96605455592,19530228649,529345308]
    | 12 => ![688627178321,89560148967,18311787666,643087892]
    | 13 => ![1024775361121,89560148967,17821694498,587799652]
    | 15 => ![829652193925,89560148967,17821694498,587799652]
    | 16 => ![635058298701,91395269404,17821694498,699658583]
    | 17 => ![835597395361,90618754283,17846477332,587799652]
    | 18 => ![670643888575,89560148967,20745302873,661170299]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,102502457,102502457,130023911,102502457,102502457,90070947,95481129,102502457,102502457,102502457,102502457,95481129,95481129,95481129,95481129,60353501,103358207,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3855278,3855278,2993511,3855278,3855278,4418908,4152095,3855278,3855278,3855278,3855278,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,102502457,102502457,130023911,102502457,102502457,90070947,95481129,102502457,102502457,102502457,102502457,95481129,95481129,95481129,95481129,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3855278,3855278,2993511,3855278,3855278,4418908,4152095,3855278,3855278,3855278,3855278,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,102502457,102502457,130023911,102502457,102502457,90070947,95481129,102502457,102502457,102502457,102502457,95481129,95481129,95481129,95481129,60353500,103358206,103936882,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3855278,3855278,2993511,3855278,3855278,4418908,4152095,3855278,3855278,3855278,3855278,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,89519080514,17512091413,0,0,0,0,[94590002,94590002,94590002,94590002,94590002,118912827,118912827,130023911,118912827,118912827,104491065,95481128,118912827,118912827,118912827,118912827,95481128,95481129,95481129,95481129,64956746,103936882,103936882,155241065,174072210],[4190656,4190656,4190656,4190656,4190656,3299239,3299239,2993511,3299239,3299239,3775370,4152095,3299239,3299239,3299239,3299239,4152095,4152095,4152095,4152095,6198776,3794640,3794640,2483760,2186703]⟩,
⟨49888,92008844997,14763919568,0,0,0,0,[119251580,119251580,119251580,119251580,119251580,130003144,130003144,140441353,130003144,130003144,114236347,100614904,130003144,130003144,130003144,130003144,100614904,100614904,100614904,100614904,68067672,108696196,105619888,155844456,174072210],[3289754,3289754,3289754,3289754,3289754,2993967,2993967,2764740,2993967,2993967,3436522,3935072,2993967,2993967,2993967,2993967,3935072,3935072,3935072,3935072,5909221,3629156,3736121,2473712,2186703]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[97808022,97808022,97808022,97808022,97808022,120359971,120359971,130023911,120359971,120359971,105762699,95481129,120359971,120359971,120359971,120359971,95481129,95481129,95481129,95481129,65362682,106964169,103936882,155319800,174072210],[4053729,4053729,4053729,4053729,4053729,3258720,3258720,2993511,3258720,3258720,3731155,4152095,3258720,3258720,3258720,3258720,4152095,4152095,4152095,4152095,6157101,3689379,3794640,2482449,2186703]⟩,
⟨58946,96561217822,19520396659,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122380763,122380763,142295065,122380763,122380763,107538409,101528424,122380763,122380763,122380763,122380763,101528424,101528424,101528424,101528424,65929531,108382314,105919368,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3202139,3202139,2724032,3202139,3202139,3669413,3896454,3202139,3202139,3202139,3202139,3896454,3896454,3896454,3896454,6103299,3640070,3725708,2480618,2186703]⟩,
⟨51784,89519080514,15911801870,0,0,0,0,[84977376,84977376,84977376,84977376,84977376,114590027,114590027,133599626,114590027,114590027,100692535,95481129,114590027,114590027,114590027,114590027,95481129,95481129,95481129,95481129,63744164,103936882,104514562,155005874,174072210],[4694025,4694025,4694025,4694025,4694025,3424224,3424224,2914987,3424224,3424224,3931790,4152095,3424224,3424224,3424224,3424224,4152095,4152095,4152095,4152095,6323266,3794640,3774553,2487677,2186703]⟩,
⟨46746,89519080514,13232027496,0,0,0,0,[126458483,126458483,126458483,126458483,126458483,119115948,119115948,130023911,119115948,119115948,117084230,95481128,133244090,133244090,133244090,133244090,95481128,95481128,95481128,95481128,68976784,103936882,103936882,156020787,174072210],[3087965,3087965,3087965,3087965,3087965,3293551,3293551,2993511,3293551,3293551,3350438,4152095,2922795,2922795,2922795,2922795,4152095,4152095,4152095,4152095,5826702,3794640,3794640,2470775,2186703]⟩,
⟨49416,89519080514,15110927439,0,0,0,0,[102380079,102380079,102380079,102380079,102380079,119115948,119115948,130023911,119115948,119115948,107569395,95481128,122416026,122416026,122416026,122416026,95481128,95481128,95481128,95481128,65939422,103936882,103936882,155431663,174072210],[3860451,3860451,3860451,3860451,3860451,3293551,3293551,2993511,3293551,3293551,3668335,4152095,3201151,3201151,3201151,3201151,4152095,4152095,4152095,4152095,6102401,3794640,3794640,2480586,2186703]⟩,
⟨48940,90421509606,15394306768,0,0,0,0,[78366912,78366912,78366912,78366912,78366912,111617301,111617301,130023911,111617301,111617301,98080341,95481128,111617301,111617301,111617301,111617301,95481128,95481128,95481128,95481128,62910290,105661922,103936882,154844137,174072210],[5106946,5106946,5106946,5106946,5106946,3527587,3527587,2993511,3527587,3527587,4042217,4152095,3527587,3527587,3527587,3527587,4152095,4152095,4152095,4152095,6408875,3734659,3794640,2490370,2186703]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,120359971,120359971,130023911,120359971,120359971,107859302,95481128,122745945,122745945,122745945,122745945,95481128,95481128,95481128,95481128,66031967,105959550,103936882,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3258720,3258720,2993511,3258720,3258720,3658255,4152095,3191914,3191914,3191914,3191914,4152095,4152095,4152095,4152095,6094001,3724310,3794640,2480287,2186703]⟩,
⟨50132,89519080514,15313753436,0,0,0,0,[82758200,82758200,82758200,82758200,82758200,113592063,113592063,151356945,113592063,113592063,99815604,95481128,113592063,113592063,113592063,113592063,95481128,95481128,95481128,95481128,63464227,103936882,107383374,154951578,174072210],[4826012,4826012,4826012,4826012,4826012,3458924,3458924,2548443,3458924,3458924,3968861,4152095,3458924,3458924,3458924,3458924,4152095,4152095,4152095,4152095,6352005,3794640,3674803,2488581,2186703]⟩,
⟨45067,89519080514,14715101231,0,0,0,0,[92614411,92614411,92614411,92614411,92614411,118024404,118024404,130023911,118024404,118024404,103710389,95481128,118024404,118024404,118024404,118024404,95481128,95481128,95481128,95481128,64707535,103936882,103936882,155192728,174072210],[4290441,4290441,4290441,4290441,4290441,3324114,3324114,2993511,3324114,3324114,3804214,4152095,3324114,3324114,3324114,3324114,4152095,4152095,4152095,4152095,6224361,3794640,3794640,2484565,2186703]⟩]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 103054071757101072 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 ![5000000000000,1490000000000,0,0] 103054071757101072 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 103054071757101072 ≤ 105441134201805406 := by decide +kernel
end p_27_27_11_0_0_v

namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1385437580174,33639628056,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![232463855953,3573544233,0,492370957],
![1620044753,60877222624,10482913431,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2049114821259,262320805798,0,1729190689],
![4094530840596,138227401494,66880874645,0],
![0,0,0,164755436],
![40800751580979,902115226520,28282401141,0],
![20481163768432,2636475512,26927487660,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750230280476,89917526733,17821694523,588043244]
  | some i => match i.val with
    | 1 => ![440666000434,125621681924,17851714966,407046737]
    | 3 => ![440666000434,125621681924,17851714966,407046737]
    | 4 => ![440666000434,125621681924,17851714966,407046737]
    | 5 => ![757384725949,89917526733,17821694523,588043244]
    | 7 => ![958967201265,91677195490,19263441562,537923402]
    | 9 => ![783462466067,91760385436,17845947649,588043244]
    | 10 => ![829017143499,96573854798,19537222179,529345415]
    | 12 => ![679487477886,89917526733,19476554538,652277876]
    | 13 => ![1043459870065,89917526733,17821694523,588043244]
    | 15 => ![844471162703,89917526733,17821694523,588043244]
    | 16 => ![661504027994,89917526733,17821694523,670360284]
    | 17 => ![835597411345,90618754283,17846477332,588043244]
    | 18 => ![661504188140,89917526733,20845841661,670360284]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,103009648,103009648,130023911,103009648,103009648,101852330,93253934,115909897,115909897,115909897,115909897,93253934,93253934,93253934,93253934,64411046,115463910,112196064,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3833837,3833837,2993511,3833837,3833837,3882761,4258139,3383319,3383319,3383319,3383319,4258139,4258139,4258139,4258139,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,103009648,103009648,130023911,103009648,103009648,101852330,93253934,115909897,115909897,115909897,115909897,93253934,93253934,93253934,93253934,64411046,115463910,112196064,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3833837,3833837,2993511,3833837,3833837,3882761,4258139,3383319,3383319,3383319,3383319,4258139,4258139,4258139,4258139,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,103009648,103009648,130023911,103009648,103009648,101852330,93253934,115909897,115909897,115909897,115909897,93253934,93253934,93253934,93253934,64411046,115463910,112196064,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3833837,3833837,2993511,3833837,3833837,3882761,4258139,3383319,3383319,3383319,3383319,4258139,4258139,4258139,4258139,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,89876297514,17432848412,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912827,130023911,118912827,118912827,115826770,101767890,131813076,131813076,131813076,131813076,101767891,101767890,101767890,101767890,68872021,115463910,112196064,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2993511,3299239,3299239,3385647,3886331,2954220,2954220,2954220,2954220,3886331,3886331,3886331,3886331,5836211,3395806,3507463,2589226,2286179]⟩,
⟨49888,91635174688,14844874545,0,0,0,0,[118337663,118337663,118337663,118337663,118337663,130099346,130099346,140545279,130099346,130099346,125656586,106952881,142999595,142999595,142999595,142999595,106952881,106952881,106952881,106952881,72009932,117213216,113895860,149516668,167105505],[3315343,3315343,3315343,3315343,3315343,2991854,2991854,2762458,2991854,2991854,3110417,3689772,2708560,2708560,2708560,2708560,3689772,3689772,3689772,3689772,5575394,3346827,3448361,2579090,2286179]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[96680180,96680180,96680180,96680180,96680180,120359971,120359971,130023911,120359971,120359971,117098404,101767890,133260220,133260220,133260220,133260220,101767890,101767890,101767890,101767890,69277957,115463910,112196064,148986778,167105505],[4101407,4101407,4101407,4101407,4101407,3258720,3258720,2993511,3258720,3258720,3350042,3886331,2922440,2922440,2922440,2922440,3886331,3886331,3886331,3886331,5799365,3395806,3507463,2587914,2286179]⟩,
⟨58946,96529631244,19527387042,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122887954,122887954,142346089,122887954,122887954,119319793,107840331,135788203,135788203,135788203,135788203,107840331,107840331,107840331,107840331,69987077,117512622,114186793,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3187937,3187937,2722912,3187937,3187937,3287844,3658915,2866925,2866925,2866925,2866925,3658915,3658915,3658915,3658915,5736426,3338444,3438245,2585624,2286179]⟩,
⟨51784,89876297514,15832099148,0,0,0,0,[83849534,83849534,83849534,83849534,83849534,114590027,114590027,142100291,114590027,114590027,112028240,101767890,127490276,127490276,127490276,127490276,101767891,101767891,101767891,101767891,67659439,115463910,114147083,148672852,167105505],[4761104,4761104,4761104,4761104,4761104,3424224,3424224,2728309,3424224,3424224,3513299,3886331,3059075,3059075,3059075,3059075,3886331,3886331,3886331,3886331,5946276,3395806,3439625,2593142,2286179]⟩,
⟨46746,89876297514,13155014998,0,0,0,0,[128764178,128764178,128764178,128764178,128764178,119115948,119115948,130023911,119115948,119115948,129776733,101767890,147688401,147688401,147688401,147688401,101767890,101767890,101767890,101767890,73325181,115463910,112196064,149771773,167105505],[3023407,3023407,3023407,3023407,3023407,3293551,3293551,2993511,3293551,3293551,2998939,3886331,2609537,2609537,2609537,2609537,3886331,3886331,3886331,3886331,5470692,3395806,3507463,2574842,2286179]⟩,
⟨49416,89876297514,15033983218,0,0,0,0,[104208733,104208733,104208733,104208733,104208733,119115948,119115948,130023911,119115948,119115948,120073391,101767890,136645812,136645812,136645812,136645812,101767890,101767890,101767890,101767890,70227643,115463910,112196064,149170978,167105505],[3785187,3785187,3785187,3785187,3785187,3293551,3293551,2993511,3293551,3293551,3266744,3886331,2848092,2848092,2848092,2848092,3886331,3886331,3886331,3886331,5717275,3395806,3507463,2584847,2286179]⟩,
⟨48940,89876297514,15507716890,0,0,0,0,[81630358,81630358,81630358,81630358,81630358,113592063,113592063,130023911,113592063,113592063,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67379502,115463910,112196064,148618556,167105505],[4893092,4893092,4893092,4893092,4893092,3458924,3458924,2993511,3458924,3458924,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5971686,3395806,3507463,2594047,2286179]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,120359971,120359971,130023911,120359971,120359971,119640685,101767890,136153385,136153385,136153385,136153385,101767890,101767890,101767890,101767890,70089513,115463910,112196064,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3258720,3258720,2993511,3258720,3258720,3278859,3886331,2858905,2858905,2858905,2858905,3886331,3886331,3886331,3886331,5728271,3395806,3507463,2585293,2286179]⟩,
⟨50132,89876297514,15235841404,0,0,0,0,[81630358,81630358,81630358,81630358,81630358,113592063,113592063,152090592,113592063,113592063,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67379502,115463910,115761082,148618556,167105505],[4893092,4893092,4893092,4893092,4893092,3458924,3458924,2536226,3458924,3458924,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5971686,3395806,3387486,2594047,2286179]⟩,
⟨45067,89876297514,14646932911,0,0,0,0,[92579285,92579285,92579285,92579285,92579285,118515798,118515798,130023911,118515798,118515798,115477893,101767890,131416047,131416047,131416047,131416047,101767890,101767890,101767890,101767890,68760651,115463910,112196064,148886442,167105505],[4292215,4292215,4292215,4292215,4292215,3310355,3310355,2993511,3310355,3310355,3395415,3886331,2962939,2962939,2962939,2962939,3886331,3886331,3886331,3886331,5846320,3395806,3507463,2589585,2286179]⟩]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 103086474151049303 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 ![5000000000000,1490000000000,0,0] 103086474151049303 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 103086474151049303 ≤ 105498830843806580 := by decide +kernel
end p_27_27_19_0_0_v

namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,33639628056,0,0],
![1385437580174,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![232463855953,3573544233,0,0],
![1620060737,60877222624,10482913431,492370957],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2049114821259,400548207292,0,573029087],
![4094530840596,0,66880874645,1156161602],
![0,0,0,164755436],
![42889165728390,700454953137,33480411343,0],
![21290898896084,201660273386,27999511982,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750230264492,89917526733,17821694499,588043244]
  | some i => match i.val with
    | 1 => ![440665989387,125621681924,17851714966,407046737]
    | 3 => ![440665989387,125621681924,17851714966,407046737]
    | 4 => ![440665989387,125621681924,17851714966,407046737]
    | 5 => ![757384709965,89917526733,17821694499,588043244]
    | 7 => ![958967190219,91677195490,19263441562,537923402]
    | 9 => ![783462450083,91760385436,17845947649,588043244]
    | 10 => ![829017132452,96573854798,19537222179,529345415]
    | 12 => ![679487466839,89917526733,19476570680,652277876]
    | 13 => ![1043459854081,89917526733,17821694499,588043244]
    | 15 => ![844471146720,89917526733,17821694499,588043244]
    | 16 => ![661504012010,89917526733,17821694499,670360284]
    | 17 => ![835597395360,90618754283,17846477332,588043244]
    | 18 => ![661504177093,89917526733,20845857803,670360284]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,103009648,103009648,130023911,103009648,103009648,101852330,93253934,115909897,115909897,115909897,115909897,93253934,93253934,93253934,93253934,64411047,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3833837,3833837,2993511,3833837,3833837,3882761,4258139,3383319,3383319,3383319,3383319,4258139,4258139,4258139,4258139,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,103009648,103009648,130023911,103009648,103009648,101852330,93253934,115909897,115909897,115909897,115909897,93253934,93253934,93253934,93253934,64411046,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3833837,3833837,2993511,3833837,3833837,3882761,4258139,3383319,3383319,3383319,3383319,4258139,4258139,4258139,4258139,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,103009648,103009648,130023911,103009648,103009648,101852330,93253934,115909897,115909897,115909897,115909897,93253934,93253934,93253934,93253934,64411047,115463910,112196064,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,3833837,3833837,2993511,3833837,3833837,3882761,4258139,3383319,3383319,3383319,3383319,4258139,4258139,4258139,4258139,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,89876297514,17432848412,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912827,130023911,118912827,118912827,115826770,101767890,131813076,131813076,131813076,131813076,101767891,101767891,101767891,101767891,68872021,115463910,112196064,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2993511,3299239,3299239,3385647,3886331,2954220,2954220,2954220,2954220,3886331,3886331,3886331,3886331,5836211,3395806,3507463,2484220,2186703]⟩,
⟨49888,91635174688,14844874545,0,0,0,0,[118337663,118337663,118337663,118337663,118337663,130099346,130099346,140545279,130099346,130099346,125656586,106952881,142999595,142999595,142999595,142999595,106952881,106952881,106952881,106952881,72009932,117213216,113895860,155822096,174072210],[3315343,3315343,3315343,3315343,3315343,2991854,2991854,2762458,2991854,2991854,3110417,3689772,2708560,2708560,2708560,2708560,3689772,3689772,3689772,3689772,5575394,3346827,3448361,2474084,2186703]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[96680180,96680180,96680180,96680180,96680180,120359971,120359971,130023911,120359971,120359971,117098404,101767890,133260220,133260220,133260220,133260220,101767890,101767890,101767890,101767890,69277957,115463910,112196064,155292205,174072210],[4101407,4101407,4101407,4101407,4101407,3258720,3258720,2993511,3258720,3258720,3350042,3886331,2922440,2922440,2922440,2922440,3886331,3886331,3886331,3886331,5799365,3395806,3507463,2482909,2186703]⟩,
⟨58946,96529631244,19527387042,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,122887954,122887954,142346089,122887954,122887954,119319793,107840331,135788203,135788203,135788203,135788203,107840331,107840331,107840331,107840331,69987077,117512622,114186793,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3187937,3187937,2722912,3187937,3187937,3287844,3658915,2866925,2866925,2866925,2866925,3658915,3658915,3658915,3658915,5736426,3338444,3438245,2480618,2186703]⟩,
⟨51784,89876297514,15832099148,0,0,0,0,[83849534,83849534,83849534,83849534,83849534,114590027,114590027,142100291,114590027,114590027,112028240,101767890,127490276,127490276,127490276,127490276,101767891,101767891,101767891,101767891,67659439,115463910,114147083,154978279,174072210],[4761104,4761104,4761104,4761104,4761104,3424224,3424224,2728309,3424224,3424224,3513299,3886331,3059075,3059075,3059075,3059075,3886331,3886331,3886331,3886331,5946276,3395806,3439625,2488136,2186703]⟩,
⟨46746,89876297514,13155014998,0,0,0,0,[128764178,128764178,128764178,128764178,128764178,119115948,119115948,130023911,119115948,119115948,129776733,101767890,147688401,147688401,147688401,147688401,101767890,101767890,101767890,101767890,73325181,115463910,112196064,156077200,174072210],[3023407,3023407,3023407,3023407,3023407,3293551,3293551,2993511,3293551,3293551,2998939,3886331,2609537,2609537,2609537,2609537,3886331,3886331,3886331,3886331,5470692,3395806,3507463,2469836,2186703]⟩,
⟨49416,89876297514,15033983218,0,0,0,0,[104208733,104208733,104208733,104208733,104208733,119115948,119115948,130023911,119115948,119115948,120073391,101767890,136645812,136645812,136645812,136645812,101767891,101767890,101767890,101767890,70227643,115463910,112196064,155476405,174072210],[3785187,3785187,3785187,3785187,3785187,3293551,3293551,2993511,3293551,3293551,3266744,3886331,2848092,2848092,2848092,2848092,3886331,3886331,3886331,3886331,5717275,3395806,3507463,2479841,2186703]⟩,
⟨48940,89876297514,15507716890,0,0,0,0,[81630358,81630358,81630358,81630358,81630358,113592063,113592063,130023911,113592063,113592063,111151309,101767890,126492312,126492312,126492312,126492312,101767890,101767890,101767890,101767890,67379502,115463910,112196064,154923983,174072210],[4893092,4893092,4893092,4893092,4893092,3458924,3458924,2993511,3458924,3458924,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5971686,3395806,3507463,2489041,2186703]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,120359971,120359971,130023911,120359971,120359971,119640685,101767890,136153385,136153385,136153385,136153385,101767890,101767890,101767890,101767890,70089513,115463910,112196064,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3258720,3258720,2993511,3258720,3258720,3278859,3886331,2858905,2858905,2858905,2858905,3886331,3886331,3886331,3886331,5728271,3395806,3507463,2480287,2186703]⟩,
⟨50132,89876297514,15235841404,0,0,0,0,[81630358,81630358,81630358,81630358,81630358,113592063,113592063,152090592,113592063,113592063,111151309,101767890,126492312,126492312,126492312,126492312,101767891,101767891,101767891,101767891,67379502,115463910,115761082,154923983,174072210],[4893092,4893092,4893092,4893092,4893092,3458924,3458924,2536226,3458924,3458924,3543790,3886331,3087017,3087017,3087017,3087017,3886331,3886331,3886331,3886331,5971686,3395806,3387486,2489041,2186703]⟩,
⟨45067,89876297514,14646932911,0,0,0,0,[92579285,92579285,92579285,92579285,92579285,118515798,118515798,130023911,118515798,118515798,115477893,101767890,131416047,131416047,131416047,131416047,101767890,101767890,101767890,101767890,68760651,115463910,112196064,155191869,174072210],[4292215,4292215,4292215,4292215,4292215,3310355,3310355,2993511,3310355,3310355,3395415,3886331,2962939,2962939,2962939,2962939,3886331,3886331,3886331,3886331,5846320,3395806,3507463,2484579,2186703]⟩]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 105186527115438167 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 ![5000000000000,1490000000000,0,0] 105186527115438167 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 105186527115438167 ≤ 107576169095217504 := by decide +kernel
end p_27_27_3_0_0_v

namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1257453309521,31842924400,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![643988252222,3994585507,11531476340,0],
![3428761131,78374576616,0,488220592],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1728218884093,426539621505,0,528099706],
![6102981255730,0,75053226633,1006800185],
![0,0,0,127920806],
![42451190241639,642185191136,53098350585,0],
![21975359828407,215869876701,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1129491768949,113097445143,19640032964,498014732]
  | some i => match i.val with
    | 1 => ![440665755581,123612441670,18305164509,407709847]
    | 3 => ![440665755581,123612441670,18305164509,407709847]
    | 4 => ![440665755581,123612441670,18305164509,407709847]
    | 5 => ![1072235574714,91864579596,18275143517,535466540]
    | 7 => ![1138992842987,93078476466,19681332498,496102480]
    | 9 => ![1001984822317,91879205402,18337173320,564092817]
    | 10 => ![1173517173687,92832138436,20365296353,477714656]
    | 12 => ![1001984822317,91864579596,21328984235,564092817]
    | 13 => ![1376680232037,91864579596,18275143517,535466540]
    | 15 => ![1109179288288,91864579596,18275143517,535466540]
    | 16 => ![1081430598796,92129188216,18581737737,526886007]
    | 17 => ![1198454354072,91864579596,18275143517,535466540]
    | 18 => ![1214877379490,93222787411,22126343357,460252692]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,125619131,95086446,142956970,142956970,142956970,142956970,95086446,95086446,95086446,95086446,67002779,127199363,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,3111466,4168780,2709496,2709496,2709496,2709496,4168780,4168780,4168780,4168780,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,125619131,95086446,142956970,142956970,142956970,142956970,95086446,95086446,95086446,95086446,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,3111466,4168780,2709496,2709496,2709496,2709496,4168780,4168780,4168780,4168780,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,125619131,95086446,142956970,142956970,142956970,142956970,95086446,95086446,95086446,95086446,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,3111466,4168780,2709496,2709496,2709496,2709496,4168780,4168780,4168780,4168780,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,123422442,123422441,133332273,123422441,123422441,145006297,107168382,165019935,165019935,165019935,165019935,107168382,107168382,107168382,107168382,73191624,127199362,123599381,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3172972,3172972,2920858,3172972,3172972,2664493,3682279,2320910,2320910,2320910,2320910,3682279,3682279,3682279,3682279,5481324,3067220,3168018,2391303,2116346]⟩,
⟨49888,93035825300,14541426198,0,0,0,0,[109469221,109469221,109469221,109469221,109469221,132921592,132921592,143594128,132921592,132921592,148261592,112225484,168724523,168724523,168724523,168724523,112225484,112225484,112225484,112225484,74230791,128905521,125257251,160994494,179897305],[3602277,3602277,3602277,3602277,3602277,2929877,2929877,2695504,2929877,2929877,2599991,3506440,2259217,2259217,2259217,2259217,3506440,3506440,3506440,3506440,5398600,3019449,3121598,2387947,2116346]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,123841372,123841372,133784840,123841372,123841372,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72098070,127219919,123672496,160580834,179897305],[4117423,4117423,4117423,4117423,4117423,3161242,3161242,2910920,3161242,3161242,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5568377,3066645,3165971,2394836,2116346]⟩,
⟨58946,92789598085,20355088709,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,134479718,134479718,148387707,134479718,134479718,149945107,113499808,170640395,170640395,170640395,170640395,113499808,113499808,113499808,113499808,74768209,128559287,126031685,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,2895660,2895660,2597891,2895660,2895660,2571955,3462132,2228153,2228153,2228153,2228153,3462132,3462132,3462132,3462132,5355886,3029143,3099915,2386211,2116346]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96301307,96301307,96301307,96301307,96301307,123422442,123422442,155615372,123422442,123422442,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72098070,127199362,127199363,160580834,179897305],[4117423,4117423,4117423,4117423,4117423,3172972,3172972,2477527,3172972,3172972,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5568377,3067220,3067220,2394836,2116346]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121,115184121,115184121,115184121,115184121,123422442,123422442,133332273,123422442,123422442,159852009,107168383,170456466,181914640,181914640,181914640,107168383,107168383,107168383,107168383,77930729,127199363,123599381,161712130,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2406973,3682279,2230374,2091980,2091980,2091980,3682279,3682279,3682279,3682279,5137119,3067220,3168018,2375996,2116346]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,123422442,123422442,133332273,123422442,123422442,146807789,107168383,167070068,167070068,167070068,167070068,107168383,107168383,107168383,107168383,73766703,127199362,123599381,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3172972,3172972,2920858,3172972,3172972,2624931,3682279,2286769,2286769,2286769,2286769,3682279,3682279,3682279,3682279,5435544,3067220,3168018,2389446,2116346]⟩,
⟨48940,92086964086,15047873888,0,0,0,0,[103936882,103936882,103936882,103936882,103936882,125493093,125493093,135569180,125493093,125493093,145454668,108270744,165530190,165530190,165530190,165530190,108270744,108270744,108270744,108270744,73334754,127571276,123960768,160820700,179897305],[3794640,3794640,3794640,3794640,3794640,3114995,3114995,2871735,3114995,3114995,2654646,3643949,2312413,2312413,2312413,2312413,3643949,3643949,3643949,3643949,5469930,3056807,3157899,2390841,2116346]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,151161141,107168382,170456466,172024265,172024265,170456466,107168382,107168382,107168382,107168382,75156396,127199362,123599381,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2551704,3682279,2230374,2211438,2211438,2230374,3682279,3682279,3682279,3682279,5329034,3067220,3168018,2384957,2116346]⟩,
⟨50132,93180071327,14515260549,0,0,0,0,[116762535,116762535,116762535,116762535,116762535,137198424,137198424,161432899,137198424,137198424,151961975,115026461,172935630,172935630,172935630,172935630,115026461,115026461,115026461,115026461,75412042,129108353,128139222,161223608,179897305],[3359446,3359446,3359446,3359446,3359446,2835956,2835956,2380646,2835956,2835956,2538368,3409049,2200430,2200430,2200430,2200430,3409049,3409049,3409049,3409049,5311349,3013770,3040905,2384131,2116346]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055,108556055,108556055,108556055,108556055,132460061,132460061,143095541,132460061,132460061,147798282,111874785,168197268,168197268,168197268,168197268,111874785,111874785,111874785,111874785,74082892,128822624,125176701,160965808,179897305],[3634028,3634028,3634028,3634028,3634028,2940012,2940012,2706453,2940012,2940012,2607707,3518634,2267997,2267997,2267997,2267997,3518634,3518634,3518634,3518634,5410373,3021770,3123854,2388425,2116346]⟩]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 115050958131120355 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 ![5000000000000,1490000000000,0,0] 115050958131120355 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 115050958131120355 ≤ 117513490477975543 := by decide +kernel
end p_27_2_0_0_0_v

namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1223423609411,31842924400,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![671791195987,3949386407,11531476340,490314781],
![3441531866,78419775717,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1734445640438,222638210310,0,527115783],
![6102981255730,203901411196,75053226633,1135704912],
![0,0,0,0],
![42451190241639,858055067835,53098350585,0],
![21975347057672,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206202126,94581240497,18706156153,537251348]
  | some i => match i.val with
    | 1 => ![440665755581,123612441670,18305164509,407709847]
    | 3 => ![440665755581,123612441670,18305164509,407709847]
    | 4 => ![440665755581,123612441670,18305164509,407709847]
    | 5 => ![1072235574714,91864579596,18275143517,533372351]
    | 7 => ![1144105607881,93068606111,19669896001,494328132]
    | 9 => ![1008211551398,91879205402,18337173320,560626801]
    | 10 => ![1173517173687,93170249775,20290469391,477714273]
    | 12 => ![1008211611319,91864579596,21328984235,560626801]
    | 13 => ![1376680232037,91864579596,18275143517,533372351]
    | 15 => ![1109179288288,91864579596,18275143517,533372351]
    | 16 => ![1081430598796,92129188216,18581737737,524791820]
    | 17 => ![1198454354072,91864579596,18275143517,533372351]
    | 18 => ![1232807445294,92521690790,21929076809,453771907]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,125315494,94856610,142611425,142611425,142611425,142611425,94856610,94856610,94856610,94856610,67002779,127199363,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,3119968,4178496,2717085,2717085,2717085,2717085,4178496,4178496,4178496,4178496,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,125315494,94856610,142611425,142611425,142611425,142611425,94856610,94856610,94856610,94856610,67002778,127199363,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,3119968,4178496,2717085,2717085,2717085,2717085,4178496,4178496,4178496,4178496,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,125315494,94856610,142611425,142611425,142611425,142611425,94856610,94856610,94856610,94856610,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,3119968,4178496,2717085,2717085,2717085,2717085,4178496,4178496,4178496,4178496,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,123422442,123422442,133332273,123422442,123422442,144702660,107168383,164674390,164674390,164674390,164674390,107168382,107168383,107168383,107168383,73191624,127199363,123599381,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3172972,3172972,2920858,3172972,3172972,2671160,3682279,2326665,2326665,2326665,2326665,3682279,3682279,3682279,3682279,5481324,3067220,3168018,2391303,2116346]⟩,
⟨49888,93025959386,14543563630,0,0,0,0,[109960608,109960608,109960608,109960608,109960608,131382611,131382611,143510688,131382611,131382611,148207268,112184364,168662701,168662701,168662701,168662701,112184364,112184364,112184364,112184364,74310378,128891648,125243771,161009931,179897305],[3585191,3585191,3585191,3585191,3585191,2963673,2963673,2697337,2963673,2963673,2600896,3507870,2260246,2260246,2260246,2260246,3507870,3507870,3507870,3507870,5392264,3019837,3121976,2387690,2116346]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764,96899764,96899764,96899764,96899764,123841372,123841373,133784840,123841372,123841372,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72194998,127219919,123672496,160599634,179897305],[4092124,4092124,4092124,4092124,4092124,3161242,3161242,2910920,3161242,3161242,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5560661,3066645,3165971,2394523,2116346]⟩,
⟨58946,93127557326,20280295408,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,133014760,133014760,147841771,133014760,133014760,149641470,113269972,170294850,170294850,170294850,170294850,113269972,113269972,113269972,113269972,74768209,129034510,125943486,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,2927831,2927831,2606983,2927831,2927831,2577012,3470123,2233066,2233066,2233066,2233066,3470123,3470123,3470123,3470123,5355886,3015837,3102384,2386211,2116346]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96899764,96899764,96899764,96899764,96899764,123422442,123422442,155615372,123422442,123422442,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72194998,127199363,127199363,160599634,179897305],[4092124,4092124,4092124,4092124,4092124,3172972,3172972,2477527,3172972,3172972,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5560661,3067220,3067220,2394523,2116346]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121,115184121,115184121,115184121,115184121,123422442,123422442,133332273,123422442,123422442,159548372,107168383,181569095,181569095,181569095,181569095,107168382,107168383,107168383,107168383,77930729,127199363,123599381,161712130,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2412029,3682279,2096154,2096154,2096154,2096154,3682279,3682279,3682279,3682279,5137119,3067220,3168018,2375996,2116346]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,123422442,123422442,133332273,123422442,123422442,146504152,107168382,166724523,166724523,166724523,166724523,107168382,107168382,107168382,107168382,73766703,127199362,123599381,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3172972,3172972,2920858,3172972,3172972,2631599,3682279,2292523,2292523,2292523,2292523,3682279,3682279,3682279,3682279,5435544,3067220,3168018,2389446,2116346]⟩,
⟨48940,92086964086,15047873888,0,0,0,0,[103936882,103936882,103936882,103936882,103936882,125493093,125493093,135569180,125493093,125493093,145151030,108270744,165184645,165184645,165184645,165184645,108270744,108270744,108270744,108270744,73334754,127571276,123960768,160820700,179897305],[3794640,3794640,3794640,3794640,3794640,3114995,3114995,2871735,3114995,3114995,2661314,3643949,2318167,2318167,2318167,2318167,3643949,3643949,3643949,3643949,5469930,3056807,3157899,2390841,2116346]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,150857503,107168382,170456466,171678720,171678720,171678720,107168382,107168382,107168382,107168382,75156396,127199362,123599381,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2556761,3682279,2230374,2215612,2215612,2215612,3682279,3682279,3682279,3682279,5329034,3067220,3168018,2384957,2116346]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,132319170,132319170,159993644,132319170,132319170,152532661,115458438,170456466,173585082,173585082,173585082,115458438,115458438,115458438,115458438,75691147,128122946,127906701,161277743,179897305],[3311195,3311195,3311195,3311195,3311195,2943106,2943106,2404614,2943106,2943106,2528864,3395960,2230374,2192586,2192586,2192586,3395960,3395960,3395960,3395960,5292042,3041361,3047415,2383230,2116346]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,126171801,126171801,136302384,126171801,126171801,143628426,108632071,163451892,163451892,163451892,163451892,108632071,108632071,108632071,108632071,72848703,127693180,124079222,160726426,179897305],[3921503,3921503,3921503,3921503,3921503,3095992,3095992,2855633,3095992,3095992,2694751,3631385,2347023,2347023,2347023,2347023,3631385,3631385,3631385,3631385,5508622,3053394,3154583,2392411,2116346]⟩]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 112631080332528818 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 ![5000000000000,1490000000000,0,0] 112631080332528818 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 112631080332528818 ≤ 115021769994337327 := by decide +kernel
end p_27_3_0_0_0_v

namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007675,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,31842924400,103330895,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![769894823882,82369162123,11531476340,494487632],
![3418422082,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,426539621505,75053226633,1555060356],
![6102981255730,0,0,0],
![0,0,0,107760339],
![42451190241639,641978654178,53098350585,0],
![21975370167457,216076413658,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1064678379104,91864579596,18171812623,529199500]
  | some i => match i.val with
    | 1 => ![440665755581,124070302072,18201833615,407709847]
    | 3 => ![440665755581,124070302072,18201833615,407709847]
    | 4 => ![440665755581,124070302072,18201833615,407709847]
    | 5 => ![1107226811268,91864579596,18171812623,529199500]
    | 7 => ![1212236191356,92795544007,20050338500,476615958]
    | 9 => ![1127321260916,91879205402,18233842426,527463712]
    | 10 => ![1173517173686,94310874135,20038039361,477714612]
    | 12 => ![1029217860936,91864579596,20037309903,548934208]
    | 13 => ![1376803772991,91864579596,18171812623,529199500]
    | 15 => ![1109179288287,91864579596,18171812623,529199500]
    | 16 => ![1117294571050,91864579596,18171812623,529199500]
    | 17 => ![1198454354071,91864579596,18171812623,529199500]
    | 18 => ![1232807445293,92521690790,21860374308,456559687]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124013709297,18192569845,135946600,2863447,100334165,3946940,[64841801,64841801,64841801,64841801,64841801,98721512,98721512,133332273,98721512,98721512,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,127199363,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2920858,4015112,4015112,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,124013709297,18192569845,135946601,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133332273,98721512,98721512,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2920858,4015112,4015112,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,124013709297,18192569845,135946601,2863447,100334165,3946940,[64841801,64841801,64841801,64841801,64841801,98721512,98721512,133332273,98721512,98721512,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2920858,4015112,4015112,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726252,133332273,122726252,122726252,145384611,107168382,165450463,165450463,165450463,165450463,107168383,107168383,107168383,107168383,73736308,127199363,123599381,160898585,179897305],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2920858,3192465,3192465,2656185,3682279,2313740,2313740,2313740,2313740,3682279,3682279,3682279,3682279,5437963,3067220,3168018,2389544,2116346]⟩,
⟨49888,92753020118,14602695414,0,0,0,0,[116508670,116508670,116508670,116508670,116508670,128553593,128553593,147040293,128553593,128553593,150505210,113923774,170456466,171277804,171277804,171277804,113923774,113923774,113923774,113923774,75370925,128507853,125814002,161215633,179897305],[3366554,3366554,3366554,3366554,3366554,3029303,3029303,2620330,3029303,3029303,2562628,3447390,2230374,2220454,2220454,2220454,3447390,3447390,3447390,3447390,5314194,3030583,3106010,2384264,2116346]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841372,133784840,123841373,123841373,146364489,107391411,166565583,166565583,166565583,166565583,107391411,107391411,107391411,107391411,74049108,127219919,123672496,160959255,179897305],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2910920,3161242,3161242,2634666,3674524,2295170,2295170,2295170,2295170,3674524,3674524,3674524,3674524,5413063,3066645,3165971,2388534,2116346]⟩,
⟨58946,94267668578,20027978933,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,146753946,126404937,126404937,148617144,112494617,169129148,169129148,169129148,169129148,112494617,112494617,112494617,112494617,74768209,129430879,125767740,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2626114,3089464,3089464,2594070,3497083,2252478,2252478,2252478,2252478,3497083,3497083,3497083,3497083,5355886,3006534,3107305,2386211,2116346]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[98918669,98918669,98918669,98918669,98918669,118397252,118397252,146945236,118397252,118397252,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72521987,127199363,125798645,160663056,179897305],[4006778,4006778,4006778,4006778,4006778,3313675,3313675,2621913,3313675,3313675,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5534631,3067220,3106440,2393466,2116346]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422442,123422442,133332273,123422442,123422442,158530072,107168383,170456466,170456466,180410249,180410249,107168383,107168383,107168383,107168383,77932652,127199363,123599381,161712503,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2428988,3682279,2230374,2230374,2110151,2110151,3682279,3682279,3682279,3682279,5136986,3067220,3168018,2375990,2116346]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122834610,122834610,133332273,122834610,122834610,145479827,107168382,165558821,165558821,165558821,165558821,107168382,107168382,107168383,107168383,73766703,127199363,123599381,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3189431,3189431,2920858,3189431,3189431,2654094,3682279,2311936,2311936,2311936,2311936,3682279,3682279,3682279,3682279,5435544,3067220,3168018,2389446,2116346]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[107383788,107383788,107383788,107383788,107383788,123284951,123284951,133332273,123284951,123284951,145875550,107168383,166009162,166009162,166009162,166009162,107168383,107168383,107168383,107168383,73893027,127199363,123599381,160928982,179897305],[3674789,3674789,3674789,3674789,3674789,3176822,3176822,2920858,3176822,3176822,2645403,3682279,2304436,2304436,2304436,2304436,3682279,3682279,3682279,3682279,5425488,3067220,3168018,2389038,2116346]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,149833178,107168382,170456466,170456466,170513018,170513018,107168382,107168382,107168382,107168382,75156396,127199362,123599381,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2573819,3682279,2230374,2230374,2229691,2229691,3682279,3682279,3682279,3682279,5329034,3067220,3168018,2384957,2116346]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,129695169,129695169,160246289,129695169,129695169,151508336,114683083,172419380,170456466,170456466,172419380,114683083,114683083,114683083,114683083,75691147,128122946,127947518,161277743,179897305],[3311195,3311195,3311195,3311195,3311195,3000730,3000730,2400407,3000730,3000730,2545922,3420988,2206666,2230374,2230374,2206666,3420988,3420988,3420988,3420988,5292042,3041361,3046273,2383230,2116346]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[102326819,102326819,102326819,102326819,102326819,120365094,120365094,133332273,120365094,120365094,143309813,107168382,163089305,163089305,163089305,163089305,107168382,107168382,107168382,107168382,73073983,127199362,123599381,160770121,179897305],[3862703,3862703,3862703,3862703,3862703,3258576,3258576,2920858,3258576,3258576,2701748,3682279,2353061,2353061,2353061,2353061,3682279,3682279,3682279,3682279,5490689,3067220,3168018,2391683,2116346]⟩]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 111884024698334507 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 ![5000000000000,1490000000000,0,0] 111884024698334507 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 111884024698334507 ≤ 114246133904115403 := by decide +kernel
end p_27_3_1_0_0_v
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

namespace p_27_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450763032480,0,0,365234402],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969410185501,23160536920,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![128981310815,2388476983,1193655553,1455415],
![1747582459,61901233409,8790397640,610621125],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,253822972971,70166457394,448909820],
![5635389865472,185271504913,0,1192531650],
![43085276824602,0,0,143455622],
![0,863568955929,35415961593,0],
![21977041007080,0,28020965008,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627694837,111526199318,19936599126,462262221]
  | some i => match i.val with
    | 1 => ![440665548340,123979518370,18350575204,406539173]
    | 3 => ![437124433371,124288219531,18350575204,410049830]
    | 4 => ![437124433371,124288219531,18350575204,410049830]
    | 5 => ![1398256506481,100557674335,18320554212,482365829]
    | 7 => ![1410799391072,100557674335,18320554212,477587997]
    | 9 => ![1294150233167,100561592881,18337172987,522485695]
    | 10 => ![1530204539013,100738914704,19089215592,446825003]
    | 12 => ![1360600514845,101909136178,21647781288,496709743]
    | 13 => ![1821273652335,100557674335,18320554212,468337417]
    | 15 => ![1461831079192,100557674335,18320554212,468337417]
    | 16 => ![1658773577390,101725180179,19120790096,445940989]
    | 17 => ![1578271906639,100557674335,18320554212,468337417]
    | 18 => ![1732170865003,104017576266,22775551125,384580330]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,97030180,88838871,110422198,110422198,110422198,110422198,88838871,88838871,88838871,88838871,64466172,119449474,116068829,159603249,179897305],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,4086611,4481139,3569142,3569142,3569142,3569142,4481139,4481139,4481139,4481139,6249141,3284213,3378869,2411116,2116346]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,96857494,88680762,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,119449474,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4093911,4489125,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729132,121744775,101767890,138547879,138547879,138547879,138547879,101767890,101767890,101767890,101767890,72355659,119449474,116068829,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,3219946,3886331,2806322,2806322,2806322,2806322,3886331,3886331,3886331,3886331,5547872,3284213,3378869,2385632,2116346]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729132,123729132,133663588,123729132,123729132,122356402,101767890,139243922,139243922,139243922,139243922,101767890,101767890,101767890,101767890,72550905,119449474,116068829,161171355,179897305],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,3202821,3886331,2791036,2791036,2791036,2791036,3886331,3886331,3886331,3886331,5532329,3284213,3378869,2385002,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841372,116668210,101827644,132770651,132770651,132770651,132770651,101827644,101827644,101827644,101827644,70735099,119454982,116088418,160819163,179897305],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,3362087,3883805,2933191,2933191,2933191,2933191,3883805,3883805,3883805,3883805,5676878,3284059,3378321,2390867,2116346]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920450,128179003,104317418,145870153,145870153,145870153,145870153,104317418,104317418,104317418,104317418,74409618,119704212,116974861,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3781408,2645522,2645522,2645522,2645522,3781408,3781408,3781408,3781408,5384364,3277080,3353501,2378998,2116346]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020,108799020,108799020,108799020,108799020,129300569,129300569,157941318,129300569,129300569,119908534,109785829,136458202,136458202,136458202,136458202,109785829,109785829,109785829,109785829,71769488,121348983,119991056,161019792,179897305],[3625580,3625580,3625580,3625580,3625580,3009396,3009396,2438792,3009396,3009396,3271360,3591269,2852212,2852212,2852212,2852212,3591269,3591269,3591269,3591269,5594535,3231028,3269049,2387526,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,142372483,101767890,162022605,162022605,162022605,162022605,101767890,101767890,101767890,101767890,78940515,119449474,116068829,162410676,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2722332,3886331,2370825,2370825,2370825,2370825,3886331,3886331,3886331,3886331,5067267,3284213,3378869,2364363,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,124844877,101767890,142075855,142075855,142075855,142075855,101767890,101767890,101767890,101767890,73345286,119449474,116068829,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3284213,3378869,2382436,2116346]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141,132642141,132642141,132642141,132642141,129133696,129133696,139502095,129133696,129133696,134448442,104645140,153004894,153004894,153004894,153004894,104645140,104645140,104645140,104645140,76410972,120420197,117012078,161920049,179897305],[2936014,2936014,2936014,2936014,2936014,3013060,3013060,2785367,3013060,3013060,2896347,3770013,2521000,2521000,2521000,2521000,3770013,3770013,3770013,3770013,5242248,3257033,3352459,2372533,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767891,101767891,101767891,75157854,119449474,116068829,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3284213,3378869,2376581,2116346]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295,138511295,138511295,138511295,138511295,149920347,149920347,166169509,149920347,149920347,138027543,117786995,157077980,157077980,157077980,157077980,117786995,117786995,117786995,117786995,77553507,124312441,121320375,162141653,179897305],[2807125,2807125,2807125,2807125,2807125,2572367,2572367,2301766,2572367,2572367,2817748,3330761,2453170,2453170,2453170,2453170,3330761,3330761,3330761,3330761,5163213,3148053,3231829,2368843,2116346]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,124444852,107482316,141620619,141620619,141620619,141620619,107482316,107482316,107482316,107482316,73217589,121377400,117942190,161300664,179897305],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,3144345,3671363,2738843,2738843,2738843,2738843,3671363,3671363,3671363,3671363,5479257,3230232,3326416,2382848,2116346]⟩]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 115428685960834668 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 ![5000000000000,1490000000000,0,0] 115428685960834668 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 115428685960834668 ≤ 117893499418388060 := by decide +kernel
end p_27_8_0_0_0_v

namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450763032480,0,0,365234402],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969410185501,23160536920,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41321473877,331598787,685959706],
![0,0,7903948008,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2019865963735,301530945163,0,469412153],
![4905576019437,159019102054,70162280345,1213457183],
![44075751071935,0,2758310875,0],
![0,648609162462,58481504851,0],
![21978788589542,216472460649,3949794323,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627694836,111526199318,19936599126,462265404]
  | some i => match i.val with
    | 1 => ![440665548339,123411226343,18350575204,406539173]
    | 3 => ![437124433370,123411226343,18350575204,410049830]
    | 4 => ![437124433370,123411226343,18350575204,410049830]
    | 5 => ![1398256506480,100557674335,18320554211,482365829]
    | 7 => ![1410799391071,100557674335,18320554211,477587997]
    | 9 => ![1294150233166,100561592881,18337172986,522486472]
    | 10 => ![1530204539012,100738914704,19089215591,460645516]
    | 12 => ![1372255757931,101422396491,19410382868,492270042]
    | 13 => ![1821273652334,100557674335,18320554211,468337792]
    | 15 => ![1461831079191,100557674335,18320554211,468337792]
    | 16 => ![1658773577389,101725180179,19120790095,445941365]
    | 17 => ![1578271906638,100557674335,18320554211,468337792]
    | 18 => ![1732170865002,104017576266,22504605232,384580286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,90740626,95481128,103264565,103264565,103264565,103264565,95481128,95481128,95481128,95481128,60408626,107387053,117254177,159603249,179897305],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,4385083,4152095,3823061,3823061,3823061,3823061,4152095,4152095,4152095,4152095,6682766,3674675,3345680,2411116,2116346]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,90567939,95481128,103068045,103068045,103068045,103068045,95481128,95481128,95481128,95481128,60353500,107343770,117254177,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4393806,4152095,3831369,3831369,3831369,3831369,4152095,4152095,4152095,4152095,6689122,3676180,3345680,2411294,2116346]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,90567939,95481129,103068045,103068045,103068045,103068045,95481129,95481129,95481129,95481129,60353500,107343770,117254177,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4393806,4152095,3831369,3831369,3831369,3831369,4152095,4152095,4152095,4152095,6689122,3676180,3345680,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729133,123729133,133663588,123729132,123729132,115455220,95481128,131390246,131390246,131390246,131390246,95481128,95481129,95481129,95481129,68298113,113581567,117254177,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,3396050,4152095,2963506,2963506,2963506,2963506,4152095,4152095,4152095,4152095,5888304,3459289,3345680,2385632,2116346]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729133,123729133,133663588,123729133,123729133,116066847,95481129,132086289,132086289,132086289,132086289,95481129,95481129,95481129,95481129,68493359,113734866,117254177,161171355,179897305],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,3378925,4152095,2948220,2948220,2948220,2948220,4152095,4152095,4152095,4152095,5870582,3453958,3345680,2385002,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841372,123841372,110378656,95495279,125613018,125613018,125613018,125613018,95495279,95495279,95495279,95495279,66677553,112309167,117273766,160819163,179897305],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,3570656,4151497,3111637,3111637,3111637,3111637,4151497,4151497,4151497,4151497,6035402,3503531,3345132,2390867,2116346]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920451,121889448,96135624,138712520,138712520,138712520,138712520,96135624,96135624,96135624,96135624,70352072,115194255,117578126,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3215895,4124427,2802706,2802706,2802706,2802706,4124427,4124427,4124427,4124427,5707370,3403357,3336610,2378998,2116346]⟩,
⟨51784,101375991830,13266272372,0,0,0,0,[109731026,109731026,109731026,109731026,109731026,129947364,129947364,141614962,129947364,129947364,114187332,98603814,129947364,129947364,129947364,129947364,98603814,98603814,98603814,98603814,67893373,113263781,118538774,161054982,179897305],[3593174,3593174,3593174,3593174,3593174,2995192,2995192,2738967,2995192,2995192,3438226,4020088,2995192,2995192,2995192,2995192,4020088,4020088,4020088,4020088,5925042,3470338,3309712,2386940,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729133,123729133,133663588,123729133,123729133,136082929,95481128,154864972,154864972,154864972,154864972,95481129,95481129,95481129,95481129,74882969,117323388,117254177,162410676,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2860453,4152095,2490023,2490023,2490023,2490023,4152095,4152095,4152095,4152095,5347948,3343742,3345680,2364363,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729133,123729133,118555323,95481128,134918222,134918222,134918222,134918222,95481128,95481129,95481129,95481129,69287740,114358583,117254177,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3309249,4152095,2886030,2886030,2886030,2886030,4152095,4152095,4152095,4152095,5798477,3432271,3345680,2382436,2116346]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141,132642141,132642141,132642141,132642141,129133696,129133696,139502095,129133696,129133696,128158887,98358378,145847261,145847261,145847261,145847261,98358378,98358378,98358378,98358378,72353426,116765639,118197426,161920049,179897305],[2936014,2936014,2936014,2936014,2936014,3013060,3013060,2785367,3013060,3013060,3040354,4030463,2646025,2646025,2646025,2646025,4030463,4030463,4030463,4030463,5548049,3359359,3319270,2372533,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729133,123729133,124233370,95481128,141379947,141379947,141379947,141379947,95481128,95481129,95481129,95481129,71100308,115781740,117254177,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3150267,4152095,2744128,2744128,2744128,2744128,4152095,4152095,4152095,4152095,5647805,3386907,3345680,2376581,2116346]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295,138511295,138511295,138511295,138511295,149920347,149920347,164192689,149920347,149920347,131737988,106705700,149920347,149920347,149920347,149920347,106705700,106705700,106705700,106705700,73495961,117662712,122186355,162141653,179897305],[2807125,2807125,2807125,2807125,2807125,2572367,2572367,2334686,2572367,2572367,2955869,3698366,2572367,2572367,2572367,2572367,3698366,3698366,3698366,3698366,5457097,3334241,3207582,2368843,2116346]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,118155298,101195554,134462985,134462985,134462985,134462985,101195554,101195554,101195554,101195554,69160043,114258320,119127538,161300664,179897305],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,3320449,3910526,2896027,2896027,2896027,2896027,3910526,3910526,3910526,3910526,5810068,3435758,3293227,2382848,2116346]⟩]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 113181750253702155 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 ![5000000000000,1490000000000,0,0] 113181750253702155 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 113181750253702155 ≤ 115651855567830143 := by decide +kernel
end p_27_8_8_0_0_v

namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23213971259,488561134,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![285107391107,64236276052,9984053191,612076538],
![1746930110,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,251658152853,70166457394,448656164],
![5635389865472,187436325032,0,1336240928],
![43085276824602,0,0,0],
![0,646310859687,35417415525,0],
![21977041659429,217258096244,28019511077,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345606855,100589518961,18193670478,460201625]
  | some i => match i.val with
    | 1 => ![440665755582,126453039649,17862014071,406539197]
    | 3 => ![440665755582,126453039649,17862014071,406539197]
    | 4 => ![440665755582,126453039649,17862014071,406539197]
    | 5 => ![1398256506481,100557674335,17831993079,482365829]
    | 7 => ![1471710712264,101015404320,18362351459,456714740]
    | 9 => ![1418350956128,100557674335,17848611854,474711484]
    | 10 => ![1530204539013,100685480364,18627283899,446825004]
    | 12 => ![1359799754624,101901484730,21281721374,497014705]
    | 13 => ![1821857573791,100557674335,17831993079,468337418]
    | 15 => ![1461831079192,100557674335,17831993079,468337418]
    | 16 => ![1605662559208,101900341518,19387703011,429354464]
    | 17 => ![1578271906639,100557674335,17831993079,468337418]
    | 18 => ![1682690206231,105952381202,24082364917,415461670]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125518776331,17852903168,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,119449474,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,125518776331,17852903168,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,96857494,88680762,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,119449474,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4093911,4489125,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,125518776331,17852903168,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,121744775,101767890,138547879,138547879,138547879,138547879,101767891,101767891,101767891,101767891,72355659,119449474,116068829,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,3219946,3886331,2806322,2806322,2806322,2806322,3886331,3886331,3886331,3886331,5547872,3284213,3378869,2385632,2116346]⟩,
⟨49888,100969182743,12822679081,0,0,0,0,[117683862,117683862,117683862,117683862,117683862,126802494,126802494,137533076,126802494,126802494,125326649,103674796,142624121,142624121,142624121,142624121,103674796,103674796,103674796,103674796,73499079,120092824,116693970,161355261,179897305],[3333649,3333649,3333649,3333649,3333649,3078333,3078333,2828607,3078333,3078333,3119655,3805719,2716806,2716806,2716806,2716806,3805719,3805719,3805719,3805719,5456848,3266199,3361365,2381939,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841373,133784840,123841373,123841373,122724653,101767890,139662999,139662999,139662999,139662999,101767891,101767891,101767891,101767891,72668460,119449475,116088418,161194155,179897305],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,3192510,3886331,2781833,2781833,2781833,2781833,3886331,3886331,3886331,3886331,5522971,3284213,3378321,2384622,2116346]⟩,
⟨58946,100639407204,18617858096,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920451,128179003,104067721,145870153,145870153,145870153,145870153,104067721,104067721,104067721,104067721,74409618,119629109,116974861,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3790090,2645522,2645522,2645522,2645522,3790090,3790090,3790090,3790090,5384364,3279183,3353501,2378998,2116346]⟩,
⟨51784,101854864553,13159425667,0,0,0,0,[108734981,108734981,108734981,108734981,108734981,120592134,120592134,158835084,120592134,120592134,119869483,109750074,136413760,136413760,136413760,136413760,109750074,109750074,109750074,109750074,71757021,121338229,120135450,161017374,179897305],[3627807,3627807,3627807,3627807,3627807,3252219,3252219,2423908,3252219,3252219,3272453,3592512,2853188,2853188,2853188,2853188,3592512,3592512,3592512,3592512,5595527,3231329,3265006,2387566,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,142400968,101767891,162055021,162055021,162055021,162055021,101767891,101767891,101767891,101767891,78949608,119449474,116068829,162412439,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2721706,3886331,2370286,2370286,2370286,2370286,3886331,3886331,3886331,3886331,5066638,3284213,3378869,2364333,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,124844877,101767890,142075855,142075855,142075855,142075855,101767891,101767891,101767891,101767891,73345286,119449474,116068829,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3284213,3378869,2382436,2116346]⟩,
⟨48940,101853721855,13016280673,0,0,0,0,[128395180,128395180,128395180,128395180,128395180,134235954,134235954,145014023,134235954,134235954,131858578,107361450,150057580,150057580,150057580,150057580,107361450,107361450,107361450,107361450,75584226,121336622,117902567,161759694,179897305],[3033738,3033738,3033738,3033738,3033738,2901013,2901013,2664323,2901013,2901013,2953221,3675566,2570082,2570082,2570082,2570082,3675566,3675566,3675566,3675566,5299438,3231374,3327525,2375204,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767890,101767890,101767890,75157854,119449474,116068829,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3284213,3378869,2376581,2116346]⟩,
⟨50132,105903938737,11740078056,0,0,0,0,[134554597,134554597,134554597,134554597,134554597,138510477,138510477,179268537,138510477,138510477,135614687,123079284,154332104,154332104,154332104,154332104,123079284,123079284,123079284,123079284,76783266,127031851,123436610,161992258,179897305],[2894015,2894015,2894015,2894015,2894015,2807143,2807143,2123940,2807143,2807143,2870735,3182580,2498897,2498897,2498897,2498897,3182580,3182580,3182580,3182580,5216495,3071911,3172575,2371331,2116346]⟩,
⟨51867,100543488969,17558034153,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171801,136302384,126171802,126171802,124772447,102459934,141993428,141993428,141993428,141993428,102459934,102459934,102459934,102459934,73322165,119494233,116495144,161320947,179897305],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,3135173,3857076,2730656,2730656,2730656,2730656,3857076,3857076,3857076,3857076,5470932,3282960,3366932,2382510,2116346]⟩]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 113446921379427648 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 ![5000000000000,1490000000000,0,0] 113446921379427648 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 113446921379427648 ≤ 115839904638520988 := by decide +kernel
end p_27_9_0_0_0_v

namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792956055053,23160536920,500386615,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305435441264,64289710391,1197654260,612076538],
![1411682129,0,8786398933,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,251605754006,70166457394,1641441469],
![5635389865472,187488723877,0,0],
![0,0,0,143455622],
![43085276824602,863568955929,35417450718,0],
![21977376907410,0,28019475882,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314881597709,100557674335,17820167598,514124797]
  | some i => match i.val with
    | 1 => ![440665755581,126505438496,17850188591,406539197]
    | 3 => ![440665755581,126505439488,17850188591,406539197]
    | 4 => ![440665755581,126505438496,17850188591,406539197]
    | 5 => ![1418584458467,100557674335,17820167598,474622531]
    | 7 => ![1486350480993,101022602901,18358867331,456906255]
    | 9 => ![1438679239323,100561592881,17836786374,467872504]
    | 10 => ![1530204539012,100738914704,18615458418,446825004]
    | 12 => ![1388091371254,100761081484,20930473668,486237958]
    | 13 => ![1821871815777,100557674335,17820167598,468337418]
    | 15 => ![1461831079191,100557674335,17820167598,468337418]
    | 16 => ![1615187467447,101823731660,19287111099,431303021]
    | 17 => ![1578271906638,100557674335,17820167598,468337418]
    | 18 => ![1682574554204,105956898374,24075773287,419148973]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,93275975,93275975,126132647,93275975,93275975,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,119449475,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411047,119449474,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,122736038,101767891,139675955,139675955,139675955,139675955,101767891,101767891,101767891,101767891,72672094,119449474,116068829,161194860,179897305],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,3192191,3886331,2781549,2781549,2781549,2781549,3886331,3886331,3886331,3886331,5522682,3284213,3378869,2384610,2116346]⟩,
⟨49888,100976378087,12821120223,0,0,0,0,[118854514,118854514,118854514,118854514,118854514,126486829,126486829,137593930,126486829,126486829,126040531,103704786,143436532,143436532,143436532,143436532,103704786,103704786,103704786,103704786,73726967,120102942,116703802,161399462,179897305],[3300871,3300871,3300871,3300871,3300871,3087171,3087171,2827271,3087171,3087171,3099667,3804451,2698965,2698965,2698965,2698965,3804451,3804451,3804451,3804451,5438707,3265916,3361090,2381203,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841372,123841372,123715916,101827644,140791075,140791075,140791075,140791075,101827644,101827644,101827644,101827644,72984895,119454982,116088418,161255531,179897305],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,3164755,3883805,2757060,2757060,2757060,2757060,3883805,3883805,3883805,3883805,5497781,3284059,3378321,2383600,2116346]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,128179003,104317418,145870153,145870153,145870153,145870153,104317418,104317418,104317418,104317418,74409618,119704212,116974861,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3781408,2645522,2645522,2645522,2645522,3781408,3781408,3781408,3781408,5384364,3277080,3353501,2378998,2116346]⟩,
⟨51784,100714974314,13413759462,0,0,0,0,[110997308,110997308,110997308,110997308,110997308,121034072,121034072,156358659,121034072,121034072,121249085,104421002,137983774,137983774,137983774,137983774,104421002,104421002,104421002,104421002,72197423,119735368,119735368,161102794,179897305],[3549145,3549145,3549145,3549145,3549145,3239845,3239845,2465149,3239845,3239845,3233825,3777806,2818710,2818710,2818710,2818710,3777806,3777806,3777806,3777806,5560468,3276208,3276208,2386143,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729133,123729133,133663588,123729133,123729133,142401658,101767891,162055806,162055806,162055806,162055806,101767891,101767891,101767891,101767891,78949828,119449474,116068829,162412482,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2721691,3886331,2370273,2370273,2370273,2370273,3886331,3886331,3886331,3886331,5066623,3284213,3378869,2364333,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,124844877,101767890,142075855,142075855,142075855,142075855,101767891,101767890,101767890,101767890,73345286,119449474,116068829,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3284213,3378869,2382436,2116346]⟩,
⟨48940,101777146459,13032209199,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,132323050,107042293,150586159,150586159,150586159,150586159,107042293,107042293,107042293,107042293,75732497,121228945,117797937,161788452,179897305],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,2943021,3686663,2561280,2561280,2561280,2561280,3686663,3686663,3686663,3686663,5289182,3234389,3330455,2374725,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767890,101767890,101767890,75157854,119449474,116068829,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3284213,3378869,2376581,2116346]⟩,
⟨50132,105908453877,11739093266,0,0,0,0,[134545359,134545359,134545359,134545359,134545359,137375990,137375990,179306724,137375990,137375990,135609054,123091640,154325693,154325693,154325693,154325693,123091640,123091640,123091640,123091640,76781468,127038200,123442779,161991909,179897305],[2894218,2894218,2894218,2894218,2894218,2832057,2832057,2123479,2832057,2832057,2870859,3182234,2499004,2499004,2499004,2499004,3182234,3182234,3182234,3182234,5216619,3071733,3172403,2371337,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163,105143163,105143163,105143163,105143163,116971401,116971401,133663588,116971401,116971401,117679136,101767890,133921104,133921104,133921104,133921104,101767890,101767890,101767890,101767890,71057811,119449474,116068829,160881756,179897305],[3752697,3752697,3752697,3752697,3752697,3353598,3353598,2913582,3353598,3353598,3333781,3886331,2907927,2907927,2907927,2907927,3886331,3886331,3886331,3886331,5651188,3284213,3378869,2389824,2116346]⟩]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 112996100710173217 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 ![5000000000000,1490000000000,0,0] 112996100710173217 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 112996100710173217 ≤ 115360782469167466 := by decide +kernel
end p_27_9_1_0_0_v

namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23160536920,572457912,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41321473877,0,685959706],
![0,0,8235546794,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175992044028,298994377438,73092300899,465935254],
![4905576019437,161788151764,0,1212128426],
![827417482097,0,0,0],
![43248333589838,864849141125,58309795170,0],
![21978788589541,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345606854,100642953301,18109773701,464718306]
  | some i => match i.val with
    | 1 => ![440665755581,125947794068,17778117294,406539197]
    | 3 => ![440665755581,125947794068,17778117294,406539197]
    | 4 => ![440665755581,125947794068,17778117294,406539197]
    | 5 => ![1398256506480,100557674335,17748096300,486460262]
    | 7 => ![1468968301796,101104542029,18297351482,461698635]
    | 9 => ![1418350956127,100561592881,17764715076,479423432]
    | 10 => ![1530204539012,101064574357,18543387120,446824952]
    | 12 => ![1365700809201,101946599954,19568182148,497860486]
    | 13 => ![1821957930115,100557674335,17748096300,468337366]
    | 15 => ![1461831079191,100557674335,17748096300,468337366]
    | 16 => ![1685934370916,102193688187,18548332185,445940938]
    | 17 => ![1578271906638,100557674335,17748096300,468337366]
    | 18 => ![1750384258260,103305403314,21188445164,403252098]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,82954716,95481128,94404051,94404051,94404051,94404051,95481128,95481128,95481128,95481128,60353501,107343771,117456574,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3676180,3340013,2411294,2116346]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,82954716,95481128,94404051,94404051,94404051,94404051,95481128,95481128,95481128,95481128,60353500,107343770,117456574,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3676180,3340013,2411294,2116346]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,82954716,95481128,94404051,94404051,94404051,94404051,95481128,95481128,95481128,95481128,60353500,107343770,117456574,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3676180,3340013,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,68298113,113581567,117456574,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5888304,3459289,3340013,2385632,2116346]⟩,
⟨49888,101058280354,12803376250,0,0,0,0,[117464562,117464562,117464562,117464562,117464562,126650304,126650304,137670947,126650304,126650304,111290140,97455978,126650304,126650304,126650304,126650304,97455978,97455978,97455978,97455978,69398843,114445816,118103989,161346981,179897305],[3339789,3339789,3339789,3339789,3339789,3082594,3082594,2825579,3082594,3082594,3538963,4068611,3082594,3082594,3082594,3082594,4068611,4068611,4068611,4068611,5788392,3429238,3321886,2382077,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841372,133784840,123841372,123841372,108821875,95495279,123841372,123841372,123841372,123841372,95495279,95495279,95495279,95495279,68610914,113827166,117476163,161194155,179897305],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,3624786,4151497,3161242,3161242,3161242,3161242,4151497,4151497,4151497,4151497,5859912,3450749,3339465,2384622,2116346]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,114276225,97311647,130048527,130048527,130048527,130048527,97311647,97311647,97311647,97311647,70352072,115194255,118362606,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3435135,4074712,2992970,2992970,2992970,2992970,4074712,4074712,4074712,4074712,5707370,3403357,3314645,2378998,2116346]⟩,
⟨51784,101899959481,13149364028,0,0,0,0,[109206864,109206864,109206864,109206864,109206864,120919612,120919612,146945236,120919612,120919612,106254466,100496819,120919612,120919612,120919612,120919612,100496819,100496819,100496819,100496819,67791336,113183665,119602311,161035191,179897305],[3611400,3611400,3611400,3611400,3611400,3243050,3243050,2621913,3243050,3243050,3714056,3940064,3243050,3243050,3243050,3243050,3940064,3940064,3940064,3940064,5934304,3473124,3279934,2387269,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,128503082,95481128,146238962,146238962,146238962,146238962,95481128,95481128,95481128,95481128,74893624,117650147,117456574,162412742,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3030717,4152095,2637423,2637423,2637423,2637423,4152095,4152095,4152095,4152095,5347211,3334593,3340013,2364328,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729132,133663588,123729133,123729133,110942100,95481128,126254228,126254228,126254228,126254228,95481128,95481128,95481128,95481128,69287740,114358583,117456574,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3551064,4152095,3093684,3093684,3093684,3093684,4152095,4152095,4152095,4152095,5798477,3432271,3340013,2382436,2116346]⟩,
⟨48940,102146936563,12955288784,0,0,0,0,[134814038,134814038,134814038,134814038,134814038,129133696,129133696,139502095,129133696,129133696,121870120,98358378,138690524,138690524,138690524,138690524,98358378,98358378,98358378,98358378,72776225,117097603,118399823,162002054,179897305],[2888318,2888318,2888318,2888318,2888318,3013060,3013060,2785367,3013060,3013060,3216436,4030463,2803189,2803189,2803189,2803189,4030463,4030463,4030463,4030463,5514392,3350064,3313603,2371168,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,116620146,95481128,132715954,132715954,132715954,132715954,95481128,95481128,95481128,95481128,71100308,115781740,117456574,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3363432,4152095,2934393,2934393,2934393,2934393,4152095,4152095,4152095,4152095,5647805,3386907,3340013,2376581,2116346]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,142267070,142267070,158766648,142267070,142267070,125012902,104942525,142267070,142267070,142267070,142267070,104942525,104942525,104942525,104942525,73779475,117885316,121512139,162196643,179897305],[2775142,2775142,2775142,2775142,2775142,2724647,2724647,2425048,2724647,2724647,3128440,3759673,2724647,2724647,2724647,2724647,3759673,3759673,3759673,3759673,5434527,3328008,3226459,2367927,2116346]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171802,136302384,126171801,126171801,110869670,95789088,126171801,126171801,126171801,126171801,95789088,95789088,95789088,95789088,69264619,114340429,117770008,161320947,179897305],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,3553583,4139077,3095992,3095992,3095992,3095992,4139077,4139077,4139077,4139077,5800575,3432903,3331237,2382510,2116346]⟩]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 111082539439758434 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 ![5000000000000,1490000000000,0,0] 111082539439758434 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 111082539439758434 ≤ 113480992417724888 := by decide +kernel
end p_27_9_8_0_0_v

namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737870882427,23160536920,572457912,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41321473877,8235546794,685959706],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,460781754795,0,465779253],
![4905576019437,0,73091377485,1212310272],
![827328427025,0,0,0],
![43248422644912,864849915530,34241251506,0],
![21978788589539,0,28019261404,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369966621492,100557674335,17748096299,496340882]
  | some i => match i.val with
    | 1 => ![440665755580,125947794068,17778117294,406539197]
    | 3 => ![440665755580,125947794068,17778117294,406539197]
    | 4 => ![440665755580,125947794068,17778117294,406539197]
    | 5 => ![1473669813460,100557674335,17748096299,472489821]
    | 7 => ![1533505367841,100899343421,18091256870,458733292]
    | 9 => ![1493764263108,100561592881,17764715075,468168174]
    | 10 => ![1585289894005,101064574357,18543387120,446824559]
    | 12 => ![1469000078164,100557674335,19568113073,473563748]
    | 13 => ![1821957930114,100557674335,17748096299,468337821]
    | 15 => ![1461831079190,100557674335,17748096299,475212321]
    | 16 => ![1642036593310,101787240109,18983030632,436395771]
    | 17 => ![1578271906637,100557674335,17748096299,468337821]
    | 18 => ![1750384258259,103305403314,21188444691,416853940]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,90219103,90219103,121998984,90219103,90219103,79277319,95481128,90219103,90219103,90219103,90219103,95481128,95481128,95481128,95481128,60353500,107343770,117455485,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3340043,2411294,2116346]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,107343770,117455485,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3340043,2411294,2116346]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,107343770,117455485,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3340043,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504,117840504,117840504,117840504,117840504,122726252,122726252,133663588,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,69472026,114503277,117455485,161361176,179897305],[3329263,3329263,3329263,3329263,3329263,3192465,3192465,2913582,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5781749,3427240,3340043,2381840,2116346]⟩,
⟨49888,100853174055,12847812147,0,0,0,0,[122625199,122625199,122625199,122625199,122625199,126046743,126046743,136167285,126046743,126046743,110759779,96714964,126046743,126046743,126046743,126046743,96714964,96714964,96714964,96714964,70403452,115234596,117859974,161541834,179897305],[3195294,3195294,3195294,3195294,3195294,3099493,3099493,2858600,3099493,3099493,3557404,4099936,3099493,3099493,3099493,3099493,4099936,4099936,4099936,4099936,5703280,3402227,3328718,2378832,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348,119447348,119447348,119447348,119447348,123841372,123841372,133784840,123841373,123841373,108821875,95495279,123841372,123841372,123841372,123841372,95495279,95495279,95495279,95495279,69784827,114748876,117475074,161421846,179897305],[3284272,3284272,3284272,3284272,3284272,3161242,3161242,2910920,3161242,3161242,3624786,4151497,3161242,3161242,3161242,3161242,4151497,4151497,4151497,4151497,5753356,3418701,3339495,2380830,2116346]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096,126766096,126766096,126766096,126766096,128920450,128920450,139271728,128920450,128920450,113284962,97311647,128920450,128920450,128920450,128920450,97311647,97311647,97311647,97311647,71209550,115867513,118361517,161698184,179897305],[3079352,3079352,3079352,3079352,3079352,3019031,3019031,2790426,3019031,3019031,3469602,4074712,3019031,3019031,3019031,3019031,4074712,4074712,4074712,4074712,5639109,3384506,3314675,2376228,2116346]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[117467084,117467084,117467084,117467084,117467084,122467106,122467106,146945236,122467106,122467106,107614280,95481128,122467106,122467106,122467106,122467106,95481128,95481128,95481128,95481128,69399334,114446202,117649058,161347076,179897305],[3339719,3339719,3339719,3339719,3339719,3199721,3199721,2621913,3199721,3199721,3666775,4152095,3199721,3199721,3199721,3199721,4152095,4152095,4152095,4152095,5788347,3429225,3334624,2382075,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729132,123729132,124825684,95481128,142054013,142054013,142054013,142054013,95481128,95481128,95481128,95481128,74893624,117649058,117455485,162412742,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3133682,4152095,2729326,2729326,2729326,2729326,4152095,4152095,4152095,4152095,5347211,3334624,3340043,2364328,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,122069279,122069279,133663588,122069279,122069279,107264702,95481128,122069279,122069279,122069279,122069279,95481128,95481128,95481128,95481128,69287740,114358583,117455485,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3210860,3210860,2913582,3210860,3210860,3678930,4152095,3210860,3210860,3210860,3210860,4152095,4152095,4152095,4152095,5798477,3432271,3340043,2382436,2116346]⟩,
⟨48940,101740671324,13039796429,0,0,0,0,[131303789,131303789,131303789,131303789,131303789,132069527,132069527,142673649,132069527,132069527,116052118,99921338,132069527,132069527,132069527,132069527,99921338,99921338,99921338,99921338,72092893,116561078,118911120,161869516,179897305],[2965404,2965404,2965404,2965404,2965404,2948588,2948588,2715718,2948588,2948588,3379337,3964391,2948588,2948588,2948588,2948588,3964391,3964391,3964391,3964391,5568790,3365086,3299287,2373375,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,112942749,95481128,128531005,128531005,128531005,128531005,95481128,95481128,95481128,95481128,71100308,115781740,117455485,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3481501,4152095,3029935,3029935,3029935,3029935,4152095,4152095,4152095,4152095,5647805,3386907,3340043,2376581,2116346]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,138082121,138082121,158766648,138082121,138082121,121335504,104942525,138082121,138082121,138082121,138082121,104942525,104942525,104942525,104942525,73779475,117885316,121511050,162196643,179897305],[2775142,2775142,2775142,2775142,2775142,2816550,2816550,2425048,2816550,2816550,3231405,3759673,2816550,2816550,2816550,2816550,3759673,3759673,3759673,3759673,5434527,3328008,3226490,2367927,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994,109547994,109547994,109547994,109547994,116971401,116971401,133663588,116971401,116971401,102785095,95481128,116971401,116971401,116971401,116971401,95481128,95481128,95481128,95481128,67857743,113235806,117455485,161048071,179897305],[3599538,3599538,3599538,3599538,3599538,3353598,3353598,2913582,3353598,3353598,3843330,4152095,3353598,3353598,3353598,3353598,4152095,4152095,4152095,4152095,5928277,3471311,3340043,2387055,2116346]⟩]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 110602479712785461 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 ![5000000000000,1490000000000,0,0] 110602479712785461 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 110602479712785461 ≤ 112972330501224079 := by decide +kernel
end p_27_9_9_0_0_v

namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377095461671,0,0,10841650],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1200866307973,93570713198,11076481219,500827930],
![3577020642,8716541,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,232466816911,0,1718442853],
![4480587730519,157906731277,72786985221,0],
![40248199498351,0,0,0],
![0,706796574585,45066966869,0],
![20479206792543,190150609265,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563726935590,127611644748,22023281747,428493819]
  | some i => match i.val with
    | 1 => ![440665677613,126113066382,17740818293,406539117]
    | 3 => ![415912314698,126113066382,17740818293,431079839]
    | 4 => ![415912314698,126113066382,17740818293,431079839]
    | 5 => ![1398256388070,112407669193,17710797852,548348936]
    | 7 => ![1406163009167,112407669193,17710797852,548348936]
    | 9 => ![1302545269120,112410473137,17786185165,546239011]
    | 10 => ![1530204751811,112879918953,17710797852,548348936]
    | 12 => ![1330230297607,112514897787,19069363507,510316835]
    | 13 => ![1615912696733,112407669193,17710797852,548348936]
    | 15 => ![1461830960781,112407669193,17710797852,548348936]
    | 16 => ![1579648097692,114865342018,19580730525,496006333]
    | 17 => ![1578272119436,112407669193,17710797852,548348936]
    | 18 => ![1673291823130,114198729016,22300540374,435095979]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126055554674,17731761909,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87164023,87164023,96783476,87164023,87164023,121449995,91930650,168321974,168321974,168321974,168321974,91930650,91930650,91930650,91930650,67388104,123213798,119726616,148117535,167105505],[5498297,5498297,5498297,5498297,5498297,4565733,4565733,4097040,4565733,4565733,3228199,4324977,2265920,2265920,2265920,2265920,4324977,4324977,4324977,4324977,5970905,3178814,3276453,2602390,2286179]⟩,
⟨66736,126055554674,17731761909,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,120242924,91016966,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,126055554674,17731761909,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002778,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,113402623,113402623,129214810,113402623,113402623,145130205,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,74947391,123213798,119726616,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3465511,3465511,3011279,3465511,3465511,2661771,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343492,3178814,3276453,2577973,2286179]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,113402623,113402623,129214810,113402623,113402623,145515745,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75070465,123213798,119726616,149607597,167105505],[3498899,3498899,3498899,3498899,3498899,3465511,3465511,3011279,3465511,3465511,2653305,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5334978,3178814,3276453,2577576,2286179]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719,104156719,104156719,104156719,104156719,113514862,113514862,126042404,113514862,113514862,140463017,103774394,194672814,194672814,194672814,194672814,103774394,103774394,103774394,103774394,73457514,123216586,119815476,149294750,167105505],[3786996,3786996,3786996,3786996,3786996,3461608,3461608,3099615,3461608,3461608,2764264,3801509,1937885,1937885,1937885,1937885,3801509,3801509,3801509,3801509,5460157,3178736,3273965,2582786,2286179]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,129214810,118593941,118593941,151564432,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77001350,123213798,119726616,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3011279,3308167,3308167,2544988,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5201409,3178814,3276453,2571339,2286179]⟩,
⟨51784,112463503188,10792412396,0,0,0,0,[106370501,106370501,106370501,106370501,106370501,115385875,115385875,128119901,115385875,115385875,141813015,107344283,196543826,196543826,196543826,196543826,107344283,107344283,107344283,107344283,73888466,123320396,121328388,149378337,167105505],[3710021,3710021,3710021,3710021,3710021,3397991,3397991,3041446,3397991,3397991,2734618,3676162,1915286,1915286,1915286,1915286,3676162,3676162,3676162,3676162,5425851,3175829,3231604,2581394,2286179]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[129214810,129214810,129214810,129214810,129214810,113402623,113402623,129214810,113402623,113402623,155743831,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,78335514,123213798,119726616,150240882,167105505],[3011279,3011279,3011279,3011279,3011279,3465511,3465511,3011279,3465511,3465511,2475387,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5109118,3178814,3276453,2567030,2286179]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113402623,113402623,129214810,113402623,113402623,148230307,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75937018,123213798,119726616,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3465511,3465511,3011279,3465511,3465511,2600512,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5275034,3178814,3276453,2574777,2286179]⟩,
⟨48940,114812890076,10320630914,0,0,0,0,[126314939,126314939,126314939,126314939,126314939,132242229,132242229,142860218,132242229,132242229,153975445,110227872,207049651,207049651,207049651,207049651,110227872,110227872,110227872,110227872,77771003,125482513,121931121,150131390,167105505],[3091984,3091984,3091984,3091984,3091984,2944796,2944796,2711621,2944796,2944796,2504837,3575899,1804249,1804249,1804249,1804249,3575899,3575899,3575899,3575899,5148168,3115291,3214728,2568853,2286179]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113402622,113402622,129214810,113402622,113402622,153908354,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77749586,123213798,119726616,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3465511,3465511,3011279,3465511,3465511,2505954,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5149650,3178814,3276453,2568922,2286179]⟩,
⟨50132,114146576949,9942289339,0,0,0,0,[133803070,133803070,133803070,133803070,133803070,129133696,129133696,153863678,129133696,129133696,158541824,120007027,202924354,219728891,219728891,219728891,120007027,120007027,120007027,120007027,79228700,124994310,125137024,150414123,167105505],[2910519,2910519,2910519,2910519,2910519,3013060,3013060,2506698,3013060,3013060,2428792,3268602,1838221,1699833,1699833,1699833,3268602,3268602,3268602,3268602,5047332,3128961,3124965,2564145,2286179]⟩,
⟨65075,127553458908,22012248409,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,131166245,131166245,145641800,131166245,131166245,153199086,115962883,202924354,212324197,212324197,212324197,115962883,115962883,115962883,115962883,77523171,128408712,124774503,150083320,167105505],[3127630,3127630,3127630,3127630,3127630,2968425,2968425,2650537,2968425,2968425,2517766,3381835,1838221,1760812,1760812,1760812,3381835,3381835,3381835,3381835,5165312,3033359,3135115,2569653,2286179]⟩]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 114092421038744398 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 ![5000000000000,1490000000000,0,0] 114092421038744398 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 114092421038744398 ≤ 116683407594983441 := by decide +kernel
end p_30_16_16_0_0_v

namespace p_30_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377095461671,0,0,10841650],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78356615326,31227892773,0,112248633],
![0,20790927206,7976555916,501222867],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,310625014169,59669132987,2139529772],
![3492077870854,107338050465,0,0],
![41663864952020,0,0,0],
![0,908281801652,39162111423,0],
![20482783813183,2636475512,26027366771,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563726935590,131470288080,21297985420,428493797]
  | some i => match i.val with
    | 1 => ![440665677613,126780348155,17590224746,406539117]
    | 3 => ![415912314698,126792878154,17590224746,431079839]
    | 4 => ![415912314698,126792878154,17590224746,431079839]
    | 5 => ![1398256388070,112407669193,17560204303,579654196]
    | 7 => ![1406163009167,112407669193,17560204303,579654196]
    | 9 => ![1302545269120,112410473137,17693186024,579364947]
    | 10 => ![1530204751811,112879918953,17560204303,579654196]
    | 12 => ![1310178974006,113352262735,21081594485,515916820]
    | 13 => ![1822182702612,112407669193,17560204303,579654196]
    | 15 => ![1461830960781,112407669193,17560204303,579654196]
    | 16 => ![1684519327686,113642619376,18462728902,541517744]
    | 17 => ![1578272119436,112407669193,17560204303,579654196]
    | 18 => ![1635530867847,115675248340,23194088935,423120654]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87164023,87164023,96783476,87164023,87164023,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,103358207,100432974,148117535,167105505],[5498297,5498297,5498297,5498297,5498297,4565733,4565733,4097040,4565733,4565733,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,126722536272,17581236107,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,126722536272,17581236107,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,113402623,113402623,128116082,113402623,113402623,90392926,91816082,125278851,125278851,125278851,125278851,91816082,91816082,91816082,91816082,68298113,103358207,100432974,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3465511,3465511,3041553,3465511,3465511,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3819102,3942763,2577973,2286179]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,113402623,113402623,128116082,113402623,113402623,90778466,91816082,125813185,125813185,125813185,125813185,91816082,91816082,91816082,91816082,68421187,103358207,100432974,149607597,167105505],[3498899,3498899,3498899,3498899,3498899,3465511,3465511,3041553,3465511,3465511,4383172,4330763,3106033,3106033,3106033,3106033,4330763,4330763,4330763,4330763,5877133,3819102,3942763,2577576,2286179]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719,104156719,104156719,104156719,104156719,113514862,113514862,126042404,113514862,113514862,85725738,91836471,118810425,118810425,118810425,118810425,91836471,91836471,91836471,91836471,66808236,103519520,100589723,149294750,167105505],[3786996,3786996,3786996,3786996,3786996,3461608,3461608,3099615,3461608,3461608,4649515,4329734,3302106,3302106,3302106,3302106,4329734,4329734,4329734,4329734,6023540,3812283,3936136,2582786,2286179]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,128116082,118593941,118593941,96827154,91816082,134196281,134196281,134196281,134196281,91816082,91816082,91816082,91816082,70352072,103358207,100432974,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3041553,3308167,3308167,4095194,4330763,2901884,2901884,2901884,2901884,4330763,4330763,4330763,4330763,5707370,3819102,3942763,2571339,2286179]⟩,
⟨51784,113300491448,10605662485,0,0,0,0,[104767119,104767119,104767119,104767119,104767119,114030752,114030752,126615226,114030752,114030752,86097970,96677872,119326314,119326314,119326314,119326314,96677872,96677872,96677872,96677872,66927061,105754260,104584100,149317798,167105505],[3765772,3765772,3765772,3765772,3765772,3443670,3443670,3083576,3443670,3443670,4627376,4101504,3287661,3287661,3287661,3287661,4101504,4101504,4101504,4101504,6012754,3731448,3772135,2582402,2286179]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082,128116082,128116082,128116082,128116082,113402623,113402623,128116082,113402623,113402623,111064966,91816082,153928984,153928984,153928984,153928984,91816082,91816082,91816082,91816082,74897121,103358206,100432974,150863661,167105505],[3041553,3041553,3041553,3041553,3041553,3465511,3465511,3041553,3465511,3465511,3546792,4330763,2505611,2505611,2505611,2505611,4330763,4330763,4330763,4330763,5346969,3819102,3942763,2556658,2286179]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113402623,113402623,128116082,113402623,113402623,93493029,91816082,129575396,129575396,129575396,129575396,91816083,91816083,91816083,91816083,69287740,103358207,100432974,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3465511,3465511,3041553,3465511,3465511,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3819102,3942763,2574777,2286179]⟩,
⟨48940,113590717473,10574856280,0,0,0,0,[134700894,134700894,134700894,134700894,134700894,124689341,124689341,134700894,124689341,124689341,104352053,95061116,144625312,144625312,144625312,144625312,95061116,95061116,95061116,95061116,72754199,104453011,101496794,150448022,167105505],[2890803,2890803,2890803,2890803,2890803,3137500,3137500,2890803,3137500,3137500,3780204,4169851,2672859,2672859,2672859,2672859,4169851,4169851,4169851,4169851,5516145,3776694,3897791,2563580,2286179]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113402622,113402622,128116082,113402622,113402622,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,103358207,100432974,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3465511,3465511,3041553,3465511,3465511,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3819102,3942763,2568922,2286179]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571,130783571,130783571,130783571,130783571,136018963,136018963,151030065,136018963,136018963,101963208,104711422,141314525,141314525,141314525,141314525,104711422,104711422,104711422,104711422,71991623,110192769,107074106,150300114,167105505],[2976828,2976828,2976828,2976828,2976828,2861857,2861857,2553887,2861857,2861857,3878074,3767708,2745565,2745565,2745565,2745565,3767708,3767708,3767708,3767708,5576851,3577119,3685557,2566043,2286179]⟩,
⟨65075,131410366437,21287278355,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,131166245,131166245,145641800,131166245,131166245,98461808,105147609,136461808,136461808,136461808,136461808,105147609,105147609,105147609,105147609,70873893,107855979,104803451,150083320,167105505],[3127630,3127630,3127630,3127630,3127630,2968425,2968425,2650537,2968425,2968425,4026091,3752542,2852132,2852132,2852132,2852132,3752542,3752542,3752542,3752542,5665829,3658371,3764509,2569653,2286179]⟩]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 109905779237037938 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 ![5000000000000,1490000000000,0,0] 109905779237037938 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 109905779237037938 ≤ 112496966218342126 := by decide +kernel
end p_30_24_24_0_0_v

namespace p_30_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377095461671,0,0,10841650],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78356615326,52018819978,0,112248633],
![0,0,7976555916,508348278],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,310625014169,0,1941617977],
![3492077870854,107331481813,62641783633,0],
![43752279099431,0,0,72302392],
![0,908288370303,64641237040,0],
![21292518956820,0,3845625031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563726924543,129148336377,21734434943,428493658]
  | some i => match i.val with
    | 1 => ![440665661628,126780348155,17590224746,406539117]
    | 3 => ![415912303650,126780348155,17590224746,431079839]
    | 4 => ![415912303650,126780348155,17590224746,431079839]
    | 5 => ![1398256372085,112407669193,17560204280,572528500]
    | 7 => ![1406162993183,112407669193,17560204280,572528500]
    | 9 => ![1302545584344,112410473137,17693186001,572239535]
    | 10 => ![1530204735826,112879918953,17560204280,572528500]
    | 12 => ![1323307172211,112804017845,18724225012,532061544]
    | 13 => ![1822182686627,112407669193,17560204280,572528500]
    | 15 => ![1461830944797,112407669193,17560204280,572528500]
    | 16 => ![1618065539208,114982836072,19120789906,518290613]
    | 17 => ![1578272103453,112407669193,17560204280,572528500]
    | 18 => ![1635530851863,115675248340,22063677434,415997845]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87164023,87164023,96783476,87164023,87164023,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,103705392,103936882,154422962,174072210],[5498297,5498297,5498297,5498297,5498297,4565733,4565733,4097040,4565733,4565733,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3804426,3794640,2497384,2186703]⟩,
⟨66736,126722536272,17581236107,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,126722536272,17581236107,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,113402623,113402623,128116082,113402623,113402623,90392926,91816082,125278851,125278851,125278851,125278851,91816083,91816083,91816083,91816083,68298113,103936882,103936882,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3465511,3465511,3041553,3465511,3465511,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3794640,3794640,2472967,2186703]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,113402623,113402623,128116082,113402623,113402623,90778466,91816082,125813185,125813185,125813185,125813185,91816082,91816082,91816082,91816082,68421187,103936882,103936882,155913024,174072210],[3498899,3498899,3498899,3498899,3498899,3465511,3465511,3041553,3465511,3465511,4383172,4330763,3106033,3106033,3106033,3106033,4330763,4330763,4330763,4330763,5877133,3794640,3794640,2472570,2186703]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719,104156719,104156719,104156719,104156719,113514862,113514862,126042404,113514862,113514862,85725738,91836471,118810425,118810425,118810425,118810425,91836471,91836471,91836471,91836471,66808236,103942239,104093630,155600178,174072210],[3786996,3786996,3786996,3786996,3786996,3461608,3461608,3099615,3461608,3461608,4649515,4329734,3302106,3302106,3302106,3302106,4329734,4329734,4329734,4329734,6023540,3794453,3789189,2477780,2186703]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593940,128116082,118593940,118593940,96827154,91816082,134196281,134196281,134196281,134196281,91816082,91816082,91816082,91816082,70352072,104839205,103936882,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3041553,3308167,3308167,4095194,4330763,2901884,2901884,2901884,2901884,4330763,4330763,4330763,4330763,5707370,3763265,3794640,2466333,2186703]⟩,
⟨51784,112752493185,10727932571,0,0,0,0,[105816895,105816895,105816895,105816895,105816895,114917986,114917986,127600377,114917986,114917986,86738140,94698049,120213549,120213549,120213549,120213549,94698049,94698049,94698049,94698049,67131419,104694182,105309322,155662862,174072210],[3729271,3729271,3729271,3729271,3729271,3412821,3412821,3055992,3412821,3412821,4589302,4185199,3262819,3262819,3262819,3262819,4185199,4185199,4185199,4185199,5994205,3768308,3746919,2476736,2186703]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082,128116082,128116082,128116082,128116082,113402623,113402623,128116082,113402623,113402623,111064966,91816082,153928984,153928984,153928984,153928984,91816082,91816082,91816082,91816082,74897121,103936882,103936882,157169088,174072210],[3041553,3041553,3041553,3041553,3041553,3465511,3465511,3041553,3465511,3465511,3546792,4330763,2505611,2505611,2505611,2505611,4330763,4330763,4330763,4330763,5346969,3794640,3794640,2451652,2186703]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113402623,113402623,128116082,113402623,113402623,93493029,91816082,129575396,129575396,129575396,129575396,91816082,91816082,91816082,91816082,69287740,103936882,103936882,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3465511,3465511,3041553,3465511,3465511,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3794640,3794640,2469771,2186703]⟩,
⟨48940,114930331276,10296201851,0,0,0,0,[129386967,129386967,129386967,129386967,129386967,129133696,129133696,139502095,129133696,129133696,101111537,97427175,140134163,140134163,140134163,140134163,97427175,97427175,97427175,97427175,71719749,108857232,105776367,156552809,174072210],[3007498,3007498,3007498,3007498,3007498,3013060,3013060,2785367,3013060,3013060,3914077,4069829,2771486,2771486,2771486,2771486,4069829,4069829,4069829,4069829,5598494,3623556,3730680,2461915,2186703]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113402622,113402622,128116082,113402622,113402622,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,103936882,103936882,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3465511,3465511,3041553,3465511,3465511,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3794640,3794640,2463916,2186703]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571,130783571,130783571,130783571,130783571,136018963,136018963,151030065,136018963,136018963,101963208,104711422,141314525,141314525,141314525,141314525,104711422,104711422,104711422,104711422,71991623,110180219,109245584,156605541,174072210],[2976828,2976828,2976828,2976828,2976828,2861857,2861857,2553887,2861857,2861857,3878074,3767708,2745565,2745565,2745565,2745565,3767708,3767708,3767708,3767708,5576851,3577555,3610053,2461037,2186703]⟩,
⟨65075,129089459259,21723531542,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,131166245,131166245,145641800,131166245,131166245,98461808,106716865,136461808,136461808,136461808,136461808,106716865,106716865,106716865,106716865,70873893,111991375,108821808,156388747,174072210],[3127630,3127630,3127630,3127630,3127630,2968425,2968425,2650537,2968425,2968425,4026091,3697978,2852132,2852132,2852132,2852132,3697978,3697978,3697978,3697978,5665829,3514581,3624788,2464648,2186703]⟩]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 112051610312914416 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 ![5000000000000,1490000000000,0,0] 112051610312914416 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 112051610312914416 ≤ 114621661398536134 := by decide +kernel
end p_30_24_8_0_0_v

namespace p_30_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377095461671,0,0,10841650],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78356615326,52018819978,0,112248633],
![0,0,7976555916,515430535],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,310625014169,70870534166,1727928410],
![4905576019437,148766057294,0,0],
![514841656442,0,0,0],
![43560909415495,866853794824,61550903239,0],
![21978788589538,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563727090916,126840447366,22168241149,428493652]
  | some i => match i.val with
    | 1 => ![440665796022,126780348155,17590224746,406539117]
    | 3 => ![415912069843,126780348155,17590224746,431079839]
    | 4 => ![415912069843,126780348155,17590224746,431079839]
    | 5 => ![1398256506479,112407669193,17560203754,565446204]
    | 7 => ![1406162796367,112407669193,17560203754,565446204]
    | 9 => ![1302545387529,112410473137,17575286439,565157278]
    | 10 => ![1530204539011,112879918953,17560203754,565446204]
    | 12 => ![1323306938404,112804017845,18863905194,524976264]
    | 13 => ![1822182821021,112407669193,17560203754,565446204]
    | 15 => ![1461831079190,112407669193,17560203754,565446204]
    | 16 => ![1684519446094,114006895472,18462729253,534078990]
    | 17 => ![1578271906637,112407669193,17560203754,565446204]
    | 18 => ![1635530991753,115675248340,21146403043,456244216]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87164023,87164023,96783476,87164023,87164023,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,107646313,113636232,159667295,179897305],[5498297,5498297,5498297,5498297,5498297,4565733,4565733,4097040,4565733,4565733,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3665661,3457388,2410049,2116346]⟩,
⟨66736,126722536272,17581236107,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343771,113636232,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3457388,2411294,2116346]⟩,
⟨66736,126722536272,17581236107,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,113636232,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3457388,2411294,2116346]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,113402622,113402622,128116082,113402622,113402622,90392926,91816082,125278851,125278851,125278851,125278851,91816083,91816082,91816082,91816082,68298113,113581567,113636232,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3465511,3465511,3041553,3465511,3465511,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3459289,3457388,2385632,2116346]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,113402622,113402622,128116082,113402622,113402622,90778466,91816082,125813185,125813185,125813185,125813185,91816082,91816082,91816082,91816082,68421187,113636232,113636232,161157356,179897305],[3498899,3498899,3498899,3498899,3498899,3465511,3465511,3041553,3465511,3465511,4383172,4330763,3106033,3106033,3106033,3106033,4330763,4330763,4330763,4330763,5877133,3457388,3457388,2385235,2116346]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719,104156719,104156719,104156719,104156719,113514862,113514862,126042404,113514862,113514862,85725738,91836471,118810425,118810425,118810425,118810425,91836471,91836471,91836471,91836471,66808236,112411774,113654010,160844510,179897305],[3786996,3786996,3786996,3786996,3786996,3461608,3461608,3099615,3461608,3461608,4649515,4329734,3302106,3302106,3302106,3302106,4329734,4329734,4329734,4329734,6023540,3499963,3456770,2390445,2116346]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593940,128116082,118593941,118593940,96827154,91816082,134196281,134196281,134196281,134196281,91816082,91816082,91816082,91816082,70352072,115194255,113636232,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3041553,3308167,3308167,4095194,4330763,2901884,2901884,2901884,2901884,4330763,4330763,4330763,4330763,5707370,3403357,3457388,2378998,2116346]⟩,
⟨51784,112752493185,10727932571,0,0,0,0,[105816895,105816895,105816895,105816895,105816895,114917986,114917986,127600377,114917986,114917986,86738140,94698049,120213549,120213549,120213549,120213549,94698049,94698049,94698049,94698049,67131419,112665524,115173299,160907194,179897305],[3729271,3729271,3729271,3729271,3729271,3412821,3412821,3055992,3412821,3412821,4589302,4185199,3262819,3262819,3262819,3262819,4185199,4185199,4185199,4185199,5994205,3491140,3403943,2389401,2116346]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082,128116082,128116082,128116082,128116082,113402622,113402622,128116082,113402622,113402622,111064966,91816082,153928984,153928984,153928984,153928984,91816082,91816082,91816082,91816082,74897121,113636232,113636232,162413421,179897305],[3041553,3041553,3041553,3041553,3041553,3465511,3465511,3041553,3465511,3465511,3546792,4330763,2505611,2505611,2505611,2505611,4330763,4330763,4330763,4330763,5346969,3457388,3457388,2364317,2116346]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113402622,113402622,128116082,113402622,113402622,93493029,91816082,129575396,129575396,129575396,129575396,91816083,91816082,91816082,91816082,69287740,113636232,113636232,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3465511,3465511,3041553,3465511,3465511,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3457388,3457388,2382436,2116346]⟩,
⟨48940,113954829700,10499116926,0,0,0,0,[134700894,134700894,134700894,134700894,134700894,124689341,124689341,134700894,124689341,124689341,104352053,95061116,144625312,144625312,144625312,144625312,95061116,95061116,95061116,95061116,72754199,117080310,114700052,161997782,179897305],[2890803,2890803,2890803,2890803,2890803,3137500,3137500,2890803,3137500,3137500,3780204,4169851,2672859,2672859,2672859,2672859,4169851,4169851,4169851,4169851,5516145,3350548,3420398,2371239,2116346]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113402622,113402622,128116082,113402622,113402622,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,113636232,113636232,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3465511,3465511,3041553,3465511,3465511,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3457388,3457388,2376581,2116346]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571,130783571,130783571,130783571,130783571,136018963,136018963,151030065,136018963,136018963,101963208,104711422,141314525,141314525,141314525,141314525,104711422,104711422,104711422,104711422,71991623,116481565,117863713,161849874,179897305],[2976828,2976828,2976828,2976828,2976828,2861857,2861857,2553887,2861857,2861857,3878074,3767708,2745565,2745565,2745565,2745565,3767708,3767708,3767708,3767708,5576851,3367313,3328613,2373702,2116346]⟩,
⟨65075,126782608447,22157142601,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,131166245,131166245,145641800,131166245,131166245,98461808,108276617,136461808,136461808,136461808,136461808,108276617,108276617,108276617,108276617,70873893,115603967,119032492,161633080,179897305],[3127630,3127630,3127630,3127630,3127630,2968425,2968425,2650537,2968425,2968425,4026091,3643745,2852132,2852132,2852132,2852132,3643745,3643745,3643745,3643745,5665829,3391885,3295888,2377312,2116346]⟩]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 114037564785704249 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 ![5000000000000,1490000000000,0,0] 114037564785704249 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 114037564785704249 ≤ 116587431863709352 := by decide +kernel
end p_30_8_8_0_0_v

namespace p_31_0_0_0_0_v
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
![1194784120213,15603216166,11489021682,0],
![3639603474,77931978117,0,556226282],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,223015882089,76072567970,1626488946],
![6102981255731,203622023144,0,0],
![42451190241639,0,0,0],
![0,641568983695,28846780916,0],
![21975148986067,216486084143,28201363994,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627694835,119627098670,18407587822,473493496]
  | some i => match i.val with
    | 1 => ![440665796022,127941038018,17328277830,406539117]
    | 3 => ![415912069843,127941038018,17328277830,431079839]
    | 4 => ![415912069843,127941038018,17328277830,431079839]
    | 5 => ![1398256506479,104784706007,17298256838,503792598]
    | 7 => ![1406162796367,104784706007,17298256838,503792598]
    | 9 => ![1296463396778,104784706007,17604201866,521414559]
    | 10 => ![1530204539011,105212721302,17625366345,495382591]
    | 12 => ![1365186613295,105158346265,20446010858,494962755]
    | 13 => ![1748794194618,104784706007,17298256838,503792598]
    | 15 => ![1461831079190,104784706007,17298256838,503792598]
    | 16 => ![1565605535930,107082775385,19501083384,442133069]
    | 17 => ![1578271906637,104784706007,17298256838,503792598]
    | 18 => ![1730010693253,106912527321,22470300361,440163326]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87575074,87575074,97239891,87575074,87575074,121449995,91930650,168321974,168321974,168321974,168321974,91930650,91930650,91930650,91930650,67388104,127199363,123599381,159667295,179897305],[5498297,5498297,5498297,5498297,5498297,4544971,4544971,4077746,4544971,4544971,3228199,4324977,2265920,2265920,2265920,2265920,4324977,4324977,4324977,4324977,5970905,3067220,3168018,2410049,2116346]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,120242924,91016966,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199363,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204920,115173299,115173299,145130205,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74947391,127199362,123599381,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,2661771,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343492,3067220,3168018,2385632,2116346]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,115173299,115173299,126204920,115173299,115173299,145515745,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75070465,127199362,123599381,161157356,179897305],[3498899,3498899,3498899,3498899,3498899,3403943,3403943,3095064,3403943,3403943,2653305,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5334978,3067220,3168018,2385235,2116346]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363,103670363,103670363,103670363,103670363,113514862,113514862,126042404,113514862,113514862,140166429,104603362,194261762,194261762,194261762,194261762,104603362,104603362,104603362,104603362,73362836,127199362,123960002,160826147,179897305],[3805906,3805906,3805906,3805906,3805906,3461608,3461608,3099615,3461608,3461608,2770778,3771466,1942849,1942849,1942849,1942849,3771466,3771466,3771466,3771466,5467694,3067220,3157921,2390750,2116346]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,128397215,118593941,118593941,151564432,104583712,196447783,196447783,196447783,196447783,104583712,104583712,104583712,104583712,77001350,127563858,123953560,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3033681,3308167,3308167,2544988,3772149,1916446,1916446,1916446,1916446,3772149,3772149,3772149,3772149,5201409,3057015,3158101,2378998,2116346]⟩,
⟨51784,105110260995,12433077372,0,0,0,0,[109165759,109165759,109165759,109165759,109165759,118159382,118159382,131199494,118159382,118159382,143517607,108634561,198906282,198906282,198906282,198906282,108634561,108634561,108634561,108634561,74432612,127724522,127310060,161033639,179897305],[3612829,3612829,3612829,3612829,3612829,3320335,3320335,2967695,3320335,3320335,2697185,3631299,1886752,1886752,1886752,1886752,3631299,3631299,3631299,3631299,5382533,3052516,3064121,2387295,2116346]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,162223586,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,80404006,127199362,123599381,162191843,179897305],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2367478,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4966030,3067220,3168018,2368007,2116346]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204920,115173299,115173299,148230307,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75937018,127199362,123599381,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,2600512,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5275034,3067220,3168018,2382436,2116346]⟩,
⟨48940,107033824414,11938762273,0,0,0,0,[125192038,125192038,125192038,125192038,125192038,131704243,131704243,142279036,131704243,131704243,153290682,111424753,209297847,209297847,209297847,209297847,111424753,111424753,111424753,111424753,77552410,129871879,126196260,161638751,179897305],[3123424,3123424,3123424,3123424,3123424,2956610,2956610,2724384,2956610,2956610,2516240,3534282,1785734,1785734,1785734,1785734,3534282,3534282,3534282,3534282,5163289,2996849,3095307,2377218,2116346]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,153908354,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77749586,127199362,123599381,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2505954,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5149650,3067220,3168018,2376581,2116346]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550,138338550,138338550,138338550,138338550,130910346,130910346,158576363,130910346,130910346,161307630,122100584,223562123,223562123,223562123,223562123,122100584,122100584,122100584,122100584,80111611,129757222,129696120,162135131,179897305],[2810919,2810919,2810919,2810919,2810919,2974044,2974044,2428217,2974044,2974044,2382732,3209983,1668266,1668266,1668266,1668266,3209983,3209983,3209983,3209983,4986256,2999367,3000709,2368952,2116346]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,124136475,124136475,134103638,124136475,124136476,147830282,107395870,201730079,201730079,201730079,201730079,107395870,107395870,107395870,107395870,75809321,128512620,124875470,161300664,179897305],[3374136,3374136,3374136,3374136,3374136,3152980,3152980,2903919,3152980,3152980,2607174,3674369,1852646,1852646,1852646,1852646,3674369,3674369,3674369,3674369,5283867,3030450,3132288,2382848,2116346]⟩]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 114920161659541698 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 ![5000000000000,1490000000000,0,0] 114920161659541698 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 114920161659541698 ≤ 117382055374270377 := by decide +kernel
end p_31_0_0_0_0_v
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

namespace p_31_11_0_0_0_v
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
![579068753312,75439265674,775229689,0],
![1720788384,0,9763904166,609003533],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,254365591067,71185798731,460107935],
![5635389865472,184897535249,0,1132176739],
![43085276824602,0,0,149540133],
![0,647882798306,34844650740,0],
![21977067801155,215686157625,28592275861,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206202125,101904619421,17317647942,537251348]
  | some i => match i.val with
    | 1 => ![440665755580,130387508713,16776153206,407709847]
    | 3 => ![440665755580,130387508713,16776153206,407709847]
    | 4 => ![440665755580,130387508713,16776153206,407709847]
    | 5 => ![1072235574713,96557652349,16746132213,524989126]
    | 7 => ![1123097021410,97538507485,17882302559,500794865]
    | 9 => ![1015723702583,96568117948,16832415582,556445324]
    | 10 => ![1173517173686,97396978790,19355057723,477713941]
    | 12 => ![972766466392,96595529822,17416874545,581716068]
    | 13 => ![1378508174473,96557652349,16746132213,514482708]
    | 15 => ![1109179288287,96557652349,16746132213,514482708]
    | 16 => ![1184937715039,96557652349,16746132213,514482708]
    | 17 => ![1198454354071,96557652349,16746132213,514482708]
    | 18 => ![1178227089617,97776234442,19526031811,475555248]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,93510666,85616475,129599840,129599840,129599840,129599840,85616475,85616475,85616475,85616475,64411047,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,113095931,113095931,122176627,113095931,113095931,112897832,98102844,156469220,156469220,156469220,156469220,98102844,98102844,98102844,98102844,70599892,119449474,116068829,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3476175,3476175,3207854,3476175,3476175,3483063,4041266,2463307,2463307,2463307,2463307,4041266,4041266,4041266,4041266,5687642,3284213,3378869,2391303,2116346]⟩,
⟨49888,97493849983,13575603452,0,0,0,0,[107941456,107941456,107941456,107941456,107941456,120771452,120771452,130468430,120771452,120771452,115377990,102189093,159906561,159906561,159906561,159906561,102189093,102189093,102189093,102189093,71391617,120828087,117408425,160946501,179897305],[3655398,3655398,3655398,3655398,3655398,3247198,3247198,2983749,3247198,3247198,3398212,3868525,2406064,2406064,2406064,2406064,3868525,3868525,3868525,3868525,5624615,3245613,3341361,2388746,2116346]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749,97621749,97621749,97621749,97621749,113514862,113514862,122629194,113514862,113514862,110142115,98325873,152649971,152649971,152649971,152649971,98325873,98325873,98325873,98325873,69720201,119464184,116141944,160622315,179897305],[4061603,4061603,4061603,4061603,4061603,3461608,3461608,3195183,3461608,3461608,3578880,4031837,2526910,2526910,2526910,2526910,4031837,4031837,4031837,4031837,5759222,3283801,3376822,2394145,2116346]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,121466338,121466338,137883425,121466338,121466338,117836642,106604546,163314096,163314096,163314096,163314096,106604546,106604546,106604546,106604546,72176477,120629166,119112619,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3227742,3227742,2820913,3227742,3227742,3329371,3701883,2349318,2349318,2349318,2349318,3701883,3701883,3701883,3701883,5562136,3251182,3293645,2386211,2116346]⟩,
⟨51784,96551296517,14342764675,0,0,0,0,[93493099,93493099,93493099,93493099,93493099,110611688,110611688,122818834,110611688,110611688,108047377,98925993,149746797,149746797,149746797,149746797,98925993,98925993,98925993,98925993,69051511,119502712,116859443,160492616,179897305],[4246059,4246059,4246059,4246059,4246059,3562553,3562553,3189873,3562553,3562553,3651715,4006468,2575258,2575258,2575258,2575258,4006468,4006468,4006468,4006468,5819919,3282722,3356732,2396305,2116346]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095931,113095931,122176627,113095931,113095932,127832692,98102844,177167986,177167986,177167986,177167986,98102844,98102844,98102844,98102844,75367455,119449474,116068829,161717649,179897305],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,3049488,4041266,2149311,2149311,2149311,2149311,4041266,4041266,4041266,4041266,5314434,3284213,3378869,2375904,2116346]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,113095931,113095931,122176627,113095931,113095931,114699324,98102844,158965974,158965974,158965974,158965974,98102844,98102844,98102844,98102844,71174971,119449474,116068829,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3476175,3476175,3207854,3476175,3476175,3420424,4041266,2421728,2421728,2421728,2421728,4041266,4041266,4041266,4041266,5641862,3284213,3378869,2389446,2116346]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002,113885002,113885002,113885002,113885002,113095932,113095932,122176627,113095932,113095932,118393546,98102845,164085930,164085930,164085930,164085930,98102845,98102845,98102845,98102845,72354255,119449474,116068829,161133213,179897305],[3448738,3448738,3448738,3448738,3448738,3476175,3476175,3207854,3476175,3476175,3313778,4041266,2336464,2336464,2336464,2336464,4041266,4041266,4041266,4041266,5547983,3284213,3378869,2385637,2116346]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095932,119052676,98102844,164999442,164999442,164999442,164999442,98102844,98102844,98102844,98102844,72564664,119449474,116068829,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,3295323,4041266,2321251,2321251,2321251,2321251,4041266,4041266,4041266,4041266,5531234,3284213,3378869,2384957,2116346]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040,113240040,113240040,113240040,113240040,124497299,124497299,138236865,124497299,124497299,118066314,108099130,163632408,163632408,163632408,163632408,108099130,108099130,108099130,108099130,72249794,121162218,119345913,161112952,179897305],[3471164,3471164,3471164,3471164,3471164,3142877,3142877,2813152,3142877,3142877,3322941,3649916,2344017,2344017,2344017,2344017,3649916,3649916,3649916,3649916,5556299,3236257,3287113,2385974,2116346]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,115845291,115845292,126171847,115845292,115845292,111823599,100071712,154980400,154980400,154980400,154980400,100071712,100071712,100071712,100071712,70256971,120113728,116714283,160726426,179897305],[3921503,3921503,3921503,3921503,3921503,3385128,3385128,3095990,3385128,3385128,3520414,3958034,2488101,2488101,2488101,2488101,3958034,3958034,3958034,3958034,5714940,3265614,3360797,2392411,2116346]⟩]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 108612262393585228 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 ![5000000000000,1490000000000,0,0] 108612262393585228 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 108612262393585228 ≤ 111005485502395063 := by decide +kernel
end p_31_11_0_0_0_v

namespace p_31_11_1_0_0_v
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
![698929951986,75439265674,775229689,0],
![1362885575,0,9763904166,609003533],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,249902393077,71185798731,437974787],
![5635389865472,189360733237,0,1144759047],
![43085276824602,0,0,159090973],
![0,647456786551,34844650740,0],
![21977425703964,216112169381,28592275861,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033932248220,95446702525,16746132213,547676859]
  | some i => match i.val with
    | 1 => ![440665755580,130387508713,16776153206,407709847]
    | 3 => ![440665755580,130387508713,16776153206,407709847]
    | 4 => ![440665755580,130387508713,16776153206,407709847]
    | 5 => ![1119084755661,95446702525,16746132213,518062452]
    | 7 => ![1207745771350,96544552475,18017860540,490451929]
    | 9 => ![1135584925308,96568117948,16832415582,512746918]
    | 10 => ![1173517173686,99854837055,18811112444,500038057]
    | 12 => ![1045540461031,95446702525,19613891063,543639675]
    | 13 => ![1378508174473,95446702525,16746132213,514483032]
    | 15 => ![1109179288287,95446702525,16746132213,521506827]
    | 16 => ![1184937715039,95446702525,16746132213,514483032]
    | 17 => ![1198454354071,95446702525,16770915573,514483032]
    | 18 => ![1198341941056,96251048983,19064888030,493085590]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616475,129599840,129599840,129599840,129599840,85616475,85616475,85616475,85616475,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,119449474,116068829,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,115182346,98102844,159635411,159635411,159635411,159635411,98102845,98102845,98102845,98102845,71329163,119449474,116068829,160934387,179897305],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,3403690,4041266,2410580,2410580,2410580,2410580,4041266,4041266,4041266,4041266,5629587,3284213,3378869,2388948,2116346]⟩,
⟨49888,96500342102,13790845084,0,0,0,0,[116077121,116077121,116077121,116077121,116077121,118391711,118391711,131457463,118391711,118391711,119505754,102676494,165627380,165627380,165627380,165627380,102676494,102676494,102676494,102676494,72709298,120992526,117568209,161202076,179897305],[3378637,3378637,3378637,3378637,3378637,3313830,3313830,2962030,3313830,3313830,3282637,3847921,2310794,2310794,2310794,2310794,3847921,3847921,3847921,3847921,5519720,3241008,3336887,2384490,2116346]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,115986943,98325873,160750531,160750531,160750531,160750531,98325873,98325873,98325873,98325873,71586010,119524719,116141944,160984205,179897305],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,3381162,4031837,2392010,2392010,2392010,2392010,4031837,4031837,4031837,4031837,5609141,3282106,3376822,2388118,2116346]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,117836642,105431741,163314096,163314096,163314096,163314096,105431741,105431741,105431741,105431741,72176477,121922088,118471463,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,3329371,3742663,2349318,2349318,2349318,2349318,3742663,3742663,3742663,3742663,5562136,3214981,3311597,2386211,2116346]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,111596082,98102844,154665077,154665077,154665077,154665077,98102844,98102844,98102844,98102844,70184342,119449474,119449474,160712339,179897305],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,3528325,4041266,2493352,2493352,2493352,2493352,4041266,4041266,4041266,4041266,5720722,3284213,3284213,2392646,2116346]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095931,113095931,122176627,113095931,113095931,127832692,98102844,177167986,177167986,177167986,177167986,98102844,98102844,98102845,98102844,75367455,119449474,116068829,161717649,179897305],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,3049488,4041266,2149311,2149311,2149311,2149311,4041266,4041266,4041266,4041266,5314434,3284213,3378869,2375904,2116346]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,114699324,98102844,158965974,158965974,158965974,158965974,98102845,98102844,98102844,98102844,71174971,119449474,116068829,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,3420424,4041266,2421728,2421728,2421728,2421728,4041266,4041266,4041266,4041266,5641862,3284213,3378869,2389446,2116346]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002,113885002,113885002,113885002,113885002,113095931,113095931,122176627,113095931,113095931,118393546,98102844,164085930,164085930,164085930,164085930,98102844,98102844,98102844,98102844,72354255,119449474,116068829,161133213,179897305],[3448738,3448738,3448738,3448738,3448738,3476175,3476175,3207854,3476175,3476175,3313778,4041266,2336464,2336464,2336464,2336464,4041266,4041266,4041266,4041266,5547983,3284213,3378869,2385637,2116346]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,119052676,98102844,164999442,164999442,164999442,164999442,98102844,98102844,98102844,98102844,72564664,119449474,116068829,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,3295323,4041266,2321251,2321251,2321251,2321251,4041266,4041266,4041266,4041266,5531234,3284213,3378869,2384957,2116346]⟩,
⟨50132,96206970642,13855068352,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,117756164,117756164,130751776,117756164,117756164,119047185,106441085,164991832,164991832,164991832,164991832,106441085,106441085,106441085,106441085,72562912,120580001,118802356,161173683,179897305],[3403943,3403943,3403943,3403943,3403943,3331625,3331625,2977527,3331625,3331625,3295477,3707567,2321378,2321378,2321378,2321378,3707567,3707567,3707567,3707567,5531373,3252559,3302332,2384963,2116346]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788,99371788,99371788,99371788,99371788,106644891,106644891,118414260,106644891,106644891,111030027,98102844,153880560,153880560,153880560,153880560,98102845,98102845,98102845,98102845,70003644,119449474,116068829,160677291,179897305],[3987623,3987623,3987623,3987623,3987623,3700481,3700481,3313198,3700481,3700481,3548007,4041266,2506417,2506417,2506417,2506417,4041266,4041266,4041266,4041266,5735107,3284213,3378869,2393229,2116346]⟩]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 107824724242411369 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 ![5000000000000,1490000000000,0,0] 107824724242411369 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 107824724242411369 ≤ 110189667203545831 := by decide +kernel
end p_31_11_1_0_0_v

namespace p_31_11_8_0_0_v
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
![4763488668,29138572110,8790627456,129401895],
![0,22887909524,0,560082741],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,459754834225,0,1687315760],
![4905576019437,0,72039068289,0],
![627536299839,0,0,0],
![43448214772098,866490032060,35739887580,0],
![21978788589540,0,28592275863,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206202124,101904619421,17317647942,537251348]
  | some i => match i.val with
    | 1 => ![440665755579,130387508713,16776153206,407709847]
    | 3 => ![440665755579,130387508713,16776153206,407709847]
    | 4 => ![440665755579,130387508713,16776153206,407709847]
    | 5 => ![1072235574712,96557652349,16746132212,524989126]
    | 7 => ![1123097021409,97310029699,17882302486,500794865]
    | 9 => ![1015723702582,96568117948,16832415582,556445324]
    | 10 => ![1173517173685,97396978790,19355057723,477714424]
    | 12 => ![964182615030,96954001002,17547295433,587424823]
    | 13 => ![1378508174472,96557652349,16746132212,514483005]
    | 15 => ![1109179288286,96557652349,16746132212,514483005]
    | 16 => ![1184937715038,96557652349,16746132212,514483005]
    | 17 => ![1198454354070,96557652349,16746132212,514483005]
    | 18 => ![1178227089616,97776234442,18479043105,476064859]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,107343770,115013600,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3409496,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,115013600,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3409496,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,107343770,115013600,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3409496,2411294,2116346]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,113095932,113095932,122176627,113095932,113095932,84892811,91816082,117656041,117656041,117656041,117656041,91816083,91816083,91816083,91816083,66542346,112203008,115013600,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3476175,3476175,3207854,3476175,3476175,4699054,4330763,3334428,3334428,3334428,3334428,4330763,4330763,4330763,4330763,6047674,3507222,3409496,2391303,2116346]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456,107941456,107941456,107941456,107941456,120771452,120771452,130468430,120771452,120771452,87372969,95902331,121093382,121093382,121093382,121093382,95902331,95902331,95902331,95902331,67334071,112824639,116353196,160946501,179897305],[3655398,3655398,3655398,3655398,3655398,3247198,3247198,2983749,3247198,3247198,4555180,4134289,3238184,3238184,3238184,3238184,4134289,4134289,4134289,4134289,5975810,3485608,3370907,2388746,2116346]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749,97621749,97621749,97621749,97621749,113514862,113514862,122629194,113514862,113514862,82137095,91892181,113836793,113836793,113836793,113836793,91892181,91892181,91892181,91892181,65662655,111512309,115086715,160622315,179897305],[4061603,4061603,4061603,4061603,4061603,3461608,3461608,3195183,3461608,3461608,4862953,4326920,3450414,3450414,3450414,3450414,4326920,4326920,4326920,4326920,6127523,3531238,3406954,2394145,2116346]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,121466338,121466338,137883425,121466338,121466338,89831621,96297731,124500917,124500917,124500917,124500917,96297731,96297731,96297731,96297731,68118931,113440881,116523531,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3227742,3227742,2820913,3227742,3227742,4430996,4117574,3142775,3142775,3142775,3142775,4117574,4117574,4117574,4117574,5904569,3464180,3366138,2386211,2116346]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[92668101,92668101,92668101,92668101,92668101,110031567,110031567,122174691,110031567,110031567,79623779,94698049,110353497,110353497,110353497,110353497,94698049,94698049,94698049,94698049,64860345,110882367,115900916,160466700,179897305],[4287729,4287729,4287729,4287729,4287729,3582724,3582724,3207908,3582724,3582724,5020002,4185199,3571530,3571530,3571530,3571530,4185199,4185199,4185199,4185199,6208673,3553141,3383571,2396736,2116346]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,99827671,91816083,138354808,138354808,138354808,138354808,91816083,91816083,91816083,91816083,71309909,115343839,115013600,161717649,179897305],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,3968351,4330763,2810561,2810561,2810561,2810561,4330763,4330763,4330763,4330763,5631120,3399168,3409496,2375904,2116346]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,113095931,113095931,122176627,113095931,113095931,86694304,91816082,120152795,120152795,120152795,120152795,91816082,91816082,91816082,91816082,67117425,112654537,115013600,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3476175,3476175,3207854,3476175,3476175,4591909,4330763,3264520,3264520,3264520,3264520,4330763,4330763,4330763,4330763,5995475,3491522,3409496,2389446,2116346]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002,113885002,113885002,113885002,113885002,113095931,113095931,122176627,113095931,113095931,90388526,91816082,125272752,125272752,125272752,125272752,91816082,91816082,91816082,91816082,68296709,113580464,115013600,161133213,179897305],[3448738,3448738,3448738,3448738,3448738,3476175,3476175,3207854,3476175,3476175,4402867,4330763,3121164,3121164,3121164,3121164,4330763,4330763,4330763,4330763,5888432,3459327,3409496,2385637,2116346]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,91047655,91816082,126186263,126186263,126186263,126186263,91816082,91816083,91816082,91816083,68507118,113745670,115013600,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,4369576,4330763,3095587,3095587,3095587,3095587,4330763,4330763,4330763,4330763,5869333,3453583,3409496,2384957,2116346]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040,113240040,113240040,113240040,113240040,124497299,124497299,134822241,124497299,124497299,90061294,97667300,124819229,124819229,124819229,124819229,97667300,97667300,97667300,97667300,68192248,113498446,117056583,161112952,179897305],[3471164,3471164,3471164,3471164,3471164,3142877,3142877,2888138,3142877,3142877,4419396,4059678,3133863,3133863,3133863,3133863,4059678,4059678,4059678,4059678,5897914,3462179,3351213,2385974,2116346]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,115845291,115845292,126171847,115845292,115845292,83818578,93784950,116167222,116167222,116167222,116167222,93784950,93784950,93784950,93784950,66199425,111933760,115659054,160726426,179897305],[3921503,3921503,3921503,3921503,3921503,3385128,3385128,3095990,3385128,3385128,4762945,4231318,3376114,3376114,3376114,3376114,4231318,4231318,4231318,4231318,6078801,3516584,3390343,2392411,2116346]⟩]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 106238408978810242 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 ![5000000000000,1490000000000,0,0] 106238408978810242 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 106238408978810242 ≤ 108634916146624693 := by decide +kernel
end p_31_11_8_0_0_v

namespace p_31_11_9_0_0_v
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
![124624687343,26900551434,8790627456,111319559],
![0,25125930201,0,578165078],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,460124251087,0,1666229364],
![4905576019436,0,72759736735,0],
![697038312653,0,0,0],
![43378712759284,866120615198,35019219133,0],
![21978788589539,0,28592275864,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033932248220,95446702525,16746132212,547680242]
  | some i => match i.val with
    | 1 => ![440665755580,130387508713,16776153206,407709847]
    | 3 => ![440665755580,130387508713,16776153206,407709847]
    | 4 => ![440665755580,130387508713,16776153206,407709847]
    | 5 => ![1119084755661,95446702525,16746132212,518061909]
    | 7 => ![1219283425266,96263500724,17720097649,487224374]
    | 9 => ![1135584925308,96568117948,16832415582,512747087]
    | 10 => ![1173517173686,99854837055,18811112444,500038057]
    | 12 => ![1045540461031,95446702525,17580615903,543639675]
    | 13 => ![1378508174473,95446702525,16746132212,514482876]
    | 15 => ![1109179288287,95446702525,16746132212,521506827]
    | 16 => ![1184937715039,95446702525,16746132212,514482876]
    | 17 => ![1198454354071,95446702525,16770915573,514482876]
    | 18 => ![1207368001411,95898113415,17944727998,499418163]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353501,107343770,115863063,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3384630,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353501,107343770,115863063,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3384630,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,107343770,115863063,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3676180,3384630,2411294,2116346]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,87177326,91816082,120822232,120822232,120822232,120822232,91816082,91816082,91816082,91816082,67271617,112775603,115863063,160934387,179897305],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,4565061,4330763,3245776,3245776,3245776,3245776,4330763,4330763,4330763,4330763,5981479,3487313,3384630,2388948,2116346]⟩,
⟨49888,96219416782,13851707032,0,0,0,0,[117185997,117185997,117185997,117185997,117185997,119171448,119171448,129282665,119171448,119171448,92063340,95317979,127593938,127593938,127593938,127593938,95317979,95317979,95317979,95317979,68831349,114000243,117011090,161236911,179897305],[3347589,3347589,3347589,3347589,3347589,3291997,3291997,3009789,3291997,3291997,4318275,4158992,3056173,3056173,3056173,3056173,4158992,4158992,4158992,4158992,5839903,3444731,3352486,2383910,2116346]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,87981922,92039111,121937352,121937352,121937352,121937352,92039111,92039111,92039111,92039111,67528464,112977268,115936178,160984205,179897305],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,4524422,4319498,3214554,3214554,3214554,3214554,4319498,4319498,4319498,4319498,5958165,3480301,3382583,2388118,2116346]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,89831621,99144979,124500917,124500917,124500917,124500917,99144979,99144979,99144979,99144979,68118931,113440881,118265696,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,4430996,3997211,3142775,3142775,3142775,3142775,3997211,3997211,3997211,3997211,5904569,3464180,3317358,2386211,2116346]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,83591062,91816083,115851898,115851898,115851898,115851898,91816083,91816083,91816083,91816083,66126796,111876735,115863063,160712339,179897305],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,4776477,4330763,3384943,3384943,3384943,3384943,4330763,4330763,4330763,4330763,6085394,3518567,3384630,2392646,2116346]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,99827671,91816083,138354808,138354808,138354808,138354808,91816083,91816083,91816083,91816083,71309909,115863063,115863063,161717649,179897305],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,3968351,4330763,2810561,2810561,2810561,2810561,4330763,4330763,4330763,4330763,5631120,3384630,3384630,2375904,2116346]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,86694304,91816083,120152795,120152795,120152795,120152795,91816083,91816083,91816083,91816083,67117425,112654537,115863063,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,4591909,4330763,3264520,3264520,3264520,3264520,4330763,4330763,4330763,4330763,5995475,3491522,3384630,2389446,2116346]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002,113885002,113885002,113885002,113885002,113095932,113095932,122176627,113095932,113095932,90388526,91816083,125272752,125272752,125272752,125272752,91816083,91816083,91816083,91816083,68296709,113580464,115863063,161133213,179897305],[3448738,3448738,3448738,3448738,3448738,3476175,3476175,3207854,3476175,3476175,4402867,4330763,3121164,3121164,3121164,3121164,4330763,4330763,4330763,4330763,5888432,3459327,3384630,2385637,2116346]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,91047655,91816082,126186263,126186263,126186263,126186263,91816082,91816082,91816082,91816082,68507118,113745670,115863063,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,4369576,4330763,3095587,3095587,3095587,3095587,4330763,4330763,4330763,4330763,5869333,3453583,3384630,2384957,2116346]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796,116040796,116040796,116040796,116040796,118366168,118366168,130921564,118366168,118366168,91482303,94896890,126788658,126788658,126788658,126788658,94896890,94896890,94896890,94896890,68645869,113854611,116497530,161200935,179897305],[3379654,3379654,3379654,3379654,3379654,3314545,3314545,2973798,3314545,3314545,4347622,4176793,3078720,3078720,3078720,3078720,4176793,4176793,4176793,4176793,5856739,3449795,3366866,2384509,2116346]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788,99371788,99371788,99371788,99371788,106644891,106644891,118414260,106644891,106644892,83025006,91816082,115067381,115067381,115067381,115067381,91816083,91816083,91816083,91816083,65946098,111734857,115863063,160677291,179897305],[3987623,3987623,3987623,3987623,3987623,3700481,3700481,3313198,3700481,3700481,4810144,4330763,3407626,3407626,3407626,3407626,4330763,4330763,4330763,4330763,6101795,3523500,3384630,2393229,2116346]⟩]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 105449486491765482 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 ![5000000000000,1490000000000,0,0] 105449486491765482 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 105449486491765482 ≤ 107818150742846436 := by decide +kernel
end p_31_11_9_0_0_v

namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![462783764571,0,0,401614422],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2305879940,0,0],
![0,0,0,0],
![0,0,0,4796345],
![0,0,0,0],
![0,0,0,0],
![399708851211,38225503346,0,698876772],
![0,22810721562,7173322026,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,460439661971,70798126459,421893006],
![4905576019437,0,0,1206643504],
![44075751071935,0,2452082934,0],
![0,866331914305,36129546878,0],
![21978788589540,0,28056656265,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1252587678702,100557674335,17298256838,574733531]
  | some i => match i.val with
    | 1 => ![440665755582,127941038018,17328277830,406539147]
    | 3 => ![440665755582,127941038018,17328277830,406539147]
    | 4 => ![440665755582,127941038018,17328277830,406539147]
    | 5 => ![1398256375005,100557674335,17298256838,554071717]
    | 7 => ![1406162996102,101555056187,17298256838,554071717]
    | 9 => ![1297788101278,100570219368,17588350236,558905612]
    | 10 => ![1530204738746,101270634001,18497784341,521245286]
    | 12 => ![1380650988252,101480732978,19164600863,529888583]
    | 13 => ![1822496013255,100557674335,17298256838,554071717]
    | 15 => ![1461830947716,100557674335,17298256838,554071717]
    | 16 => ![1677862676265,103409379895,18389771953,523523191]
    | 17 => ![1578272106372,100557674335,17298256838,554071717]
    | 18 => ![1674713671746,106264272937,23815249025,435824571]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72243406,72243406,72243406,72243406,72243406,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353501,107343770,115185646,159592557,179897305],[5556808,5556808,5556808,5556808,5556808,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3403598,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72243406,72243406,72243406,72243406,72243406,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,107343770,115185646,159592557,179897305],[5556808,5556808,5556808,5556808,5556808,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3403598,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72243406,72243406,72243406,72243406,72243406,73453926,73453926,67795989,73453926,73453926,63546279,76956848,105951815,105951815,105951815,105951815,76956848,76956848,76956848,76956848,60353500,107343770,115185646,159592557,179897305],[5556808,5556808,5556808,5556808,5556808,5460443,5460443,5933882,5460443,5460443,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3403598,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,105402942,105402942,104926952,105402942,105402942,87674703,87986220,146181556,146181556,146181556,146181556,87986220,87986220,87986220,87986220,68055868,113391366,115185646,161086499,179897305],[3520882,3520882,3520882,3520882,3520882,3743664,3743664,3760214,3743664,3743664,4539939,4524205,2638683,2638683,2638683,2638683,4524205,4524205,4524205,4524205,5910293,3465902,3403598,2386415,2116346]⟩,
⟨49888,101508591849,12705817103,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,114326485,114326485,105520256,114326485,114326485,88060243,87986220,146824374,146824374,146824374,146824374,87986220,87986220,87986220,87986220,68178942,113487998,115185646,161110371,179897305],[3498899,3498899,3498899,3498899,3498899,3433388,3433388,3739585,3433388,3433388,4520466,4524205,2624567,2624567,2624567,2624567,4524205,4524205,4524205,4524205,5899122,3462542,3403598,2386017,2116346]⟩,
⟨53272,100524198058,15980495750,0,0,0,0,[103776292,103776292,103776292,103776292,103776292,105515182,105515183,97387662,105515183,105515183,82775524,88077439,138013071,138013071,138013071,138013071,88077439,88077439,88077439,88077439,66491934,112163426,115527582,160783161,179897305],[3801428,3801428,3801428,3801428,3801428,3739761,3739761,4071499,3739761,3739761,4824982,4519598,2818066,2818066,2818066,2818066,4519598,4519598,4519598,4519598,6052250,3508598,3394024,2391466,2116346]⟩,
⟨58946,101224297610,18488416793,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,111781769,111781769,114828514,111781769,111781769,94108930,92203378,156909456,156909456,156909456,156909456,92203378,92203378,92203378,92203378,70109827,115004053,116568157,161484883,179897305],[3202684,3202684,3202684,3202684,3202684,3521869,3521869,3415932,3521869,3521869,4214954,4311202,2455976,2455976,2455976,2455976,4311202,4311202,4311202,4311202,5726654,3409828,3364888,2379780,2116346]⟩,
⟨51784,101434302075,13253262115,0,0,0,0,[110402355,110402355,110402355,110402355,110402355,112252273,112252273,103605814,112252273,112252273,86816201,94698049,144750161,144750161,144750161,144750161,94698049,94698049,94698049,94698049,67781814,113176189,116863456,161033344,179897305],[3569832,3569832,3569832,3569832,3569832,3505509,3505509,3808635,3505509,3505509,4584659,4185199,2670117,2670117,2670117,2670117,4185199,4185199,4185199,4185199,5935169,3473384,3356620,2387300,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,105402942,105402943,124225675,105402943,105402943,108362015,87986221,165271414,165271414,165271414,165271414,87986221,87986221,87986221,87986221,74659751,115566077,115185646,162367381,179897305],[3095064,3095064,3095064,3095064,3095064,3743664,3743664,3150482,3743664,3743664,3640775,4524205,2316722,2316722,2316722,2316722,4524205,4524205,4524205,4524205,5364452,3392946,3403598,2365084,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,105402943,105402943,109697666,105402943,105402943,90774805,87986221,151350411,151350411,151350411,151350411,87986221,87986221,87986221,87986221,69045495,114168381,115185646,161278446,179897305],[3355769,3355769,3355769,3355769,3355769,3743664,3743664,3594334,3743664,3743664,4383357,4524205,2548552,2548552,2548552,2548552,4524205,4524205,4524205,4524205,5820465,3438885,3403598,2383218,2116346]⟩,
⟨48940,103362081394,12702525272,0,0,0,0,[134168599,134168599,134168599,134168599,134168599,124196609,124196609,125908971,124196609,124196609,101309227,91910767,168914636,168914636,168914636,168914636,91910767,91910767,91910767,91910767,72408333,116808750,116472231,161930698,179897305],[2902492,2902492,2902492,2902492,2902492,3151296,3151296,3103351,3151296,3151296,3905720,4325981,2256051,2256051,2256051,2256051,4325981,4325981,4325981,4325981,5543679,3358152,3367574,2372356,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,105402942,105402943,118435549,105402943,105402943,96452852,87986220,160817517,160817517,160817517,160817517,87986220,87986220,87986220,87986220,70858062,115566077,115185646,161630010,179897305],[3095064,3095064,3095064,3095064,3095064,3743664,3743664,3312602,3743664,3743664,4111017,4524205,2390894,2390894,2390894,2390894,4524205,4524205,4524205,4524205,5667090,3392946,3403598,2377363,2116346]⟩,
⟨50132,106215690168,11672082447,0,0,0,0,[133916775,133916775,133916775,133916775,133916775,136160703,136160703,125672649,136160703,136160703,101155661,109445858,168658592,168658592,168658592,168658592,109445858,109445858,109445858,109445858,72359311,116770259,122867696,161921190,179897305],[2908022,2908022,2908022,2908022,2908022,2858745,2858745,3109968,2858745,2858745,3912212,3603090,2260315,2260315,2260315,2260315,3603090,3603090,3603090,3603090,5547581,3359229,3188505,2372514,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[100161887,100161887,100161887,100161887,100161887,101840214,101840214,93995765,101840214,101840214,80571404,87986220,134338103,134338103,134338103,134338103,87986220,87986220,87986220,87986220,65788326,111610981,115185646,160646690,179897305],[3954222,3954222,3954222,3954222,3954222,3883273,3883273,4220670,3883273,3883273,4956074,4524205,2898770,2898770,2898770,2898770,4524205,4524205,4524205,4524205,6116116,3527807,3403598,2393739,2116346]⟩]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 106950370526396047 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 ![5000000000000,1490000000000,0,0] 106950370526396047 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 106950370526396047 ≤ 109318202687220720 := by decide +kernel
end p_31_13_9_0_0_v

namespace p_31_15_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![505234044369,6908759982,0,0],
![0,0,0,3719754],
![0,674536837,0,0],
![0,0,0,0],
![0,0,0,0],
![327116567995,45183713243,0,133494416],
![0,15490152956,8342643114,584596939],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2574005243724,306444011701,0,436687839],
![4905576019437,153194057395,69210383027,1207030170],
![599289522963,0,3600974395,0],
![43476461548973,867133507182,60675260790,0],
![21978788589539,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![783568571354,95946615438,16128935749,561826624]
  | some i => match i.val with
    | 1 => ![440665755580,133122313496,16158956743,407046737]
    | 3 => ![440665755580,133122313496,16158956743,407046737]
    | 4 => ![440665755580,133122313496,16158956743,407046737]
    | 5 => ![757384844358,95725517556,16153305596,603160627]
    | 7 => ![912553277020,97065994694,17068276109,508984942]
    | 9 => ![749734247813,99790056134,16153189426,588462928]
    | 10 => ![829017069468,104575352734,17766421519,538237741]
    | 12 => ![689386486191,95657971057,16620737885,642324458]
    | 13 => ![985963432006,96348739930,16128935749,535933169]
    | 15 => ![797265388079,95998977231,16128935749,552037149]
    | 16 => ![657575014111,97301568776,16128935749,674311085]
    | 17 => ![835597529755,98217154855,16153719109,535933625]
    | 18 => ![679714135104,95642616165,16598975094,652049942]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,133061648693,16150611956,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,79355962,79355962,73243408,79355962,79355962,63546279,76956849,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353501,107343770,114668364,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,5038528,5038528,5477201,5038528,5038528,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3421500,2411294,2116346]⟩,
⟨66736,133061648693,16150611956,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,79355962,79355962,73243408,79355962,79355962,63546279,76956848,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,107343771,114668364,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,5038528,5038528,5477201,5038528,5038528,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3421500,2411294,2116346]⟩,
⟨66736,133061648693,16150611956,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,79355962,79355962,73243408,79355962,79355962,63546279,76956849,105951815,105951815,105951815,105951815,76956849,76956849,76956849,76956849,60353500,107343770,114668364,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,5038528,5038528,5477201,5038528,5038528,6343581,5204487,3724579,3724579,3724579,3724579,5204487,5204487,5204487,5204487,6689122,3676180,3421500,2411294,2116346]⟩,
⟨53888,95681675624,16145016140,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,100586637,100586638,94748519,102655789,102655789,77520718,87986220,129251642,129251642,129251642,129251642,87986220,87986220,87986220,87986220,64814475,110846351,112388384,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,3936267,3936267,4183065,3848796,3848796,5165482,4524205,3010470,3010470,3010470,3010470,4524205,4524205,4524205,4524205,6213383,3554394,3500776,2396885,2116346]⟩,
⟨49888,97021549751,13677926418,0,0,0,0,[112610160,112610160,112610160,112610160,112610160,115271601,115271601,106392573,115271601,115271601,85087252,91363623,141867454,141867454,141867454,141867454,91363623,91363623,91363623,91363623,67229892,112742842,115775579,160926294,179897305],[3493065,3493065,3493065,3493065,3493065,3401191,3401191,3709254,3401191,3401191,4687490,4353617,2733423,2733423,2733423,2733423,4353617,4353617,4353617,4353617,5985266,3488452,3387080,2389083,2116346]⟩,
⟨53272,99744385779,16144890244,0,0,0,0,[92518092,92518092,92518092,92518092,92518092,102033781,102033781,94174423,102033781,102033781,77147660,87986220,128629634,128629634,128629634,128629634,87986220,87986220,87986220,87986220,64695385,110752847,114668364,160434704,179897305],[4295306,4295306,4295306,4295306,4295306,3875091,3875091,4211646,3875091,3875091,5191288,4524205,3027174,3027174,3027174,3027174,4524205,4524205,4524205,4524205,6225609,3557645,3421500,2397269,2116346]⟩,
⟨58946,104527529722,17757382973,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,108479767,108479767,100123893,108479767,108479767,81013741,93778059,135075619,135075619,135075619,135075619,93778059,93778059,93778059,93778059,65929531,111721849,116567104,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3636681,3636681,3955829,3636681,3636681,4929765,4231666,2882574,2882574,2882574,2882574,4231666,4231666,4231666,4231666,6103299,3523952,3364918,2393283,2116346]⟩,
⟨51784,95614159511,14551859905,0,0,0,0,[85071075,85071075,85071075,85071075,85071075,97127255,97127256,89645832,97127255,97127255,74204893,88097870,123723108,123723108,123723108,123723108,88097870,88097870,88097870,88097870,63755984,110015266,111960116,160252499,179897305],[4688452,4688452,4688452,4688452,4688452,4082507,4082507,4440380,4082507,4082507,5400661,4518566,3164554,3164554,3164554,3164554,4518566,4518566,4518566,4518566,6322052,3583291,3515667,2400303,2116346]⟩,
⟨46746,96304617643,11769131935,0,0,0,0,[117673570,117673570,117673570,117673570,117673570,108927561,108927561,111901370,108927561,108927561,88666975,87986220,147835990,147835990,147835990,147835990,87986220,87986220,87986220,87986220,68372625,113640071,114668364,161147937,179897305],[3333937,3333937,3333937,3333937,3333937,3621111,3621111,3517710,3621111,3621111,4489821,4524205,2607079,2607079,2607079,2607079,4524205,4524205,4524205,4524205,5881541,3457255,3421500,2385392,2116346]⟩,
⟨49416,95955012284,13724633526,0,0,0,0,[98383496,98383496,98383496,98383496,98383496,105798246,105798246,97741222,105898250,105898250,79465436,87986220,132494103,132494103,132494103,132494103,87986220,87986220,87986220,87986220,65435275,111333779,114122210,160578212,179897305],[4029401,4029401,4029401,4029401,4029401,3729919,3729919,4056553,3726442,3726442,5030956,4524205,2939265,2939265,2939265,2939265,4524205,4524205,4524205,4524205,6149648,3537446,3440490,2394879,2116346]⟩,
⟨48940,96041113133,14225367324,0,0,0,0,[81145504,81145504,81145504,81145504,81145504,94540861,94540861,87258660,94540861,94540861,72653662,87986220,121136714,121136714,121136714,121136714,87986220,87986220,87986220,87986220,63260794,109626463,114668364,160156453,179897305],[4921929,4921929,4921929,4921929,4921929,4193138,4193138,4560953,4193138,4193138,5524149,4524205,3236971,3236971,3236971,3236971,4524205,4524205,4524205,4524205,6372891,3596810,3421500,2401903,2116346]⟩,
⟨54848,98172192065,16145426187,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,108927561,108927561,100617711,108927561,108927561,81334634,87986220,135610649,135610649,135610649,135610649,87986220,87986220,87986220,87986220,66031967,111802279,114668364,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3621111,3621111,3934953,3621111,3621111,4910680,4524205,2870824,2870824,2870824,2870824,4524205,4524205,4524205,4524205,6094001,3521156,3421500,2392952,2116346]⟩,
⟨50132,95598811527,13987712969,0,0,0,0,[83877498,83877498,83877498,83877498,83877498,96340857,96340858,88920008,96340857,96340857,73733238,87986220,122936710,122936710,122936710,122936710,87986220,87986220,87986220,87986220,63605421,109897050,111862761,160223296,179897305],[4759441,4759441,4759441,4759441,4759441,4115751,4115751,4477041,4115751,4115751,5438208,4524205,3186572,3186572,3186572,3186572,4524205,4524205,4524205,4524205,6337510,3587401,3519053,2400790,2116346]⟩,
⟨45067,95902674047,13496909363,0,0,0,0,[96693273,96693273,96693273,96693273,96693273,104784633,104784633,96713385,104784633,104784633,78797527,87986220,131380486,131380486,131380486,131380486,87986220,87986220,87986220,87986220,65222062,111166373,113790219,160536858,179897305],[4100853,4100853,4100853,4100853,4100853,3765163,3765163,4100003,3765163,3765163,5077158,4524205,2963720,2963720,2963720,2963720,4524205,4524205,4524205,4524205,6171538,3543266,3452034,2395568,2116346]⟩]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 101578465476618900 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 ![5000000000000,1490000000000,0,0] 101578465476618900 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 101578465476618900 ≤ 103946283050990560 := by decide +kernel
end p_31_15_11_0_0_v

namespace p_31_15_15_0_0_v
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
![570619178338,37471409721,0,0],
![0,13629901488,4045261289,720398862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,459060547098,0,1472450835],
![4905576019436,0,75620704204,0],
![599289522963,0,0,0],
![43476461548973,867846243818,35695386614,0],
![21978788589537,0,28929668503,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![758186370124,90610480352,17616970790,613615785]
  | some i => match i.val with
    | 1 => ![440665755581,126528812748,17646991783,407046737]
    | 3 => ![440665755581,126528812748,17646991783,407046737]
    | 4 => ![440665755581,126528812748,17646991783,407046737]
    | 5 => ![757384844359,90270157430,17616970790,677238470]
    | 7 => ![941117403054,93947900422,18357009195,538250650]
    | 9 => ![729975312878,92731498567,17641224467,635016613]
    | 10 => ![829017069469,96865398720,19472700987,566257590]
    | 12 => ![688213958733,89777329696,19321363119,769372716]
    | 13 => ![1039102271746,91537709348,17616970790,561861112]
    | 15 => ![840821026795,91537709348,17616970790,561861112]
    | 16 => ![664703625284,90887316210,17616970790,688922985]
    | 17 => ![835597529756,91537709348,17641754150,561861568]
    | 18 => ![681872505889,89732078911,20047519423,777831929]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,114668364,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3421500,2411294,2116346]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,114668364,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3421500,2411294,2116346]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,107343770,114668364,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3676180,3421500,2411294,2116346]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,95083650,95083650,72923522,103842346,103842346,75212401,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64814475,110755370,110755370,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,4168898,4168898,5502666,3798636,3798636,5325159,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6213383,3557557,3557557,2396885,2116346]⟩,
⟨49888,93904858148,14353151850,0,0,0,0,[116135011,116135011,116135011,116135011,116135011,115173299,115173299,86711066,123475667,123475667,84171816,80546012,151295887,151295887,151295887,151295887,80546012,80546012,80546012,80546012,67674533,113091957,115540658,161012536,179897305],[3377016,3377016,3377016,3377016,3377016,3403943,3403943,4590912,3171482,3171482,4741936,4957584,2549460,2549460,2549460,2549460,4957584,4957584,4957584,4957584,5944906,3476313,3393658,2387646,2116346]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828,90079828,90079828,90079828,90079828,92611081,92611081,70866698,100913450,100913450,73875837,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64387811,110511352,114668364,160375047,179897305],[4418459,4418459,4418459,4418459,4418459,4290609,4290609,5666402,3922451,3922451,5426856,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6257186,3566042,3421500,2398263,2116346]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103194455,103194455,78298896,111496824,111496824,78705424,84461740,158651106,158651106,158651106,158651106,84461740,84461740,84461740,84461740,65929531,111721849,116824352,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3826025,3826025,5111651,3531776,3531776,5083529,4724693,2426972,2426972,2426972,2426972,4724693,4724693,4724693,4724693,6103299,3523952,3357715,2393283,2116346]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367,84926367,84926367,84926367,84926367,88148495,88148496,67732837,96450864,96450864,71839393,84014733,157426114,157426114,157426114,157426114,84014733,84014733,84014733,84014733,63737730,107630676,107630676,160248958,179897305],[4697058,4697058,4697058,4697058,4697058,4516009,4516009,5939614,4111101,4111101,5588970,4751279,2447372,2447372,2447372,2447372,4751279,4751279,4751279,4751279,6323926,3666204,3666204,2400362,2116346]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474,128226474,128226474,128226474,128226474,103897647,103897647,94063983,118977329,118977329,88949885,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69199807,114289541,114668364,161308376,179897305],[3038462,3038462,3038462,3038462,3038462,3796298,3796298,4217225,3297433,3297433,4475531,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5806458,3434672,3421500,2382720,2116346]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322,103758322,103758322,103758322,103758322,103897647,103897647,79184701,112758201,112758201,79281038,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66113280,111866122,114668364,160709717,179897305],[3802188,3802188,3802188,3802188,3802188,3796298,3796298,5050375,3487918,3487918,5043711,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6086620,3518936,3421500,2392689,2116346]⟩,
⟨48940,90845650733,15306080741,0,0,0,0,[82025184,82025184,82025184,82025184,82025184,85636245,85636245,65968603,93938614,93938614,70692960,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,63371761,109713590,114668364,160177976,179897305],[4869609,4869609,4869609,4869609,4869609,4654838,4654838,6099753,4223557,4223557,5680233,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6361498,3593780,3421500,2401545,2116346]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103897647,103897647,78792714,112200015,112200015,79026316,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66031967,111802279,114668364,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3796298,3796298,5077491,3507326,3507326,5061332,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6094001,3521156,3421500,2392952,2116346]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844,84143844,84143844,84143844,84143844,87470877,87470877,67256978,95773246,95773246,71530171,86625631,156748496,156748496,156748496,156748496,86625631,86625631,86625631,86625631,63639019,107343770,107343770,160229813,179897305],[4743600,4743600,4743600,4743600,4743600,4550234,4550234,5982808,4139746,4139746,5613586,4595993,2458657,2458657,2458657,2458657,4595993,4595993,4595993,4595993,6334060,3676180,3676180,2400681,2116346]⟩,
⟨45067,90568939410,14514754896,0,0,0,0,[93561094,93561094,93561094,93561094,93561094,95625648,95625648,72983684,103928017,103928017,75251496,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64826954,110856150,112913132,160460223,179897305],[4242625,4242625,4242625,4242625,4242625,4145986,4145986,5497877,3795014,3795014,5322455,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6212101,3554053,3482531,2396844,2116346]⟩]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 99989054835192524 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 ![5000000000000,1490000000000,0,0] 99989054835192524 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 99989054835192524 ≤ 102356908564281282 := by decide +kernel
end p_31_15_15_0_0_v

namespace p_31_15_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136698945402,0,0,0],
![0,0,0,146751476],
![77695305835,22931174423,0,0],
![0,0,0,0],
![0,0,0,0],
![1116682374505,18247405876,5793767687,609659018],
![1434888893,57439715861,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631646,260445007991,0,274206099],
![5635389865472,178307016470,75060326319,1272833013],
![0,0,0,0],
![43085276824602,863568955929,34507258101,0],
![21977353700644,0,28929668502,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750785836369,91081879006,17616970791,618559898]
  | some i => match i.val with
    | 1 => ![440665755581,126528812748,17646991783,407046737]
    | 3 => ![440665755581,126528812748,17646991783,407046737]
    | 4 => ![440665755581,126528812748,17646991783,407046737]
    | 5 => ![757384844359,91081879006,17616970791,614148254]
    | 7 => ![933324055432,93769687885,18558357772,535514949]
    | 9 => ![729975312878,92731498567,17641224467,635016613]
    | 10 => ![829017069469,96865398720,19472700987,566257590]
    | 12 => ![688213958733,89777329696,19321428732,668376168]
    | 13 => ![1039102271746,91537709348,17616970791,561861442]
    | 15 => ![840821026795,91537709348,17616970791,561861442]
    | 16 => ![664703625284,91081879006,17616970791,688922985]
    | 17 => ![835597529756,91537709348,17641754150,561861442]
    | 18 => ![681872505889,89732078911,20485586454,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,64916922,64916922,51418412,73219290,73219290,87865806,80448155,158106798,158106798,158106798,158106798,80448155,80448155,80448155,80448155,64411046,119449474,116068829,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,119449474,116068829,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,95539978,95539978,72923522,103842346,103842346,101840245,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,68872021,119449474,116068829,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,4149607,4149607,5502666,3798636,3798636,3883272,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5836211,3284213,3378869,2396885,2116346]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,114340515,114340515,86126241,122642883,122642883,110419630,87556723,164464656,164464656,164464656,164464656,87556723,87556723,87556723,87556723,71610764,120591420,117178455,160989006,179897305],[3403943,3403943,3403943,3403943,3403943,3432900,3432900,4625695,3194799,3194799,3569231,4545898,2330157,2330157,2330157,2330157,4545898,4545898,4545898,4545898,5607170,3252239,3347800,2388038,2116346]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828,90079828,90079828,90079828,90079828,92611081,92611081,70866698,100913450,100913450,100503681,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,68445357,119449474,116068829,160375047,179897305],[4418459,4418459,4418459,4418459,4418459,4290609,4290609,5666402,3922451,3922451,3939774,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5874939,3284213,3378869,2398263,2116346]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103194455,103194455,78298896,111496824,111496824,105333268,90748502,170460023,170460023,170460023,170460023,90748502,90748502,90748502,90748502,69987077,121668258,118224817,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3826025,3826025,5111651,3531776,3531776,3746087,4384686,2230331,2230331,2230331,2230331,4384686,4384686,4384686,4384686,5736426,3222088,3318503,2393283,2116346]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367,84926367,84926367,84926367,84926367,88148495,88148496,67732837,96450864,96450864,98467237,90154611,169620376,169620376,169620376,169620376,90154611,90154611,90154611,90154611,67795276,119513075,118078274,160248958,179897305],[4697058,4697058,4697058,4697058,4697058,4516009,4516009,5939614,4111101,4111101,4025861,4414682,2244298,2244298,2244298,2244298,4414682,4414682,4414682,4414682,5933947,3282432,3322606,2400362,2116346]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474,128226474,128226474,128226474,128226474,103897647,103897647,94063983,118977329,118977329,115577729,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,73257353,119449474,116068829,161308376,179897305],[3038462,3038462,3038462,3038462,3038462,3796298,3796298,4217225,3297433,3297433,3392620,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5476091,3284213,3378869,2382720,2116346]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322,103758322,103758322,103758322,103758322,103897647,103897647,79184701,112758201,112758201,105908882,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70170826,119449474,116068829,160709717,179897305],[3802188,3802188,3802188,3802188,3802188,3796298,3796298,5050375,3487918,3487918,3726072,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5721798,3284213,3378869,2392689,2116346]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184,82025184,82025184,82025184,82025184,85636245,85636245,65968603,93938614,93938614,97320804,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,67429307,119449474,116068829,160177976,179897305],[4869609,4869609,4869609,4869609,4869609,4654838,4654838,6099753,4223557,4223557,4074325,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5967165,3284213,3378869,2401545,2116346]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103897647,103897647,78792714,112200015,112200015,105654161,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70089513,119449474,116068829,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3796298,3796298,5077491,3507326,3507326,3734929,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5728271,3284213,3378869,2392952,2116346]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844,84143844,84143844,84143844,84143844,87470877,87470877,67256978,95773246,95773246,98158015,89871493,177483263,177483263,177483263,177483263,89871493,89871493,89871493,89871493,67696565,119449474,119449475,160229813,179897305],[4743600,4743600,4743600,4743600,4743600,4550234,4550234,5982808,4139746,4139746,4038933,4428982,2145503,2145503,2145503,2145503,4428982,4428982,4428982,4428982,5942907,3284213,3284213,2400681,2116346]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855,92647855,92647855,92647855,92647855,94834838,94834838,72428336,103137207,103137207,101518464,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,68769300,119449474,116068829,160437879,179897305],[4288752,4288752,4288752,4288752,4288752,4179416,4179416,5542086,3828445,3828445,3896875,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5845535,3284213,3378869,2397216,2116346]⟩]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 102214091995065234 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 ![5000000000000,1490000000000,0,0] 102214091995065234 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 102214091995065234 ≤ 104579182662776151 := by decide +kernel
end p_31_15_7_0_0_v

namespace p_31_16_0_0_0_v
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
![1194784120213,93526478735,11489021682,0],
![3639760952,8716539,0,556226282],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,223015882089,0,1574174106],
![4480587730519,167357666100,72786985221,0],
![0,0,0,144268748],
![42336613645762,691006727159,27992530080,0],
![21288879195871,203312697722,27098611553,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627560441,119627098670,18407587822,473493131]
  | some i => match i.val with
    | 1 => ![440665661628,127941038018,17328277830,406539117]
    | 3 => ![415912303650,127941038018,17328277830,431079839]
    | 4 => ![415912303650,127941038018,17328277830,431079839]
    | 5 => ![1398256372085,104784706007,17298257364,503792233]
    | 7 => ![1406162993183,104784706007,17298257364,503792233]
    | 9 => ![1296463262385,104784706007,17604201492,521414559]
    | 10 => ![1530204735826,105212721302,17625366345,495383074]
    | 12 => ![1367198116462,105074347755,18745696133,494196580]
    | 13 => ![1822496010335,104784706007,17298257364,503792233]
    | 15 => ![1461830944797,104784706007,17298257364,503792233]
    | 16 => ![1565605369557,107473055918,19501072656,442132704]
    | 17 => ![1578272103453,104784706007,17298257364,503792233]
    | 18 => ![1730010535775,106912527321,22470286672,440166491]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87575074,87575074,97239891,87575074,87575074,121449995,91930650,168321974,168321974,168321974,168321974,91930650,91930650,91930650,91930650,67388104,123213799,119726616,154422962,174072210],[5498297,5498297,5498297,5498297,5498297,4544971,4544971,4077746,4544971,4544971,3228199,4324977,2265920,2265920,2265920,2265920,4324977,4324977,4324977,4324977,5970905,3178814,3276453,2497384,2186703]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,120242924,91016966,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213799,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999002,70999001,70999002,70999002,70999002,85902150,85902150,95382342,85902150,85902150,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204920,115173299,115173299,145130205,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74947391,123213798,119726616,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,2661771,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343492,3178814,3276453,2472967,2186703]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,115173299,115173299,126204921,115173299,115173299,145515745,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75070465,123213798,119726616,155913024,174072210],[3498899,3498899,3498899,3498899,3498899,3403943,3403943,3095064,3403943,3403943,2653305,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5334978,3178814,3276453,2472570,2186703]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363,103670363,103670363,103670363,103670363,113514862,113514862,126042404,113514862,113514862,140166429,104603362,194261762,194261762,194261762,194261762,104603362,104603362,104603362,104603362,73362836,123213799,120087237,155581814,174072210],[3805906,3805906,3805906,3805906,3805906,3461608,3461608,3099615,3461608,3461608,2770778,3771466,1942849,1942849,1942849,1942849,3771466,3771466,3771466,3771466,5467694,3178814,3266356,2478086,2186703]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,128397215,118593941,118593941,151564432,104583712,196447783,196447783,196447783,196447783,104583712,104583712,104583712,104583712,77001350,123578294,120080795,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3033681,3308167,3308167,2544988,3772149,1916446,1916446,1916446,1916446,3772149,3772149,3772149,3772149,5201409,3168608,3266536,2466333,2186703]⟩,
⟨51784,105026300271,12451810798,0,0,0,0,[109326599,109326599,109326599,109326599,109326599,117488077,117488077,131350433,117488077,117488077,143615690,108708804,199042219,199042219,199042219,199042219,108708804,108708804,108708804,108708804,74463922,123501734,121433125,155795379,174072210],[3607236,3607236,3607236,3607236,3607236,3339131,3339131,2964380,3339131,3339131,2695031,3628717,1885110,1885110,1885110,1885110,3628717,3628717,3628717,3628717,5380041,3170752,3228672,2474529,2186703]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,165817517,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,81551274,123213798,119726616,157170034,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2307628,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4897795,3178814,3276453,2451637,2186703]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204921,115173299,115173299,148230307,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75937018,123213798,119726616,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,2600512,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5275034,3178814,3276453,2469771,2186703]⟩,
⟨48940,107423929380,11857616142,0,0,0,0,[125192038,125192038,125192038,125192038,125192038,131704243,131704243,142279036,131704243,131704243,153290682,111424753,209297847,209297847,209297847,209297847,111424753,111424753,111424753,111424753,77552410,125886315,122323495,156394419,174072210],[3123424,3123424,3123424,3123424,3123424,2956610,2956610,2724384,2956610,2956610,2516240,3534282,1785734,1785734,1785734,1785734,3534282,3534282,3534282,3534282,5163289,3103985,3203742,2464553,2186703]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,153908354,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77749586,123213798,119726616,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2505954,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5149650,3178814,3276453,2463916,2186703]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550,138338550,138338550,138338550,138338550,130910346,130910346,158576363,130910346,130910346,161307630,122100584,223562123,223562123,223562123,223562123,122100584,122100584,122100584,122100584,80111611,125329088,125823355,156890798,174072210],[2810919,2810919,2810919,2810919,2810919,2974044,2974044,2428217,2974044,2974044,2382732,3209983,1668266,1668266,1668266,1668266,3209983,3209983,3209983,3209983,4986256,3119587,3105748,2456287,2186703]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,124136475,124136476,134103638,124136476,124136475,147830282,107395870,201730079,201730079,201730079,201730079,107395870,107395870,107395870,107395870,75809321,124527056,121002705,156056331,174072210],[3374136,3374136,3374136,3374136,3374136,3152980,3152980,2903919,3152980,3152980,2607174,3674369,1852646,1852646,1852646,1852646,3674369,3674369,3674369,3674369,5283867,3142044,3240723,2470183,2186703]⟩]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 112826548099693446 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 ![5000000000000,1490000000000,0,0] 112826548099693446 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 112826548099693446 ≤ 115312541731879981 := by decide +kernel
end p_31_16_0_0_0_v

namespace p_31_17_0_0_0_v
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
![1270690248259,93442394192,11489021682,0],
![3662008855,8716539,0,559010988],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,218788850416,0,1568997854],
![4480587730519,171584697772,72786985221,0],
![0,0,0,149445001],
![42336613645762,690431046124,27992530080,0],
![21288856947967,203888378756,27098611553,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406851907890,100557674335,17573027916,501004191]
  | some i => match i.val with
    | 1 => ![440665989387,127941038018,17328277830,406539197]
    | 3 => ![440665989387,127941038018,17328277830,406539197]
    | 4 => ![440665989387,127941038018,17328277830,406539197]
    | 5 => ![1398256372085,100557674335,17298257364,503411459]
    | 7 => ![1413894073513,100617224600,18073927497,499032092]
    | 9 => ![1372369408348,100557674335,17298257364,512323440]
    | 10 => ![1530204735826,101505023248,18445911974,469633674]
    | 12 => ![1401308661021,100798316374,19095870746,502556670]
    | 13 => ![1822496010335,100557674335,17298257364,501007526]
    | 15 => ![1461830944797,100557674335,17298257364,501007526]
    | 16 => ![1603757332139,102785022275,19123274216,449921377]
    | 17 => ![1578272103453,100557674335,17298257364,501007526]
    | 18 => ![1750384194604,103305403314,22679438199,429493499]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,80772199,80772199,89686247,80772199,80772199,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213799,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115264388,115264388,126204920,115264388,115264388,145130205,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74947391,123213799,119726616,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3401393,3401393,3095064,3401393,3401393,2661771,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343492,3178814,3276453,2472967,2186703]⟩,
⟨49888,100571182145,12908905169,0,0,0,0,[113060591,113060591,113060591,113060591,113060591,116321209,116321209,129158460,116321209,116321209,145892737,106292262,199657087,199657087,199657087,199657087,106292262,106292262,106292262,106292262,75190810,123272998,120640910,155936366,174072210],[3477403,3477403,3477403,3477403,3477403,3371803,3371803,3012516,3371803,3371803,2645026,3712742,1877684,1877684,1877684,1877684,3712742,3712742,3712742,3712742,5326653,3177156,3250853,2472181,2186703]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122,109740122,109740122,109740122,109740122,113514862,113514862,126042404,113514862,113514862,143867863,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74544422,123213799,119726616,155810993,174072210],[3592858,3592858,3592858,3592858,3592858,3461608,3461608,3099615,3461608,3461608,2689493,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5373633,3178814,3276453,2474269,2186703]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,123416378,123416378,134383905,123416378,123416378,151564432,107533987,201989516,201989516,201989516,201989516,107533987,107533987,107533987,107533987,77001350,124155568,121047984,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3173142,3173142,2897764,3173142,3173142,2544988,3669566,1849512,1849512,1849512,1849512,3669566,3669566,3669566,3669566,5201409,3152445,3239456,2466333,2186703]⟩,
⟨51784,100752192454,13405455302,0,0,0,0,[112054214,112054214,112054214,112054214,112054214,115470654,115470654,128214037,115470654,115470654,145279032,109967858,201347505,201347505,201347505,201347505,109967858,109967858,109967858,109967858,74994901,123453023,121845881,155898367,174072210],[3512396,3512396,3512396,3512396,3512396,3395618,3395618,3038810,3395618,3395618,2658503,3584939,1857266,1857266,1857266,1857266,3584939,3584939,3584939,3584939,5340205,3172116,3217115,2472814,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115845292,115845292,126204920,115845292,115845292,165817517,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,81551274,123213798,119726616,157170034,174072210],[3095064,3095064,3095064,3095064,3095064,3385128,3385128,3095064,3385128,3385128,2307628,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4897795,3178814,3276453,2451637,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115845292,115845292,126204921,115845292,115845292,148230307,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75937018,123213799,119726616,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3385128,3385128,3095064,3385128,3385128,2600512,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5275034,3178814,3276453,2469771,2186703]⟩,
⟨48940,102738004640,12832340112,0,0,0,0,[128242810,128242810,128242810,128242810,128242810,129152700,129152700,139522624,129152700,129152700,155151091,110066378,206746303,206746303,206746303,206746303,110066378,110066378,110066378,110066378,78146297,125428028,121878179,156509608,174072210],[3038005,3038005,3038005,3038005,3038005,3012643,3012643,2784916,3012643,3012643,2485259,3581514,1806747,1806747,1806747,1806747,3581514,3581514,3581514,3581514,5122207,3116817,3216211,2462635,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115845292,115845292,126204920,115845292,115845292,153908354,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77749586,123213798,119726616,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3385128,3385128,3095064,3385128,3385128,2505954,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5149650,3178814,3276453,2463916,2186703]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,134193185,134193185,154409122,134193185,134193185,162301109,122852590,224939022,224939022,224939022,224939022,122852590,122852590,122852590,122852590,80428753,125945345,126069885,156952311,174072210],[2775142,2775142,2775142,2775142,2775142,2901952,2901952,2497615,2901952,2901952,2366187,3188928,1656927,1656927,1656927,1656927,3188928,3188928,3188928,3188928,4964558,3102332,3098845,2455262,2186703]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485,112497485,112497485,112497485,112497485,115845291,115845291,128035096,115845291,115845292,145549346,104405257,196112578,196112578,196112578,196112578,104405257,104405257,104405257,104405257,75081191,123213798,120022292,155915104,174072210],[3496983,3496983,3496983,3496983,3496983,3385128,3385128,3043820,3385128,3385128,2652567,3778354,1920495,1920495,1920495,1920495,3778354,3778354,3778354,3778354,5334236,3178814,3268174,2472535,2186703]⟩]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 110804410515934361 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 ![5000000000000,1490000000000,0,0] 110804410515934361 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 110804410515934361 ≤ 113218557215421363 := by decide +kernel
end p_31_17_0_0_0_v

namespace p_31_17_17_0_0_v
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
![1270690248259,93559564497,3513780418,549410800],
![3615292668,8715548,7975241265,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,219576772027,72786985221,432561836],
![4480587730519,170796776161,0,1143103549],
![0,0,0,142777471],
![40248199498351,894319424880,45066966869,0],
![20479168520518,2627759961,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1313103926770,100557674335,17298257389,547676859]
  | some i => match i.val with
    | 1 => ![440666000435,127941038018,17328277830,406539099]
    | 3 => ![440666000435,127941038018,17328277830,406539099]
    | 4 => ![440666000435,127941038018,17328277830,406539099]
    | 5 => ![1398256434211,100557674335,17298257389,518061909]
    | 7 => ![1446904411203,100655100415,18042407943,501658690]
    | 9 => ![1414756603858,100557674335,17298257389,512323440]
    | 10 => ![1530204797951,101359525875,18478111800,478332732]
    | 12 => ![1400567650460,100717365036,18653105435,517258204]
    | 13 => ![1578271834369,100557674335,17298257389,510607715]
    | 15 => ![1461831006922,100557674335,17298257389,510607715]
    | 16 => ![1625061838709,102527591500,18912306176,465426303]
    | 17 => ![1578271834369,100557674335,17298257389,510607715]
    | 18 => ![1750384256728,103305403314,22244280326,431272772]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,123213798,119726616,148042798,167105505],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,123213798,119726616,148042798,167105505],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,148042798,167105505],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,112399742,112399742,124804219,112399742,112399742,143063266,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74287575,123213798,119726616,149455748,167105505],[3520882,3520882,3520882,3520882,3520882,3500381,3500381,3134283,3500381,3500381,2707162,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5394079,3178814,3276453,2580105,2286179]⟩,
⟨49888,100609040920,12900703136,0,0,0,0,[115700233,115700233,115700233,115700233,115700233,115687498,115687498,128454812,115687498,115687498,145435493,106178934,199444213,199444213,199444213,199444213,106178934,106178934,106178934,106178934,75044847,123310651,120603757,149602628,167105505],[3389190,3389190,3389190,3389190,3389190,3389546,3389546,3032069,3389546,3389546,2655067,3716682,1880255,1880255,1880255,1880255,3716682,3716682,3716682,3716682,5336750,3176102,3251894,2577659,2286179]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570,113129570,113129570,113129570,113129570,113514862,113514862,126042404,113514862,113514862,143867863,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74544422,123213798,119726616,149505566,167105505],[3475005,3475005,3475005,3475005,3475005,3461608,3461608,3099615,3461608,3461608,2689493,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5373633,3178814,3276453,2579275,2286179]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,121317173,121317173,134618834,121317173,121317173,149497494,107649762,202206984,202206984,202206984,202206984,107649762,107649762,107649762,107649762,76341534,124010928,121085939,149854132,167105505],[3202684,3202684,3202684,3202684,3202684,3231918,3231918,2892605,3231918,3231918,2579409,3665541,1846885,1846885,1846885,1846885,3665541,3665541,3665541,3665541,5247052,3156495,3238393,2573470,2286179]⟩,
⟨51784,100671277533,13423509144,0,0,0,0,[111994953,111994953,111994953,111994953,111994953,112555923,112555923,124977635,112555923,112555923,143175956,108375951,198432774,198432774,198432774,198432774,108375951,108375951,108375951,108375951,74323549,123372549,121324006,149462726,167105505],[3514456,3514456,3514456,3514456,3514456,3494951,3494951,3129428,3494951,3494951,2704687,3640291,1892471,1892471,1892471,1892471,3640291,3640291,3640291,3640291,5391215,3174369,3231727,2579988,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113848898,113848898,126204920,113848898,113848898,151841415,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77089770,123213798,119726616,149999258,167105505],[3095064,3095064,3095064,3095064,3095064,3449994,3449994,3095064,3449994,3449994,2540375,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5195292,3178814,3276453,2571053,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113848898,113848898,126204920,113848898,113848898,146163368,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75277202,123213798,119726616,149647695,167105505],[3355769,3355769,3355769,3355769,3355769,3449994,3449994,3095064,3449994,3449994,2639083,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5320677,3178814,3276453,2576908,2286179]⟩,
⟨48940,102480689670,12885864461,0,0,0,0,[129946410,129946410,129946410,129946410,129946410,127727878,127727878,137983401,127727878,127727878,154123034,109307839,202924354,202924354,205321482,205321482,109307839,109307839,109307839,109307839,77818117,125172114,121629507,150140528,167105505],[2995213,2995213,2995213,2995213,2995213,3052422,3052422,2818718,3052422,3052422,2502379,3607889,1838221,1838221,1818480,1818480,3607889,3607889,3607889,3607889,5144909,3123982,3223173,2568701,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113848898,113848898,126204920,113848898,113848898,151841415,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77089770,123213798,119726616,149999258,167105505],[3095064,3095064,3095064,3095064,3095064,3449994,3449994,3095064,3449994,3449994,2540375,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5195292,3178814,3276453,2571053,2286179]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,133646799,133646799,151228333,133646799,133646799,160234170,121288036,222074376,222074376,222074376,222074376,121288036,121288036,121288036,121288036,79768937,125945345,125556977,150518907,167105505],[2775142,2775142,2775142,2775142,2775142,2913951,2913951,2550585,2913951,2913951,2400609,3232734,1680518,1680518,1680518,1680518,3232734,3232734,3232734,3232734,5009961,3102332,3113206,2562400,2286179]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021,105001021,105001021,105001021,105001021,106644891,106644891,118414260,106644891,106644891,138910946,103503336,192521743,192521743,192521743,192521743,103503336,103503336,103503336,103503336,72962056,123213798,119726616,149198652,167105505],[3757639,3757639,3757639,3757639,3757639,3700481,3700481,3313198,3700481,3700481,2798348,3812967,1963866,1963866,1963866,1963866,3812967,3812967,3812967,3812967,5499599,3178814,3276453,2584386,2286179]⟩]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 108374580124507257 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 ![5000000000000,1490000000000,0,0] 108374580124507257 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 108374580124507257 ≤ 110782079432183906 := by decide +kernel
end p_31_17_17_0_0_v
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

namespace p_31_19_0_0_0_v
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
![1127273181316,93578374852,4439197228,0],
![3266944451,8716541,7601949081,545535970],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,222433181416,0,466450296],
![4480587730519,167940366771,72786985221,1103877099],
![0,0,0,148115460],
![42336613645762,691539835597,51245516602,0],
![21289252012371,202779589283,3845625029,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206067731,101904619421,17317647942,537251348]
  | some i => match i.val with
    | 1 => ![440665989387,130387508713,16776153206,407709847]
    | 3 => ![440665989387,130387508713,16776153206,407709847]
    | 4 => ![440665989387,130387508713,16776153206,407709847]
    | 5 => ![1072235771528,96557652349,16746132739,524989126]
    | 7 => ![1123253596421,97939499132,17878248587,500723182]
    | 9 => ![1015723568190,96568117948,16832415582,556445324]
    | 10 => ![1173517007313,99529247241,18883168283,477710805]
    | 12 => ![1012941972963,96557652349,20213801506,557993848]
    | 13 => ![1378508371288,96557652349,16746132739,514482544]
    | 15 => ![1109179153893,96557652349,16746132739,514482544]
    | 16 => ![1127796742637,97248105150,17311968880,498646652]
    | 17 => ![1198454550886,96557652349,16746132739,514482544]
    | 18 => ![1178227126150,97776234442,21512947827,475557624]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213799,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,113095931,113095931,122176627,113095931,113095931,139630090,103503336,193518430,193518430,193518430,193518430,103503337,103503337,103503337,103503337,73191624,123213798,119726616,155548606,174072210],[3831998,3831998,3831998,3831998,3831998,3476175,3476175,3207854,3476175,3476175,2782556,3812967,1951827,1951827,1951827,1951827,3812967,3812967,3812967,3812967,5481324,3178814,3276453,2478639,2186703]⟩,
⟨49888,97894661246,13488768438,0,0,0,0,[107956497,107956497,107956497,107956497,107956497,120744146,120744146,130438931,120744146,120744146,142117879,107575048,196966348,196966348,196966348,196966348,107575048,107575048,107575048,107575048,73985785,124587507,121061445,155702640,174072210],[3654875,3654875,3654875,3654875,3654875,3247963,3247963,2984397,3247963,3247963,2727923,3668139,1910183,1910183,1910183,1910183,3668139,3668139,3668139,3668139,5418104,3140351,3239079,2476073,2186703]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749,97621749,97621749,97621749,97621749,113514862,113514862,122629194,113514862,113514862,136874373,103606016,189699182,189699182,189699182,189699182,103606016,103606016,103606016,103606016,72311933,123224202,119799731,155377982,174072210],[4061603,4061603,4061603,4061603,4061603,3461608,3461608,3195183,3461608,3461608,2843072,3808627,1997957,1997957,1997957,1997957,3808627,3808627,3808627,3808627,5551353,3178523,3274406,2481480,2186703]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,124178987,124178987,137574121,124178987,124178987,144568900,109430329,200363306,200363306,200363306,200363306,109430329,109430329,109430329,109430329,74768209,125773819,122214182,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3151789,3151789,2827706,3151789,3151789,2674098,3603630,1869154,1869154,1869154,1869154,3603630,3603630,3603630,3603630,5355886,3107135,3206803,2473546,2186703]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388,97354388,97354388,97354388,97354388,113095931,113095931,125833654,113095931,113095931,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,72268631,123213798,123814400,155369583,174072210],[4072906,4072906,4072906,4072906,4072906,3476175,3476175,3105460,3476175,3476175,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5554800,3178814,3161997,2481620,2186703]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,154564950,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77959187,123213799,119726616,156473317,174072210],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,2495020,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135150,3178814,3276453,2463239,2186703]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,113095932,113095931,122176627,113095931,113095931,141431582,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73766703,123213798,119726616,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3476175,3476175,3207854,3476175,3476175,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3178814,3276453,2476781,2186703]⟩,
⟨48940,97203578286,13983561766,0,0,0,0,[108393164,108393164,108393164,108393164,108393164,116917434,116917434,126304965,116917434,116917434,142339429,105537805,197273402,197273402,197273402,197273402,105537805,105537805,105537805,105537805,74056509,123900185,120393576,155716358,174072210],[3639692,3639692,3639692,3639692,3639692,3355109,3355109,3092263,3355109,3355109,2723058,3738975,1906474,1906474,1906474,1906474,3738975,3738975,3738975,3738975,5412473,3159596,3257779,2475845,2186703]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,145784934,103503336,194418429,194418429,194418429,194418429,103503337,103503336,103503336,103503336,75156396,123213798,119726616,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3178814,3276453,2472292,2186703]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040,113240040,113240040,113240040,113240040,124497299,124497299,138236865,124497299,124497299,144798572,109604178,200681618,200681618,200681618,200681618,109604178,109604178,109604178,109604178,74841526,124425204,125345723,155868619,174072210],[3471164,3471164,3471164,3471164,3471164,3142877,3142877,2813152,3142877,3142877,2669054,3597585,1865309,1865309,1865309,1865309,3597585,3597585,3597585,3597585,5350815,3144895,3119121,2473309,2186703]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,115845291,115845292,126171847,115845292,115845292,138555856,104878802,192029611,192029611,192029611,192029611,104878802,104878802,104878802,104878802,72848703,123878052,120372070,155482093,174072210],[3921503,3921503,3921503,3921503,3921503,3385128,3385128,3095990,3385128,3385128,2806146,3761889,1969810,1969810,1969810,1969810,3761889,3761889,3761889,3761889,5508622,3160215,3258381,2479746,2186703]⟩]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 108358475915380457 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 ![5000000000000,1490000000000,0,0] 108358475915380457 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 108358475915380457 ≤ 110773193583306558 := by decide +kernel
end p_31_19_0_0_0_v

namespace p_31_19_16_0_0_v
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
![1127273181316,93578374852,3394826569,545535970],
![3266933405,8716541,8646319738,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,390373548187,72786985221,1570327394],
![4480587730519,0,0,0],
![40248199498351,0,0,148115460],
![0,707378614997,45066966869,0],
![20479516879781,189568568854,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206083715,101904619421,17317647942,537251348]
  | some i => match i.val with
    | 1 => ![440666000433,130387508713,16776153206,407709847]
    | 3 => ![440666000433,130387508713,16776153206,407709847]
    | 4 => ![440666000433,130387508713,16776153206,407709847]
    | 5 => ![1072235787511,96557652349,16746132764,524989126]
    | 7 => ![1123253607467,97939499132,17878248587,500723182]
    | 9 => ![1015723584173,96568117948,16832415582,556445324]
    | 10 => ![1173517018359,99529247241,18883168283,477710805]
    | 12 => ![1012941984010,96557652349,17507269460,557993848]
    | 13 => ![1378508387271,96557652349,16746132764,514482545]
    | 15 => ![1109179169876,96557652349,16746132764,514482545]
    | 16 => ![1127796758620,97248105150,17311968905,498646653]
    | 17 => ![1198454566870,96557652349,16746132764,514482545]
    | 18 => ![1178227137196,97776234442,21512931686,475557625]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213798,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213799,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,113095932,113095932,122176627,113095932,113095932,139630090,103503337,193518430,193518430,193518430,193518430,103503337,103503337,103503337,103503337,73191624,123213799,119726616,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,3476175,3476175,3207854,3476175,3476175,2782556,3812967,1951827,1951827,1951827,1951827,3812967,3812967,3812967,3812967,5481324,3178814,3276453,2583645,2286179]⟩,
⟨49888,97894661246,13488768438,0,0,0,0,[107956497,107956497,107956497,107956497,107956497,120744146,120744146,130438931,120744146,120744146,142117879,107575048,196966348,196966348,196966348,196966348,107575048,107575048,107575048,107575048,73985785,124587507,121061445,149397213,167105505],[3654875,3654875,3654875,3654875,3654875,3247963,3247963,2984397,3247963,3247963,2727923,3668139,1910183,1910183,1910183,1910183,3668139,3668139,3668139,3668139,5418104,3140351,3239079,2581079,2286179]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749,97621749,97621749,97621749,97621749,113514862,113514862,122629194,113514862,113514862,136874373,103606016,189699182,189699182,189699182,189699182,103606016,103606016,103606016,103606016,72311933,123224202,119799731,149072555,167105505],[4061603,4061603,4061603,4061603,4061603,3461608,3461608,3195183,3461608,3461608,2843072,3808627,1997957,1997957,1997957,1997957,3808627,3808627,3808627,3808627,5551353,3178523,3274406,2586486,2286179]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,124178987,124178987,137574121,124178987,124178987,144568900,109430329,200363306,200363306,200363306,200363306,109430329,109430329,109430329,109430329,74768209,125773819,122214182,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3151789,3151789,2827706,3151789,3151789,2674098,3603630,1869154,1869154,1869154,1869154,3603630,3603630,3603630,3603630,5355886,3107135,3206803,2578552,2286179]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388,97354388,97354388,97354388,97354388,113095932,113095932,125833654,113095932,113095932,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,72268631,123213798,120623779,149064156,167105505],[4072906,4072906,4072906,4072906,4072906,3476175,3476175,3105460,3476175,3476175,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5554800,3178814,3251333,2586626,2286179]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,146945236,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77959187,123213799,119726616,150167890,167105505],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,2621913,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135150,3178814,3276453,2568245,2286179]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,113095931,113095932,122176627,113095932,113095932,141431582,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73766703,123213798,119726616,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3476175,3476175,3207854,3476175,3476175,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3178814,3276453,2581787,2286179]⟩,
⟨48940,97203578286,13983561766,0,0,0,0,[108393164,108393164,108393164,108393164,108393164,116917434,116917434,126304965,116917434,116917434,142339429,105537805,197273402,197273402,197273402,197273402,105537805,105537805,105537805,105537805,74056509,123900185,120393576,149410931,167105505],[3639692,3639692,3639692,3639692,3639692,3355109,3355109,3092263,3355109,3355109,2723058,3738975,1906474,1906474,1906474,1906474,3738975,3738975,3738975,3738975,5412473,3159596,3257779,2580851,2286179]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095932,145784934,103503336,194418429,194418429,194418429,194418429,103503337,103503336,103503336,103503336,75156396,123213798,119726616,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3178814,3276453,2577298,2286179]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040,113240040,113240040,113240040,113240040,124497299,124497299,138236865,124497299,124497299,144798572,109604178,200681618,200681618,200681618,200681618,109604178,109604178,109604178,109604178,74841526,124425204,125345723,149563192,167105505],[3471164,3471164,3471164,3471164,3471164,3142877,3142877,2813152,3142877,3142877,2669054,3597585,1865309,1865309,1865309,1865309,3597585,3597585,3597585,3597585,5350815,3144895,3119121,2578315,2286179]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,115845291,115845292,126171847,115845292,115845292,138555856,104878802,192029611,192029611,192029611,192029611,104878802,104878802,104878802,104878802,72848703,123878052,120372070,149176666,167105505],[3921503,3921503,3921503,3921503,3921503,3385128,3385128,3095990,3385128,3385128,2806146,3761889,1969810,1969810,1969810,1969810,3761889,3761889,3761889,3761889,5508622,3160215,3258381,2584752,2286179]⟩]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 106295810184363737 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 ![5000000000000,1490000000000,0,0] 106295810184363737 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 106295810184363737 ≤ 108732482295782972 := by decide +kernel
end p_31_19_16_0_0_v

namespace p_31_19_17_0_0_v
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
![1247134379990,93578374852,12041146307,545535970],
![3299244401,8716540,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973598,390373548187,72786985221,1572919797],
![4480587730519,0,0,0],
![40248199498351,0,0,145523056],
![0,707219421321,45066966869,0],
![20479484568785,189727762530,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033932129810,95446702525,16746132764,547676859]
  | some i => match i.val with
    | 1 => ![440666000433,130387508713,16776153206,407709847]
    | 3 => ![440666000433,130387508713,16776153206,407709847]
    | 4 => ![440666000433,130387508713,16776153206,407709847]
    | 5 => ![1119084637250,95446702525,16746132764,518061909]
    | 7 => ![1210330778954,96917403108,17951394249,489728031]
    | 9 => ![1135584806897,96568117948,16832415582,512746756]
    | 10 => ![1173517018359,99854837055,18811112444,500038057]
    | 12 => ![1045540648452,95446702525,17580616455,543639675]
    | 13 => ![1378508387271,95446702525,16746132764,514482545]
    | 15 => ![1109179169876,95446702525,16746132764,521506827]
    | 16 => ![1157016347252,95784084599,17022621943,506744455]
    | 17 => ![1198454566870,95446702525,16770915573,514482545]
    | 18 => ![1207367846084,95898113415,18741738862,490561416]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213799,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213799,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,141914604,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,73920895,123213798,119726616,149384627,167105505],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,2732387,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5423269,3178814,3276453,2581289,2286179]⟩,
⟨49888,96873025009,13710104026,0,0,0,0,[116325562,116325562,116325562,116325562,116325562,118566410,118566410,130970203,118566410,118566410,146364063,107836862,202558429,202558429,202558429,202558429,107836862,107836862,107836862,107836862,75341268,124675837,121147276,149660121,167105505],[3371681,3371681,3371681,3371681,3371681,3308938,3308938,2972730,3308938,3308938,2634676,3659035,1842641,1842641,1842641,1842641,3659035,3659035,3659035,3659035,5316245,3137878,3236675,2576701,2286179]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,142719201,103726365,194837360,194837360,194837360,194837360,103726365,103726365,103726365,103726365,74177742,123289043,119799731,149434445,167105505],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,2714718,3803539,1935897,1935897,1935897,1935897,3803539,3803539,3803539,3803539,5402823,3176707,3274406,2580459,2286179]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,144568900,109430329,200363306,200363306,200363306,200363306,109430329,109430329,109430329,109430329,74768209,125686412,122129249,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,2674098,3603630,1869154,1869154,1869154,1869154,3603630,3603630,3603630,3603630,5355886,3109582,3209181,2578552,2286179]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,138328340,104706585,191714287,191714287,191714287,191714287,104706585,104706585,104706585,104706585,72776074,123213798,120710234,149162579,167105505],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,2811143,3767877,1973618,1973618,1973618,1973618,3767877,3767877,3767877,3767877,5514404,3178814,3248912,2584987,2286179]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095931,113095931,122176627,113095931,113095931,154564950,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77959187,123213798,119726616,150167890,167105505],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,2495020,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135150,3178814,3276453,2568245,2286179]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,141431582,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,73766703,123213798,119726616,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3178814,3276453,2581787,2286179]⟩,
⟨48940,95740216321,14287957176,0,0,0,0,[111201476,111201476,111201476,111201476,111201476,114963266,114963266,124193893,114963266,114963266,143764273,104497457,196285764,196285764,196285764,196285764,104497457,104497457,104497457,104497457,74511354,123549194,120052518,149499152,167105505],[3542046,3542046,3542046,3542046,3542046,3411246,3411246,3151372,3411246,3411246,2691768,3775148,1918403,1918403,1918403,1918403,3775148,3775148,3775148,3775148,5376265,3169423,3267328,2579382,2286179]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,145784934,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75156396,123213798,119726616,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3178814,3276453,2577298,2286179]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796,116040796,116040796,116040796,116040796,118366168,118366168,131429101,118366168,118366168,146219582,110679800,202651047,202651047,202651047,202651047,110679800,110679800,110679800,110679800,75295147,123662551,122079277,149651175,167105505],[3379654,3379654,3379654,3379654,3379654,3314545,3314545,2962652,3314545,3314545,2637848,3560185,1841522,1841522,1841522,1841522,3560185,3560185,3560185,3560185,5319436,3166249,3210580,2576850,2286179]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788,99371788,99371788,99371788,99371788,106644891,106644891,118414260,106644891,106644891,137762284,103503337,190929770,190929770,190929770,190929770,103503337,103503337,103503337,103503337,72595376,123213798,119726616,149127531,167105505],[3987623,3987623,3987623,3987623,3987623,3700481,3700481,3313198,3700481,3700481,2823574,3812967,1983094,1983094,1983094,1983094,3812967,3812967,3812967,3812967,5528789,3178814,3276453,2585570,2286179]⟩]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 105504590315513606 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 ![5000000000000,1490000000000,0,0] 105504590315513606 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 105504590315513606 ≤ 107912633428137888 := by decide +kernel
end p_31_19_17_0_0_v

namespace p_31_19_1_0_0_v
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
![1247134379990,14515056040,4439197228,0],
![3299043160,79072035352,7601949081,545535970],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,221087228569,0,444085430],
![4480587730519,169286319619,72786985221,1128834370],
![0,0,0,145523056],
![42336613645762,691380641922,51245516602,0],
![21289219913662,202938782959,3845625029,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033932113827,95446702525,16746132739,547676859]
  | some i => match i.val with
    | 1 => ![440665989387,130387508713,16776153206,407709847]
    | 3 => ![440665989387,130387508713,16776153206,407709847]
    | 4 => ![440665989387,130387508713,16776153206,407709847]
    | 5 => ![1119084621267,95446702525,16746132739,518062464]
    | 7 => ![1209121136528,96955543287,17982322108,490066808]
    | 9 => ![1135584790915,96568117948,16832415582,512746755]
    | 10 => ![1173517007313,99854837055,18811112444,500038057]
    | 12 => ![1045540637406,95446702525,17580616430,543639675]
    | 13 => ![1378508371288,95446702525,16746132739,514482544]
    | 15 => ![1109179153893,95446702525,16746132739,521506827]
    | 16 => ![1157016331268,95784084599,17022621918,506744454]
    | 17 => ![1198454550886,95446702525,16770915573,514482544]
    | 18 => ![1207368047325,95898113415,21192336769,490561415]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,123213798,119726616,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,141914604,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73920895,123213798,119726616,155690054,174072210],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,2732387,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5423269,3178814,3276453,2476283,2186703]⟩,
⟨49888,96911148031,13701844745,0,0,0,0,[116209287,116209287,116209287,116209287,116209287,118484647,118484647,131198250,118484647,118484647,146305069,107949244,202769526,202769526,202769526,202769526,107949244,107949244,107949244,107949244,75322436,124713753,121184118,155961896,174072210],[3374936,3374936,3374936,3374936,3374936,3311228,3311228,2967722,3311228,3311228,2635971,3655128,1840091,1840091,1840091,1840091,3655128,3655128,3655128,3655128,5317548,3136816,3235644,2471756,2186703]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,142719201,103726365,194837360,194837360,194837360,194837360,103726365,103726365,103726365,103726365,74177742,123289043,119799731,155739872,174072210],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,2714718,3803539,1935897,1935897,1935897,1935897,3803539,3803539,3803539,3803539,5402823,3176707,3274406,2475453,2186703]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,144568900,109430329,200363306,200363306,200363306,200363306,109430329,109430329,109430329,109430329,74768209,125686412,122129249,155854398,174072210],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,2674098,3603630,1869154,1869154,1869154,1869154,3603630,3603630,3603630,3603630,5355886,3109582,3209181,2473546,2186703]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,138328340,104706585,191714287,191714287,191714287,191714287,104706585,104706585,104706585,104706585,72776074,123213798,120710234,155468006,174072210],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,2811143,3767877,1973618,1973618,1973618,1973618,3767877,3767877,3767877,3767877,5514404,3178814,3248912,2479981,2186703]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,154564950,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77959187,123213798,119726616,156473317,174072210],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,2495020,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135150,3178814,3276453,2463239,2186703]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,141431582,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,73766703,123213798,119726616,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,3178814,3276453,2476781,2186703]⟩,
⟨48940,95740216321,14287957176,0,0,0,0,[111201476,111201476,111201476,111201476,111201476,114963266,114963266,124193893,114963266,114963266,143764273,104497457,196285764,196285764,196285764,196285764,104497457,104497457,104497457,104497457,74511354,123549194,120052518,155804579,174072210],[3542046,3542046,3542046,3542046,3542046,3411246,3411246,3151372,3411246,3411246,2691768,3775148,1918403,1918403,1918403,1918403,3775148,3775148,3775148,3775148,5376265,3169423,3267328,2474376,2186703]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,122176627,113095932,113095931,145784934,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75156396,123213799,119726616,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,3178814,3276453,2472292,2186703]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796,116040796,116040796,116040796,116040796,118366168,118366168,131429101,118366168,118366168,146219582,110679800,202651047,202651047,202651047,202651047,110679800,110679800,110679800,110679800,75295147,123662551,124967814,155956603,174072210],[3379654,3379654,3379654,3379654,3379654,3314545,3314545,2962652,3314545,3314545,2637848,3560185,1841522,1841522,1841522,1841522,3560185,3560185,3560185,3560185,5319436,3166249,3129703,2471844,2186703]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788,99371788,99371788,99371788,99371788,106644891,106644891,118414260,106644891,106644891,137762284,103503337,190929770,190929770,190929770,190929770,103503337,103503337,103503337,103503337,72595376,123213798,119726616,155432958,174072210],[3987623,3987623,3987623,3987623,3987623,3700481,3700481,3313198,3700481,3700481,2823574,3812967,1983094,1983094,1983094,1983094,3812967,3812967,3812967,3812967,5528789,3178814,3276453,2480565,2186703]⟩]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 107567256140946456 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 ![5000000000000,1490000000000,0,0] 107567256140946456 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 107567256140946456 ≤ 109953344999881871 := by decide +kernel
end p_31_19_1_0_0_v

namespace p_31_19_3_0_0_v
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
![1267184014697,93801542965,11849745594,535376751],
![3240621438,8715547,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1716997233517,390373548187,0,1718442853],
![4480587730519,0,72786985221,0],
![0,0,0,0],
![42336613645762,692461099196,51245516602,0],
![21289278335383,201858325684,3845625030,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![782007117765,92031968009,16937533453,562938621]
  | some i => match i.val with
    | 1 => ![440665989387,129539409907,16967553919,407046737]
    | 3 => ![440665989387,129539409907,16967553919,407046737]
    | 4 => ![440665989387,129539409907,16967553919,407046737]
    | 5 => ![757384709965,92080468081,16961902773,581930158]
    | 7 => ![935225060661,93699664255,18354725806,484969742]
    | 9 => ![778797702615,95954441003,16961786602,565232347]
    | 10 => ![829017132452,100409127925,18688443082,529341519]
    | 12 => ![700620573524,91984631433,17454611759,631028248]
    | 13 => ![1033328502173,92143807859,16937533453,524641764]
    | 15 => ![835597395360,92143807859,16937533453,524641764]
    | 16 => ![687618185117,91969957676,16937533453,644102423]
    | 17 => ![835597395360,94587548946,16962316285,524641764]
    | 18 => ![687618324489,91969957676,17425356699,644102423]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,89218632,89218632,99064832,89218632,89218632,126166336,95500648,174858522,174858522,174858522,174858522,95500648,95500648,95500648,95500648,67002779,123213798,119726616,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,3096145,4151270,2177205,2177205,2177205,2177205,4151270,4151270,4151270,4151270,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,126166336,95500648,174858522,174858522,174858522,174858522,95500648,95500648,95500648,95500648,67002779,123213798,119726616,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,3096145,4151270,2177205,2177205,2177205,2177205,4151270,4151270,4151270,4151270,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,129480356866,16958845386,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,126166336,95500648,174858522,174858522,174858522,174858522,95500648,95500648,95500648,95500648,67002779,123213798,119726616,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,3096145,4151270,2177205,2177205,2177205,2177205,4151270,4151270,4151270,4151270,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586318,120569943,108586317,108586318,140140775,103503337,194226208,194226208,194226208,194226208,103503337,103503337,103503337,103503337,71463753,123213798,119726616,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3252840,3632976,3632976,2771341,3812967,1943279,1943279,1943279,1943279,3812967,3812967,3812967,3812967,5618873,3178814,3276453,2484220,2186703]⟩,
⟨49888,93656733649,14406907560,0,0,0,0,[115407864,115407864,115407864,115407864,115407864,120605262,120605262,133915303,120605262,120605262,148812851,108600042,203991969,202924354,203991969,203991969,108600042,108600042,108600042,108600042,74232086,124933318,121397469,155750413,174072210],[3397376,3397376,3397376,3397376,3397376,3251852,3251852,2908055,3251852,3251852,2590811,3632499,1829429,1838221,1829429,1829429,3632499,3632499,3632499,3632499,5398496,3130668,3229670,2475278,2186703]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538,96104538,96104538,96104538,96104538,110033461,110033461,122176794,110033461,110033461,141184939,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,71797074,123213798,119726616,155278121,174072210],[4125741,4125741,4125741,4125741,4125741,3582658,3582658,3207850,3582658,3582658,2748411,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5592339,3178814,3276453,2483143,2186703]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,113427425,113427425,125945317,113427425,113427425,143633798,108722511,199067315,199067315,199067315,199067315,108722511,108722511,108722511,108722511,72578809,125305430,121759050,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3464648,3464648,3102333,3464648,3464648,2694633,3628241,1884807,1884807,1884807,1884807,3628241,3628241,3628241,3628241,5530108,3120249,3219546,2480618,2186703]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401,86457401,86457401,86457401,86457401,104750039,104750039,116310292,104750039,104750039,137372771,103983274,190389930,190389930,190389930,190389930,103983274,103983274,103983274,103983274,70580140,123228386,120336104,155042085,174072210],[4605999,4605999,4605999,4605999,4605999,3766366,3766366,3372108,3766366,3766366,2832127,3793027,1989614,1989614,1989614,1989614,3793027,3793027,3793027,3793027,5689214,3178406,3259388,2487074,2186703]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084,123573084,123573084,123573084,123573084,111121767,111121767,123573084,111121767,111121767,153596703,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75759205,123213798,119726616,156046611,174072210],[3168754,3168754,3168754,3168754,3168754,3544817,3544817,3168754,3544817,3544817,2511144,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5287334,3178814,3276453,2470345,2186703]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,111121767,111121767,123573084,111121767,111121767,143954691,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72681245,123213798,119726616,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3544817,3544817,3168754,3544817,3544817,2687586,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5521953,3178814,3276453,2480287,2186703]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869,84852869,84852869,84852869,84852869,103871289,103871289,115334562,103871289,103871289,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70377737,123213798,119726616,155002828,174072210],[4701430,4701430,4701430,4701430,4701430,3797412,3797412,3399428,3797412,3797412,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5705327,3178814,3276453,2487728,2186703]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,113872162,113872162,123573084,113872162,113872162,143954691,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72681245,123213798,119726616,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3449185,3449185,3168754,3449185,3449185,2687586,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5521953,3178814,3276453,2480287,2186703]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869,84852869,84852869,84852869,84852869,103871289,103871289,115334562,103871289,103871289,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70377737,123213798,120301620,155002828,174072210],[4701430,4701430,4701430,4701430,4701430,3797412,3797412,3399428,3797412,3797412,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5705327,3178814,3260353,2487728,2186703]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582,96500582,96500582,96500582,96500582,106644891,106644891,122417631,106644891,106644891,141341439,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,71847033,123213798,119726616,155287811,174072210],[4108999,4108999,4108999,4108999,4108999,3700481,3700481,3201106,3700481,3700481,2744974,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5588361,3178814,3276453,2482982,2186703]⟩]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 105163906755315942 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 ![5000000000000,1490000000000,0,0] 105163906755315942 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 105163906755315942 ≤ 107550255000702065 := by decide +kernel
end p_31_19_3_0_0_v

namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710268,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307271521384,11978313866,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270690248260,15519131623,11489021682,0],
![3661945199,77931979108,0,559010988],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,218788850416,76072567970,1626488946],
![6102981255731,207849054816,0,0],
![42451190241639,0,0,0],
![0,640993302659,28846780916,0],
![21975126644341,217061765177,28201363994,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406852042283,100557674335,17573027916,501004191]
  | some i => match i.val with
    | 1 => ![440665755581,127941038018,17328277830,406539197]
    | 3 => ![440665755581,127941038018,17328277830,406539197]
    | 4 => ![440665755581,127941038018,17328277830,406539197]
    | 5 => ![1398256506479,100557674335,17298256838,503411459]
    | 7 => ![1418028689775,101134922950,17967098414,497874064]
    | 9 => ![1372369211532,100557674335,17298256838,512323440]
    | 10 => ![1530204539011,101505023248,18445911974,469633891]
    | 12 => ![1401308827394,100798316374,20639043134,502556670]
    | 13 => ![1748794194618,100557674335,17298256838,501007892]
    | 15 => ![1461831079190,100557674335,17298256838,501007892]
    | 16 => ![1603757113866,102271293124,19123285464,449921743]
    | 17 => ![1578271906637,100557674335,17298256838,501007892]
    | 18 => ![1750384258259,103305403314,22679451886,429493499]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002778,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199363,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115264388,115264388,126204921,115264388,115264388,145130205,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,74947391,127199362,123599381,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3401393,3401393,3095064,3401393,3401393,2661771,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343492,3067220,3168018,2385632,2116346]⟩,
⟨49888,101088647609,12796797240,0,0,0,0,[113391236,113391236,113391236,113391236,113391236,116600659,116600659,129468749,116600659,116600659,146094369,105908158,198935593,198935593,198935593,198935593,105908158,105908158,105908158,105908158,75255176,128010698,124387754,161193182,179897305],[3465907,3465907,3465907,3465907,3465907,3363978,3363978,3005702,3363978,3363978,2640598,3726097,1886398,1886398,1886398,1886398,3726097,3726097,3726097,3726097,5322201,3044504,3145944,2384638,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122,109740122,109740122,109740122,109740122,113514862,113514862,126042404,113514862,113514862,143867863,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74544422,127199362,123599381,161055325,179897305],[3592858,3592858,3592858,3592858,3592858,3461608,3461608,3099615,3461608,3461608,2689493,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5373633,3067220,3168018,2386934,2116346]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,123416378,123416378,134383905,123416378,123416378,151564432,107533987,201989516,201989516,201989516,201989516,107533987,107533987,107533987,107533987,77001350,128530882,124920750,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3173142,3173142,2897764,3173142,3173142,2544988,3669566,1849512,1849512,1849512,1849512,3669566,3669566,3669566,3669566,5201409,3029939,3131020,2378998,2116346]⟩,
⟨51784,100752192454,13405455302,0,0,0,0,[112054214,112054214,112054214,112054214,112054214,115470654,115470654,128214037,115470654,115470654,145279032,109967858,201347505,201347505,201347505,201347505,109967858,109967858,109967858,109967858,74994901,127537590,127537590,161142700,179897305],[3512396,3512396,3512396,3512396,3512396,3395618,3395618,3038810,3395618,3395618,2658503,3584939,1857266,1857266,1857266,1857266,3584939,3584939,3584939,3584939,5340205,3057750,3057750,2385479,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115845291,115845291,126204920,115845291,115845291,162223586,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,80404006,127199362,123599381,162191843,179897305],[3095064,3095064,3095064,3095064,3095064,3385128,3385128,3095064,3385128,3385128,2367478,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4966030,3067220,3168018,2368007,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115845291,115845291,126204921,115845291,115845291,148230307,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75937018,127199362,123599381,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3385128,3385128,3095064,3385128,3385128,2600512,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5275034,3067220,3168018,2382436,2116346]⟩,
⟨48940,102224506589,12939153364,0,0,0,0,[128242810,128242810,128242810,128242810,128242810,129152700,129152700,139522624,129152700,129152700,155151091,110066378,206746303,206746303,206746303,206746303,110066378,110066378,110066378,110066378,78146297,129413592,125750944,161753941,179897305],[3038005,3038005,3038005,3038005,3038005,3012643,3012643,2784916,3012643,3012643,2485259,3581514,1806747,1806747,1806747,1806747,3581514,3581514,3581514,3581514,5122207,3006914,3107775,2375300,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115845291,115845291,126204920,115845291,115845291,153908354,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77749586,127199362,123599381,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3385128,3385128,3095064,3385128,3385128,2505954,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5149650,3067220,3168018,2376581,2116346]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,134193185,134193185,154409122,134193185,134193185,162301109,122852590,224939022,224939022,224939022,224939022,122852590,122852590,122852590,122852590,80428753,130271509,129942650,162196643,179897305],[2775142,2775142,2775142,2775142,2775142,2901952,2901952,2497615,2901952,2901952,2366187,3188928,1656927,1656927,1656927,1656927,3188928,3188928,3188928,3188928,4964558,2988073,2995295,2367927,2116346]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485,112497485,112497485,112497485,112497485,115845291,115845291,128035096,115845291,115845291,145549346,104405257,196112578,196112578,196112578,196112578,104405257,104405257,104405257,104405257,75081191,127199363,123895057,161159437,179897305],[3496983,3496983,3496983,3496983,3496983,3385128,3385128,3043820,3385128,3385128,2652567,3778354,1920495,1920495,1920495,1920495,3778354,3778354,3778354,3778354,5334236,3067220,3159739,2385200,2116346]⟩]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 112898021235185127 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 ![5000000000000,1490000000000,0,0] 112898021235185127 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 112898021235185127 ≤ 115288067912224947 := by decide +kernel
end p_31_1_0_0_0_v

namespace p_31_1_1_0_0_v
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
![1270690248260,15863608263,11489021682,549410800],
![3615179346,77704672773,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,426637905230,76072567970,1626488946],
![6102981255730,0,0,0],
![42451190241639,0,0,0],
![0,858055067835,28924721583,0],
![21975173410194,0,28123423327,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1313104045179,100557674335,17298256838,547676859]
  | some i => match i.val with
    | 1 => ![440665755581,127941038018,17328277830,406539099]
    | 3 => ![440665755581,127941038018,17328277830,406539099]
    | 4 => ![440665755581,127941038018,17328277830,406539099]
    | 5 => ![1398256552619,100557674335,17298256838,518061909]
    | 7 => ![1450597841101,101117557936,17946977964,500623660]
    | 9 => ![1414756391058,100557674335,17298256838,512323440]
    | 10 => ![1530204585152,101359525875,18478111800,478332250]
    | 12 => ![1400567405607,100717365036,18653135264,517258204]
    | 13 => ![1822495859661,100557674335,17298256838,510608081]
    | 15 => ![1461831125331,100557674335,17298256838,510608081]
    | 16 => ![1625061593856,102161679378,18912316705,465425819]
    | 17 => ![1578271952777,100557674335,17298256838,510608081]
    | 18 => ![1750384370049,103305403314,22244310155,431269410]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002778,127199362,123599381,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,127199363,123599381,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,127199362,123599381,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,112399742,112399742,124804219,112399742,112399742,143063266,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,74287575,127199363,123599381,161005508,179897305],[3520882,3520882,3520882,3520882,3520882,3500381,3500381,3134283,3500381,3500381,2707162,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5394079,3067220,3168018,2387763,2116346]⟩,
⟨49888,101071290407,12800557646,0,0,0,0,[115995596,115995596,115995596,115995596,115995596,115937129,115937129,128731992,115937129,115937129,145615610,105835815,198799706,198799706,198799706,198799706,105835815,105835815,105835815,105835815,75102344,127986291,124364037,161163539,179897305],[3380920,3380920,3380920,3380920,3380920,3382557,3382557,3024308,3382557,3382557,2651112,3728613,1888039,1888039,1888039,1888039,3728613,3728613,3728613,3728613,5332773,3045187,3146608,2385132,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570,113129570,113129570,113129570,113129570,113514862,113514862,126042404,113514862,113514862,143867863,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,74544422,127199362,123599381,161055325,179897305],[3475005,3475005,3475005,3475005,3475005,3461608,3461608,3099615,3461608,3461608,2689493,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5373633,3067220,3168018,2386934,2116346]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,121317173,121317173,134618834,121317173,121317173,149497494,107649762,202206984,202206984,202206984,202206984,107649762,107649762,107649762,107649762,76341534,128326382,124958704,161403891,179897305],[3202684,3202684,3202684,3202684,3202684,3231918,3231918,2892605,3231918,3231918,2579409,3665541,1846885,1846885,1846885,1846885,3665541,3665541,3665541,3665541,5247052,3035665,3129958,2381129,2116346]⟩,
⟨51784,100671277533,13423509144,0,0,0,0,[111994953,111994953,111994953,111994953,111994953,112555923,112555923,124977635,112555923,112555923,143175956,108375951,198432774,198432774,198432774,198432774,108375951,108375951,108375951,108375951,74323549,127423811,125196771,161012485,179897305],[3514456,3514456,3514456,3514456,3514456,3494951,3494951,3129428,3494951,3494951,2704687,3640291,1892471,1892471,1892471,1892471,3640291,3640291,3640291,3640291,5391215,3060936,3123292,2387647,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113848898,113848898,126204920,113848898,113848898,163750578,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,80891458,127199362,123599381,162286389,179897305],[3095064,3095064,3095064,3095064,3095064,3449994,3449994,3095064,3449994,3449994,2342049,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4937038,3067220,3168018,2366433,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,113848898,113848898,126204920,113848898,113848898,146163368,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75277202,127199362,123599381,161197455,179897305],[3355769,3355769,3355769,3355769,3355769,3449994,3449994,3095064,3449994,3449994,2639083,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5320677,3067220,3168018,2384567,2116346]⟩,
⟨48940,102114942152,12961943974,0,0,0,0,[129946410,129946410,129946410,129946410,129946410,127727878,127727878,137983401,127727878,127727878,154123034,109307839,205321482,202924354,205321482,205321482,109307839,109307839,109307839,109307839,77818117,129157678,125502272,161690287,179897305],[2995213,2995213,2995213,2995213,2995213,3052422,3052422,2818718,3052422,3052422,2502379,3607889,1818480,1838221,1818480,1818480,3607889,3607889,3607889,3607889,5144909,3012534,3114738,2376360,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,113848898,113848898,126204920,113848898,113848898,151841415,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77089770,127199362,123599381,161549018,179897305],[3095064,3095064,3095064,3095064,3095064,3449994,3449994,3095064,3449994,3449994,2540375,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5195292,3067220,3168018,2378712,2116346]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,133646799,133646799,151228333,133646799,133646799,160234170,121288036,222074376,222074376,222074376,222074376,121288036,121288036,121288036,121288036,79768937,130271509,129429742,162068666,179897305],[2775142,2775142,2775142,2775142,2775142,2913951,2913951,2550585,2913951,2913951,2400609,3232734,1680518,1680518,1680518,1680518,3232734,3232734,3232734,3232734,5009961,2988073,3006559,2370058,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021,105001021,105001021,105001021,105001021,106644891,106644891,118414260,106644891,106644891,138910946,103503336,192521743,192521743,192521743,192521743,103503336,103503336,103503336,103503336,72962056,127199362,123599381,160748412,179897305],[3757639,3757639,3757639,3757639,3757639,3700481,3700481,3313198,3700481,3700481,2798348,3812967,1963866,1963866,1963866,1963866,3812967,3812967,3812967,3812967,5499599,3067220,3168018,2392045,2116346]⟩]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 112530857343727678 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 ![5000000000000,1490000000000,0,0] 112530857343727678 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 112530857343727678 ≤ 114892302218524087 := by decide +kernel
end p_31_1_1_0_0_v

namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![478867788424,0,0,386207399],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,346504535,0,0],
![0,0,0,0],
![0,0,0,5194119],
![0,0,0,0],
![0,0,0,0],
![1498113639261,103698247864,10423840877,545762304],
![3525598413,20870026,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,139570,0,0],
![0,0,0,0],
![0,0,0,0],
![1902756049677,220164806074,0,426038052],
![4480587730519,169625322368,73852166026,1108945892],
![0,0,0,138449678],
![42336613645762,894319424880,51245516602,0],
![21288993358410,0,3845625031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627760175,125362912999,17324976552,554071328]
  | some i => match i.val with
    | 1 => ![440665596894,127941038018,17328277830,406539242]
    | 3 => ![424581965534,127941038018,17328277830,422484743]
    | 4 => ![424581965534,127941038018,17328277830,422484743]
    | 5 => ![1398256571819,102517049739,17298257364,554071328]
    | 7 => ![1406162861708,102517049739,17298257364,554071328]
    | 9 => ![1297787966884,102529594773,17588349861,553490398]
    | 10 => ![1530204604351,103097281903,18093531370,532559763]
    | 12 => ![1372843309685,103211645228,20713459664,522088094]
    | 13 => ![1655431081564,102517049739,17298257364,554071328]
    | 15 => ![1461831144531,102517049739,17298257364,554071328]
    | 16 => ![1595396224656,106487239392,19206069901,500668249]
    | 17 => ![1578271971977,102517049739,17298257364,554071328]
    | 18 => ![1706309751130,106331558437,22472444107,445941266]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[73529549,73529549,73529549,73529549,73529549,74761620,74761620,69002955,74761620,74761620,117892432,89237780,187224499,187224499,187224499,187224499,89237780,89237780,89237780,89237780,67253149,123213798,119726616,154396786,174072210],[5454423,5454423,5454423,5454423,5454423,5356342,5356342,5824326,5356342,5356342,3327809,4460990,2027847,2027847,2027847,2027847,4460990,4460990,4460990,4460990,5983155,3178814,3276453,2497820,2186703]⟩,
⟨66736,127882704001,17319407027,130984629,2972413,96672027,4101752,[72243406,72243406,72243406,72243406,72243406,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002778,123213798,119726616,154348225,174072210],[5556808,5556808,5556808,5556808,5556808,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,130984629,2972413,96672027,4101752,[72243406,72243406,72243406,72243406,72243406,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,123213798,119726616,154348225,174072210],[5556808,5556808,5556808,5556808,5556808,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,102470152651,14639098760,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,105402943,105402943,104926952,105402943,105402943,141236546,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,74705146,123213798,119726616,155842167,174072210],[3520882,3520882,3520882,3520882,3520882,3743664,3743664,3760214,3743664,3743664,2747278,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5360838,3178814,3276453,2473750,2186703]⟩,
⟨49888,102470152651,12497496746,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,105402943,105402943,105520256,105402943,105402943,141622086,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,74828220,123213798,119726616,155866038,174072210],[3498899,3498899,3498899,3498899,3498899,3743664,3743664,3739585,3743664,3743664,2738811,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5351735,3178814,3276453,2473352,2186703]⟩,
⟨53272,102482692041,15567619940,0,0,0,0,[103776292,103776292,103776292,103776292,103776292,105515182,105515182,97387662,105515183,105515183,136337368,100716505,189183704,189183704,189183704,189183704,100716505,100716505,100716505,100716505,73141212,123226270,120068552,155538828,174072210],[3801428,3801428,3801428,3801428,3801428,3739761,3739761,4071499,3739761,3739761,2854865,3930777,2004183,2004183,2004183,2004183,3930777,3930777,3930777,3930777,5485337,3178465,3266879,2478801,2186703]⟩,
⟨58946,103050123799,18084345675,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,110594260,110594260,114828514,110594260,110594260,147670774,102437139,192415707,192415707,192415707,192415707,102437139,102437139,102437139,102437139,76759105,123790613,120632628,156240550,174072210],[3202684,3202684,3202684,3202684,3202684,3563159,3563159,3415932,3563159,3563159,2609830,3858039,1965146,1965146,1965146,1965146,3858039,3858039,3858039,3858039,5218166,3162664,3251085,2467116,2186703]⟩,
⟨51784,103164435678,12867232451,0,0,0,0,[109778010,109778010,109778010,109778010,109778010,111617465,111617465,103019904,111617465,111617465,139997309,105969898,202924354,210292054,210292054,210292054,105969898,105969898,105969898,105969898,74309552,123904303,123752557,155765438,174072210],[3591540,3591540,3591540,3591540,3591540,3527582,3527582,3833404,3527582,3527582,2774492,3723951,1838221,1777547,1777547,1777547,3723951,3723951,3723951,3723951,5392330,3159480,3163729,2475028,2186703]⟩,
⟨46746,102470152651,10439902779,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,105402943,105402943,124225675,105402943,105402943,153777232,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,78708432,123213798,119726616,156618639,174072210],[3095064,3095064,3095064,3095064,3095064,3743664,3743664,3150482,3743664,3743664,2508138,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5083321,3178814,3276453,2460819,2186703]⟩,
⟨49416,102470152651,12321278152,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,105402942,105402942,109697666,105402942,105402942,144336649,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,75694773,123213799,119726616,156034114,174072210],[3355769,3355769,3355769,3355769,3355769,3743664,3743664,3594334,3743664,3743664,2679198,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5291791,3178814,3276453,2470553,2186703]⟩,
⟨48940,106438556322,12062584594,0,0,0,0,[127574225,127574225,127574225,127574225,127574225,129711877,129711877,119720557,129711877,129711877,150849719,106534207,200111551,200111551,200111551,200111551,106534207,106534207,106534207,106534207,77773900,125528463,121975771,156437379,174072210],[3056725,3056725,3056725,3056725,3056725,3000363,3000363,3276623,3000363,3000363,2556890,3704329,1872194,1872194,1872194,1872194,3704329,3704329,3704329,3704329,5147968,3114005,3213478,2463838,2186703]⟩,
⟨54848,102470152651,15187934139,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,105402942,105402943,118435549,105402943,105402943,150014695,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,77507340,123213798,119726616,156385677,174072210],[3095064,3095064,3095064,3095064,3095064,3743664,3743664,3312602,3743664,3743664,2570796,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5166407,3178814,3276453,2464699,2186703]⟩,
⟨50132,106282945399,11657413515,0,0,0,0,[136443323,136443323,136443323,136443323,136443323,129133696,129133696,128043659,129133696,129133696,156258233,118278481,202924354,202924354,202924354,222171740,118278481,118278481,118278481,118278481,79500426,127005842,125825898,156772254,174072210],[2852538,2852538,2852538,2852538,2852538,3013060,3013060,3043581,3013060,3013060,2466821,3317000,1838221,1838221,1838221,1679716,3317000,3317000,3317000,3317000,5028535,3072639,3105677,2458261,2186703]⟩,
⟨57995,125305738746,17316095677,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,116824825,116824825,109082072,116824825,116824825,143936624,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,75567075,123213798,119726616,156009346,174072210],[3374136,3374136,3374136,3374136,3374136,3357702,3357702,3615739,3357702,3357702,2687983,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5300625,3178814,3276453,2470966,2186703]⟩]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 111221195255658681 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 ![5000000000000,1490000000000,0,0] 111221195255658681 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 111221195255658681 ≤ 113707039552834713 := by decide +kernel
end p_31_20_0_0_0_v

namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![462783764571,0,0,401614422],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3397909957,0,0],
![0,0,0,0],
![0,0,0,4796345],
![0,0,0,0],
![0,0,0,0],
![1498113639260,103266342053,2842701946,0],
![3573995548,20870025,7581138932,596439173],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,138579,0,0],
![0,0,0,0],
![0,0,0,0],
![1902756049678,218414249785,73852166026,1673433619],
![4480587730519,171534768037,0,0],
![0,0,0,0],
![42336613645762,894319424880,51245516602,0],
![21288944961274,0,3845625030,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1358332639721,99738660751,17728312394,541497892]
  | some i => match i.val with
    | 1 => ![440665989388,127941038018,17328277830,406539147]
    | 3 => ![440665989388,127941038018,17328277830,406539147]
    | 4 => ![440665989388,127941038018,17328277830,406539147]
    | 5 => ![1398256571819,99897550129,17298257364,534182217]
    | 7 => ![1406162861708,100463026169,17298257364,508146777]
    | 9 => ![1297787966884,99738660751,17588349861,553490398]
    | 10 => ![1530204604351,101914725632,18355241295,474955741]
    | 12 => ![1414966727968,100543029899,19622549464,504463176]
    | 13 => ![1822495878860,100557674335,17298257364,503792233]
    | 15 => ![1461831144531,100557674335,17298257364,503792233]
    | 16 => ![1614898197579,103138553702,19012950315,455794193]
    | 17 => ![1578271971977,100557674335,17298257364,503792233]
    | 18 => ![1750384345744,103305403314,22924908094,445632907]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72243406,72243406,72243406,72243406,72243406,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002778,123213798,119726616,154348225,174072210],[5556808,5556808,5556808,5556808,5556808,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[72243406,72243406,72243406,72243406,72243406,73453926,73453926,67795989,73453926,73453926,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,123213798,119726616,154348225,174072210],[5556808,5556808,5556808,5556808,5556808,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[72243406,72243406,72243406,72243406,72243406,73453927,73453927,67795989,73453927,73453927,117108122,88645417,187224499,187224499,187224499,187224499,88645417,88644102,88644102,88644102,67002779,123213799,119726616,154348225,174072210],[5556808,5556808,5556808,5556808,5556808,5460443,5460443,5933882,5460443,5460443,3349769,4490910,2027847,2027847,2027847,2027847,4490910,4490976,4490976,4490976,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,99851831418,15219932345,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,109267190,109267190,104926952,109267190,109267190,141236546,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,74705146,123213798,119726616,155842167,174072210],[3520882,3520882,3520882,3520882,3520882,3609302,3609302,3760214,3609302,3609302,2747278,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5360838,3178814,3276453,2473750,2186703]⟩,
⟨49888,100417053079,12942296945,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,114326485,114326485,105520256,114326485,114326485,141622086,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,74828220,123213798,119726616,155866038,174072210],[3498899,3498899,3498899,3498899,3498899,3433388,3433388,3739585,3433388,3433388,2738811,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5351735,3178814,3276453,2473352,2186703]⟩,
⟨53272,99693013515,16155720180,0,0,0,0,[103776292,103776292,103776292,103776292,103776292,105515182,105515182,97387662,105515182,105515182,136337368,100716505,189183704,189183704,189183704,189183704,100716505,100716505,100716505,100716505,73141212,123213798,120068552,155538828,174072210],[3801428,3801428,3801428,3801428,3801428,3739761,3739761,4071499,3739761,3739761,2854865,3930777,2004183,2004183,2004183,2004183,3930777,3930777,3930777,3930777,5485337,3178814,3266879,2478801,2186703]⟩,
⟨58946,101868099498,18345937870,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,122132022,122132022,114828514,122132022,122132022,147670774,103378118,194183222,194183222,194183222,194183222,103378118,103378118,103378118,103378118,76759105,124463666,120941110,156240550,174072210],[3202684,3202684,3202684,3202684,3202684,3209103,3209103,3415932,3209103,3209103,2609830,3818261,1943798,1943798,1943798,1943798,3818261,3818261,3818261,3818261,5218166,3143818,3242448,2467116,2186703]⟩,
⟨51784,100497020819,13462389529,0,0,0,0,[113146379,113146379,113146379,113146379,113146379,115042276,115042276,106180911,115042276,115042276,142051393,107524722,202924354,202924354,202924354,202924354,107524722,107524722,107524722,107524722,74965265,124013430,122466685,155892619,174072210],[3474420,3474420,3474420,3474420,3474420,3408499,3408499,3716614,3408499,3408499,2729383,3669888,1838221,1838221,1838221,1838221,3669888,3669888,3669888,3669888,5342255,3156425,3199733,2472910,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,115173299,115173299,126204921,115173299,115173299,146945236,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,81309029,123213799,119726616,157123048,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2621913,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,4912203,3178814,3276453,2452419,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,109697666,115173299,115173299,144336649,99674511,187224499,187224499,187224499,187224499,99674511,99673475,99673475,99673475,75694773,123213799,119726616,156034114,174072210],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3594334,3403943,3403943,2679198,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5291791,3178814,3276453,2470553,2186703]⟩,
⟨48940,103091377032,12758834762,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,128407599,128407599,121184024,128407599,128407599,151800708,105839843,198807273,198807273,198807273,198807273,105839843,105839843,105839843,105839843,78077478,125294200,121748137,156496260,174072210],[3013060,3013060,3013060,3013060,3013060,3033391,3033391,3235647,3033391,3033391,2541053,3728473,1887948,1887948,1887948,1887948,3728473,3728473,3728473,3728473,5126968,3120564,3219852,2462857,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,118435549,115173299,115173299,146945236,99674511,187224499,187224499,187224499,187224499,99674511,99673474,99673474,99673474,77507340,123213798,119726616,156385677,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3312602,3403943,3403943,2621913,3974826,2027847,2027847,2027847,2027847,3974826,3974869,3974869,3974869,5166407,3178814,3276453,2464699,2186703]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,129227473,129227473,131351067,129227473,129227473,158407451,119905315,202924354,225227551,225227551,225227551,119905315,119905315,119905315,119905315,80186508,126759535,126359224,156905325,174072210],[2775142,2775142,2775142,2775142,2775142,3011001,3011001,2964366,3011001,3011001,2431030,3271450,1838221,1654551,1654551,1654551,3271450,3271450,3271450,3271450,4981075,3079535,3090744,2456045,2186703]⟩,
⟨51867,99693013515,17719283784,0,0,0,0,[108617687,108617687,108617687,108617687,108617687,107845611,107845611,101931013,107845611,107845611,139289726,101133721,189967395,189967395,189967395,189967395,101133721,101133721,101133721,101133721,74083675,123213798,120205329,155721627,174072210],[3631886,3631886,3631886,3631886,3631886,3658731,3658731,3879435,3658731,3658731,2790030,3913139,1994718,1994718,1994718,1994718,3913139,3913139,3913139,3913139,5410311,3178814,3263049,2475757,2186703]⟩]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 109262795036823346 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 ![5000000000000,1490000000000,0,0] 109262795036823346 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 109262795036823346 ≤ 111676766048985473 := by decide +kernel
end p_31_21_0_0_0_v

namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![458894570496,0,0,358142892],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383177649430,8152368097,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![646579692210,14170830127,9987009229,619693845],
![1371207543,61216539432,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,253203670953,67900215982,439140179],
![4094530840596,147513184771,0,1411733660],
![42889165728390,0,0,0],
![0,698802528801,34381311771,0],
![21291147749277,203312697722,27098611554,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627560440,119627098670,18407587822,466645928]
  | some i => match i.val with
    | 1 => ![440665719141,127941038018,17328277830,406539113]
    | 3 => ![428993129160,128818032199,17328277830,418111455]
    | 4 => ![428993129160,128818031205,17328277830,418111455]
    | 5 => ![1398256372084,104299535560,17298257364,503792642]
    | 7 => ![1406162993182,104299535560,17298257364,503792642]
    | 9 => ![1296463262384,104299535560,17604201492,521414559]
    | 10 => ![1530204735825,104727550857,17732738758,489617033]
    | 12 => ![1367417815292,104692041735,19081742263,494113590]
    | 13 => ![1822496010334,104299535560,17298257364,503792642]
    | 15 => ![1461830944796,104299535560,17298257364,503792642]
    | 16 => ![1614898343900,106392261907,19012950315,448946637]
    | 17 => ![1578272103452,104299535560,17298257364,503792642]
    | 18 => ![1685410063452,108333920304,23081322986,411267239]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[71932410,71932410,71932410,71932410,71932410,86691035,86691035,96258289,86691035,86691035,94079873,86137629,130388725,130388725,130388725,130388725,86137629,86137629,86137629,86137629,64592751,115463910,112196064,154383468,174072210],[5581565,5581565,5581565,5581565,5581565,4592103,4592103,4119242,4592103,4592103,4216422,4625017,2985499,2985499,2985499,2985499,4625017,4625017,4625017,4625017,6236146,3395806,3507463,2498042,2186703]⟩,
⟨66736,127882704001,17319407027,132345487,2942528,97676396,4059293,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411047,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,132345487,2942528,97676396,4059293,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,104251836625,14243860056,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204921,115173299,115173299,118397947,98102845,164092029,164092029,164092029,164092029,98102845,98102845,98102845,98102845,72355659,115463910,112196064,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,3313655,4041266,2336363,2336363,2336363,2336363,4041266,4041266,4041266,4041266,5547872,3395806,3507463,2472967,2186703]⟩,
⟨49888,104251836625,12111498230,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,115173299,115173299,126204920,115173299,115173299,118783487,98102844,164626363,164626363,164626363,164626363,98102844,98102844,98102844,98102844,72478733,115463910,112196064,155913024,174072210],[3498899,3498899,3498899,3498899,3498899,3403943,3403943,3095064,3403943,3403943,3302860,4041266,2327464,2327464,2327464,2327464,4041266,4041266,4041266,4041266,5538074,3395806,3507463,2472570,2186703]⟩,
⟨53272,104251836625,15194661427,0,0,0,0,[103670363,103670363,103670363,103670363,103670363,113514862,113514862,126042404,113514862,113514862,113434172,98102844,157212552,157212552,157212552,157212552,98102844,98102844,98102844,98102844,70771104,115463910,112556686,155581814,174072210],[3805906,3805906,3805906,3805906,3805906,3461608,3461608,3099615,3461608,3461608,3464414,4041266,2450929,2450929,2450929,2450929,4041266,4041266,4041266,4041266,5674012,3395806,3494924,2478086,2186703]⟩,
⟨58946,104679659379,17723715365,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593940,129180603,118593940,118593941,124832175,99569278,173009460,173009460,173009460,173009460,99569278,99569278,99569278,99569278,74409618,115889405,112676805,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3012030,3308167,3308167,3133500,3979274,2199539,2199539,2199539,2199539,3979274,3979274,3979274,3979274,5384364,3383893,3490748,2466333,2186703]⟩,
⟨51784,104644166231,12537073043,0,0,0,0,[109344155,109344155,109344155,109344155,109344155,118310156,118310156,131366908,118310156,118310156,116894138,104516568,162007846,162007846,162007846,162007846,104516568,104516568,104516568,104516568,71875608,115854105,114298676,155796042,174072210],[3606626,3606626,3606626,3606626,3606626,3316113,3316113,2964018,3316113,3316113,3355761,3774484,2371071,2371071,2371071,2371071,3774484,3774484,3774484,3774484,5586087,3384881,3434354,2474518,2186703]⟩,
⟨46746,104251836625,10055789108,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,115173299,115173299,126204921,115173299,115173299,139085259,98102845,184274262,184274262,184274262,184274262,98102845,98102845,98102845,98102845,78959542,115463910,112196064,157170034,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2794521,4041266,2063480,2063480,2063480,2063480,4041266,4041266,4041266,4041266,5065951,3395806,3507463,2451637,2186703]⟩,
⟨49416,104251836625,11937505027,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204920,115173299,115173299,121498049,98102844,168388574,168388574,168388574,168388574,98102844,98102844,98102844,98102844,73345286,115463910,112196064,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,3226854,4041266,2264811,2264811,2264811,2264811,4041266,4041266,4041266,4041266,5469091,3395806,3507463,2469771,2186703]⟩,
⟨48940,106343621562,12082332070,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,128407599,128407599,138717698,128407599,128407599,128962109,104269213,178733286,178733286,178733286,178733286,104269213,104269213,104269213,104269213,75727992,117544312,114217586,156543246,174072210],[3013060,3013060,3013060,3013060,3013060,3033391,3033391,2802592,3033391,3033391,3017865,3783084,2130405,2130405,2130405,2130405,3783084,3783084,3783084,3783084,5289493,3337556,3437174,2462075,2186703]⟩,
⟨54848,104251836625,14791013738,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,127176096,98102844,176257986,176257986,176257986,176257986,98102844,98102844,98102844,98102844,75157854,115463910,112196064,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3067872,4041266,2160302,2160302,2160302,2160302,4041266,4041266,4041266,4041266,5328933,3395806,3507463,2463916,2186703]⟩,
⟨50132,108284406509,11220878014,0,0,0,0,[134772103,134772103,134772103,134772103,134772103,139800985,139800985,155229472,139800985,139800985,132400497,118897078,183498674,183498674,183498674,183498674,118897078,118897078,118897078,118897078,76825607,119474535,119013041,156756138,174072210],[2889239,2889239,2889239,2889239,2889239,2778803,2778803,2483953,2778803,2778803,2941320,3299680,2072848,2072848,2072848,2072848,3299680,3299680,3299680,3299680,5213566,3283511,3296433,2458529,2186703]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,124136475,124136475,134103638,124136475,124136475,121098024,101995378,167834165,167834165,167834165,167834165,101995378,101995378,101995378,101995378,73217589,116777168,113472154,156056331,174072210],[3374136,3374136,3374136,3374136,3374136,3152980,3152980,2903919,3152980,3152980,3238054,3876714,2274044,2274044,2274044,2274044,3876714,3876714,3876714,3876714,5479257,3359036,3463093,2470183,2186703]⟩]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 111077127709765793 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 ![5000000000000,1490000000000,0,0] 111077127709765793 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 111077127709765793 ≤ 113566992003774907 := by decide +kernel
end p_31_24_0_0_0_v

namespace p_31_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![458894570496,0,0,358142892],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383177649430,8152368097,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72274427566,25096207324,8238502832,700174946],
![0,26878378194,0,0],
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
  | none => ![1453627560441,119627098670,18407587822,466645928]
  | some i => match i.val with
    | 1 => ![440665719142,127941038018,17328277830,406539113]
    | 3 => ![428993129161,127941038018,17328277830,418111455]
    | 4 => ![428993129161,127941038018,17328277830,418111455]
    | 5 => ![1398256372085,104299535560,17298257363,503792113]
    | 7 => ![1406162993183,104299535560,17298257363,503792113]
    | 9 => ![1296463262385,104299535560,17604201491,521414559]
    | 10 => ![1530204735826,104727550857,17732738758,489617353]
    | 12 => ![1367325773889,104695884212,18376993030,494147924]
    | 13 => ![1822496010335,104299535560,17298257363,503792113]
    | 15 => ![1461830944797,104299535560,17298257363,503792113]
    | 16 => ![1621419361478,106931752644,18948703413,450753939]
    | 17 => ![1578272103453,104299535560,17298257363,503792113]
    | 18 => ![1685410063453,108333920304,21412444662,411267239]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[71932410,71932410,71932410,71932410,71932410,86691035,86691035,96258289,86691035,86691035,66074852,80019043,91575546,91575546,91575546,91575546,80019043,80019043,80019043,80019043,60535205,103521926,103936882,154383468,174072210],[5581565,5581565,5581565,5581565,5581565,4592103,4592103,4119242,4592103,4592103,6090108,4992660,4342913,4342913,4342913,4342913,4992660,4992660,4992660,4992660,6668173,3812181,3794640,2498042,2186703]⟩,
⟨66736,127882704001,17319407027,132345487,2942528,97676396,4059293,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,132345487,2942528,97676396,4059293,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,104251836625,14243860056,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204920,115173299,115173299,90392926,91816082,125278851,125278851,125278851,125278851,91816082,91816082,91816082,91816082,68298113,103936882,103936882,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3794640,3794640,2472967,2186703]⟩,
⟨49888,104251836625,12111498230,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,115173299,115173299,126204921,115173299,115173299,90778466,91816083,125813185,125813185,125813185,125813185,91816083,91816083,91816083,91816083,68421187,103936882,103936882,155913024,174072210],[3498899,3498899,3498899,3498899,3498899,3403943,3403943,3095064,3403943,3403943,4383172,4330763,3106033,3106033,3106033,3106033,4330763,4330763,4330763,4330763,5877133,3794640,3794640,2472570,2186703]⟩,
⟨53272,104251836625,15194661427,0,0,0,0,[103670363,103670363,103670363,103670363,103670363,113514862,113514862,126042404,113514862,113514862,85429151,91816082,118399373,118399373,118399373,118399373,91816082,91816082,91816082,91816082,66713558,103936882,104297503,155581814,174072210],[3805906,3805906,3805906,3805906,3805906,3461608,3461608,3099615,3461608,3461608,4667155,4330763,3313615,3313615,3313615,3313615,4330763,4330763,4330763,4330763,6032134,3794640,3782101,2478086,2186703]⟩,
⟨58946,104679659379,17723715365,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,129180603,118593941,118593941,96827154,93282516,134196281,134196281,134196281,134196281,93282516,93282516,93282516,93282516,70352072,104754687,104417623,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3012030,3308167,3308167,4095194,4256696,2901884,2901884,2901884,2901884,4256696,4256696,4256696,4256696,5707370,3766204,3777924,2466333,2186703]⟩,
⟨51784,104648006980,12536216090,0,0,0,0,[109336797,109336797,109336797,109336797,109336797,118303938,118303938,131360003,118303938,118303938,88884631,94698049,123188449,123188449,123188449,123188449,94698049,94698049,94698049,94698049,67816630,104694182,105208403,155795764,174072210],[3606882,3606882,3606882,3606882,3606882,3316287,3316287,2964170,3316287,3316287,4478827,4185199,3179524,3179524,3179524,3179524,4185199,4185199,4185199,4185199,5932008,3768308,3750428,2474523,2186703]⟩,
⟨46746,104251836625,10055789108,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,115173299,115173299,126204921,115173299,115173299,111080238,91816083,153950150,153950150,153950150,153950150,91816083,91816083,91816083,91816083,74901996,103936882,103936882,157170034,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3546261,4330763,2505258,2505258,2505258,2505258,4330763,4330763,4330763,4330763,5346632,3794640,3794640,2451637,2186703]⟩,
⟨49416,104251836625,11937505027,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204920,115173299,115173299,93493029,91816082,129575396,129575396,129575396,129575396,91816082,91816082,91816082,91816082,69287740,103936882,103936882,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3794640,3794640,2469771,2186703]⟩,
⟨48940,106882869611,11970162535,0,0,0,0,[129655151,129655151,129655151,129655151,129655151,127971475,127971475,138246557,127971475,127971475,101275080,97750270,140360824,140360824,140360824,140360824,97750270,97750270,97750270,97750270,71771956,108966238,105882287,156562935,174072210],[3001609,3001609,3001609,3001609,3001609,3045602,3045602,2812939,3045602,3045602,3907164,4056170,2766509,2766509,2766509,2766509,4056170,4056170,4056170,4056170,5594338,3619766,3726997,2461747,2186703]⟩,
⟨54848,104251836625,14791013738,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,103936882,103936882,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3794640,3794640,2463916,2186703]⟩,
⟨50132,108284406509,11220878014,0,0,0,0,[134772103,134772103,134772103,134772103,134772103,139800985,139800985,155229472,139800985,139800985,104395477,106609855,144685495,144685495,144685495,144685495,106609855,106609855,106609855,106609855,72768061,111645348,108786727,156756138,174072210],[2889239,2889239,2889239,2889239,2889239,2778803,2778803,2483953,2778803,2778803,3778694,3701699,2671537,2671537,2671537,2671537,3701699,3701699,3701699,3701699,5515042,3526612,3626008,2458529,2186703]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,124136475,124136475,134103638,124136475,124136475,93093004,95708616,129020986,129020986,129020986,129020986,95708616,95708616,95708616,95708616,69160043,108277427,105212972,156056331,174072210],[3374136,3374136,3374136,3374136,3374136,3152980,3152980,2903919,3152980,3152980,4266268,4142478,3016216,3016216,3016216,3016216,4142478,4142478,4142478,4142478,5810068,3643717,3750269,2470183,2186703]⟩]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 108732023066368262 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 ![5000000000000,1490000000000,0,0] 108732023066368262 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 108732023066368262 ≤ 111219092086035290 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80
