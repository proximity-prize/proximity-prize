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

section Prof_p_24_16_0_0_0
def p_24_16_0_0_0 : Profile := ⟨HS44, ML100, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_24_16_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML98).getD i (fun _ => 0)
private theorem p_24_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 0) i k = p_24_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_seedLimit_eq : p_24_16_0_0_0.seedLimit = (35973798720584994444933567 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0.history p_24_16_0_0_0_seedTab p_24_16_0_0_0_seedRun]; decide +kernel
private def p_24_16_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML99).getD i (fun _ => 0)
private theorem p_24_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 2) i k = p_24_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 2) p_24_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_pointLimit_eq : p_24_16_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 2) (fun _ => p_24_16_0_0_0.initialMass) p_24_16_0_0_0_pointTab p_24_16_0_0_0_pointRun]; decide +kernel
theorem p_24_16_0_0_0_valid : p_24_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_16_0_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_0_0_0

section Prof_p_24_16_16_0_0
def p_24_16_16_0_0 : Profile := ⟨HS45, ML103, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_24_16_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML101).getD i (fun _ => 0)
private theorem p_24_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 0) i k = p_24_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_seedLimit_eq : p_24_16_16_0_0.seedLimit = (35973798720584994444933567 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0.history p_24_16_16_0_0_seedTab p_24_16_16_0_0_seedRun]; decide +kernel
private def p_24_16_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML102).getD i (fun _ => 0)
private theorem p_24_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 2) i k = p_24_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 2) p_24_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_pointLimit_eq : p_24_16_16_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 2) (fun _ => p_24_16_16_0_0.initialMass) p_24_16_16_0_0_pointTab p_24_16_16_0_0_pointRun]; decide +kernel
theorem p_24_16_16_0_0_valid : p_24_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_16_16_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_16_0_0

section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS46, ML106, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML104).getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (4078577992094808993117031 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML105).getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_24_24_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0

section Prof_p_24_24_8_0_0
def p_24_24_8_0_0 : Profile := ⟨HS47, ML109, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_24_24_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML107).getD i (fun _ => 0)
private theorem p_24_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 0) i k = p_24_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_seedLimit_eq : p_24_24_8_0_0.seedLimit = (4078577992094808993117031 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0.history p_24_24_8_0_0_seedTab p_24_24_8_0_0_seedRun]; decide +kernel
private def p_24_24_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML108).getD i (fun _ => 0)
private theorem p_24_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 2) i k = p_24_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 2) p_24_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_pointLimit_eq : p_24_24_8_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 2) (fun _ => p_24_24_8_0_0.initialMass) p_24_24_8_0_0_pointTab p_24_24_8_0_0_pointRun]; decide +kernel
theorem p_24_24_8_0_0_valid : p_24_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_24_8_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_8_0_0

section Prof_p_24_8_8_0_0
def p_24_8_8_0_0 : Profile := ⟨HS48, ML112, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_24_8_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML110).getD i (fun _ => 0)
private theorem p_24_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 0) i k = p_24_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_seedLimit_eq : p_24_8_8_0_0.seedLimit = (408171487515017639105263 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0.history p_24_8_8_0_0_seedTab p_24_8_8_0_0_seedRun]; decide +kernel
private def p_24_8_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML111).getD i (fun _ => 0)
private theorem p_24_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 2) i k = p_24_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 2) p_24_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_pointLimit_eq : p_24_8_8_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 2) (fun _ => p_24_8_8_0_0.initialMass) p_24_8_8_0_0_pointTab p_24_8_8_0_0_pointRun]; decide +kernel
theorem p_24_8_8_0_0_valid : p_24_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_24_8_8_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_8_8_0_0

section Prof_p_25_16_0_0_0
def p_25_16_0_0_0 : Profile := ⟨HS49, ML113, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_16_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML98).getD i (fun _ => 0)
private theorem p_25_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 0) i k = p_25_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_seedLimit_eq : p_25_16_0_0_0.seedLimit = (35745687452026083157929567 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0.history p_25_16_0_0_0_seedTab p_25_16_0_0_0_seedRun]; decide +kernel
private def p_25_16_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML99).getD i (fun _ => 0)
private theorem p_25_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 2) i k = p_25_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 2) p_25_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_pointLimit_eq : p_25_16_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 2) (fun _ => p_25_16_0_0_0.initialMass) p_25_16_0_0_0_pointTab p_25_16_0_0_0_pointRun]; decide +kernel
theorem p_25_16_0_0_0_valid : p_25_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_16_0_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_16_0_0_0

section Prof_p_25_17_16_0_0
def p_25_17_16_0_0 : Profile := ⟨HS50, ML114, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_25_17_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML101).getD i (fun _ => 0)
private theorem p_25_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 0) i k = p_25_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_seedLimit_eq : p_25_17_16_0_0.seedLimit = (35548248772120855987483167 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0.history p_25_17_16_0_0_seedTab p_25_17_16_0_0_seedRun]; decide +kernel
private def p_25_17_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML102).getD i (fun _ => 0)
private theorem p_25_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 2) i k = p_25_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 2) p_25_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_pointLimit_eq : p_25_17_16_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 2) (fun _ => p_25_17_16_0_0.initialMass) p_25_17_16_0_0_pointTab p_25_17_16_0_0_pointRun]; decide +kernel
theorem p_25_17_16_0_0_valid : p_25_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_17_16_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_16_0_0

section Prof_p_25_17_1_0_0
def p_25_17_1_0_0 : Profile := ⟨HS51, ML115, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_17_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML98).getD i (fun _ => 0)
private theorem p_25_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 0) i k = p_25_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_seedLimit_eq : p_25_17_1_0_0.seedLimit = (35469634154142926108911167 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0.history p_25_17_1_0_0_seedTab p_25_17_1_0_0_seedRun]; decide +kernel
private def p_25_17_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML99).getD i (fun _ => 0)
private theorem p_25_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 2) i k = p_25_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 2) p_25_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_pointLimit_eq : p_25_17_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 2) (fun _ => p_25_17_1_0_0.initialMass) p_25_17_1_0_0_pointTab p_25_17_1_0_0_pointRun]; decide +kernel
theorem p_25_17_1_0_0_valid : p_25_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_17_1_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_1_0_0

section Prof_p_25_1_0_0_0
def p_25_1_0_0_0 : Profile := ⟨HS52, ML118, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_1_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML116).getD i (fun _ => 0)
private theorem p_25_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 0) i k = p_25_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_seedLimit_eq : p_25_1_0_0_0.seedLimit = (8893724108811941223294627 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0.history p_25_1_0_0_0_seedTab p_25_1_0_0_0_seedRun]; decide +kernel
private def p_25_1_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML117).getD i (fun _ => 0)
private theorem p_25_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 2) i k = p_25_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 2) p_25_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_pointLimit_eq : p_25_1_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 2) (fun _ => p_25_1_0_0_0.initialMass) p_25_1_0_0_0_pointTab p_25_1_0_0_0_pointRun]; decide +kernel
theorem p_25_1_0_0_0_valid : p_25_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_1_0_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_1_0_0_0

section Prof_p_25_24_16_0_0
def p_25_24_16_0_0 : Profile := ⟨HS53, ML119, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_25_24_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML104).getD i (fun _ => 0)
private theorem p_25_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 0) i k = p_25_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_seedLimit_eq : p_25_24_16_0_0.seedLimit = (41909212617744508980163 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0.history p_25_24_16_0_0_seedTab p_25_24_16_0_0_seedRun]; decide +kernel
private def p_25_24_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML105).getD i (fun _ => 0)
private theorem p_25_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 2) i k = p_25_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 2) p_25_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_pointLimit_eq : p_25_24_16_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 2) (fun _ => p_25_24_16_0_0.initialMass) p_25_24_16_0_0_pointTab p_25_24_16_0_0_pointRun]; decide +kernel
theorem p_25_24_16_0_0_valid : p_25_24_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_24_16_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_16_0_0

section Prof_p_25_24_24_0_0
def p_25_24_24_0_0 : Profile := ⟨HS54, ML120, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_25_24_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML104).getD i (fun _ => 0)
private theorem p_25_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 0) i k = p_25_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_seedLimit_eq : p_25_24_24_0_0.seedLimit = (4051725417080145238761031 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0.history p_25_24_24_0_0_seedTab p_25_24_24_0_0_seedRun]; decide +kernel
private def p_25_24_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML105).getD i (fun _ => 0)
private theorem p_25_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 2) i k = p_25_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 2) p_25_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_pointLimit_eq : p_25_24_24_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 2) (fun _ => p_25_24_24_0_0.initialMass) p_25_24_24_0_0_pointTab p_25_24_24_0_0_pointRun]; decide +kernel
theorem p_25_24_24_0_0_valid : p_25_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_24_24_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_24_0_0

section Prof_p_25_24_8_0_0
def p_25_24_8_0_0 : Profile := ⟨HS55, ML121, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_24_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML107).getD i (fun _ => 0)
private theorem p_25_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 0) i k = p_25_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_seedLimit_eq : p_25_24_8_0_0.seedLimit = (4051725417080145238761031 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0.history p_25_24_8_0_0_seedTab p_25_24_8_0_0_seedRun]; decide +kernel
private def p_25_24_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML108).getD i (fun _ => 0)
private theorem p_25_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 2) i k = p_25_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 2) p_25_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_pointLimit_eq : p_25_24_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 2) (fun _ => p_25_24_8_0_0.initialMass) p_25_24_8_0_0_pointTab p_25_24_8_0_0_pointRun]; decide +kernel
theorem p_25_24_8_0_0_valid : p_25_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_24_8_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_8_0_0

section Prof_p_25_25_0_0_0
def p_25_25_0_0_0 : Profile := ⟨HS56, ML122, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_25_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML107).getD i (fun _ => 0)
private theorem p_25_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 0) i k = p_25_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_seedLimit_eq : p_25_25_0_0_0.seedLimit = (41674446054242455269763 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0.history p_25_25_0_0_0_seedTab p_25_25_0_0_0_seedRun]; decide +kernel
private def p_25_25_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML108).getD i (fun _ => 0)
private theorem p_25_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 2) i k = p_25_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 2) p_25_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_pointLimit_eq : p_25_25_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 2) (fun _ => p_25_25_0_0_0.initialMass) p_25_25_0_0_0_pointTab p_25_25_0_0_0_pointRun]; decide +kernel
theorem p_25_25_0_0_0_valid : p_25_25_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_25_0_0_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_0_0_0

section Prof_p_25_25_24_0_0
def p_25_25_24_0_0 : Profile := ⟨HS57, ML123, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_25_25_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML104).getD i (fun _ => 0)
private theorem p_25_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 0) i k = p_25_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_seedLimit_eq : p_25_25_24_0_0.seedLimit = (4028483527293441921431431 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0.history p_25_25_24_0_0_seedTab p_25_25_24_0_0_seedRun]; decide +kernel
private def p_25_25_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML105).getD i (fun _ => 0)
private theorem p_25_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 2) i k = p_25_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 2) p_25_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_pointLimit_eq : p_25_25_24_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 2) (fun _ => p_25_25_24_0_0.initialMass) p_25_25_24_0_0_pointTab p_25_25_24_0_0_pointRun]; decide +kernel
theorem p_25_25_24_0_0_valid : p_25_25_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_25_24_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0

section Prof_p_25_25_8_0_0
def p_25_25_8_0_0 : Profile := ⟨HS58, ML124, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_25_25_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML107).getD i (fun _ => 0)
private theorem p_25_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 0) i k = p_25_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_seedLimit_eq : p_25_25_8_0_0.seedLimit = (4028483527293441921431431 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0.history p_25_25_8_0_0_seedTab p_25_25_8_0_0_seedRun]; decide +kernel
private def p_25_25_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML108).getD i (fun _ => 0)
private theorem p_25_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 2) i k = p_25_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 2) p_25_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_pointLimit_eq : p_25_25_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 2) (fun _ => p_25_25_8_0_0.initialMass) p_25_25_8_0_0_pointTab p_25_25_8_0_0_pointRun]; decide +kernel
theorem p_25_25_8_0_0_valid : p_25_25_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_25_8_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_8_0_0

section Prof_p_25_8_0_0_0
def p_25_8_0_0_0 : Profile := ⟨HS59, ML125, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_8_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML110).getD i (fun _ => 0)
private theorem p_25_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 0) i k = p_25_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_seedLimit_eq : p_25_8_0_0_0.seedLimit = (5242612288146557811833 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0.history p_25_8_0_0_0_seedTab p_25_8_0_0_0_seedRun]; decide +kernel
private def p_25_8_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML111).getD i (fun _ => 0)
private theorem p_25_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 2) i k = p_25_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 2) p_25_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_pointLimit_eq : p_25_8_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 2) (fun _ => p_25_8_0_0_0.initialMass) p_25_8_0_0_0_pointTab p_25_8_0_0_0_pointRun]; decide +kernel
theorem p_25_8_0_0_0_valid : p_25_8_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_8_0_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_0_0_0

section Prof_p_25_8_8_0_0
def p_25_8_8_0_0 : Profile := ⟨HS60, ML126, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_8_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML110).getD i (fun _ => 0)
private theorem p_25_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 0) i k = p_25_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_seedLimit_eq : p_25_8_8_0_0.seedLimit = (405486230013551263669663 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0.history p_25_8_8_0_0_seedTab p_25_8_8_0_0_seedRun]; decide +kernel
private def p_25_8_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML111).getD i (fun _ => 0)
private theorem p_25_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 2) i k = p_25_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 2) p_25_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_pointLimit_eq : p_25_8_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 2) (fun _ => p_25_8_8_0_0.initialMass) p_25_8_8_0_0_pointTab p_25_8_8_0_0_pointRun]; decide +kernel
theorem p_25_8_8_0_0_valid : p_25_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_8_8_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_8_0_0

section Prof_p_25_9_0_0_0
def p_25_9_0_0_0 : Profile := ⟨HS61, ML127, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_9_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML110).getD i (fun _ => 0)
private theorem p_25_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 0) i k = p_25_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_seedLimit_eq : p_25_9_0_0_0.seedLimit = (5213266467708801098033 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0.history p_25_9_0_0_0_seedTab p_25_9_0_0_0_seedRun]; decide +kernel
private def p_25_9_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML111).getD i (fun _ => 0)
private theorem p_25_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 2) i k = p_25_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 2) p_25_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_pointLimit_eq : p_25_9_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 2) (fun _ => p_25_9_0_0_0.initialMass) p_25_9_0_0_0_pointTab p_25_9_0_0_0_pointRun]; decide +kernel
theorem p_25_9_0_0_0_valid : p_25_9_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_9_0_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_0_0_0

section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile := ⟨HS62, ML128, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML110).getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = (403162041034880931936703 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]; decide +kernel
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML111).getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]; decide +kernel
theorem p_25_9_8_0_0_valid : p_25_9_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_9_8_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_8_0_0

section Prof_p_25_9_9_0_0
def p_25_9_9_0_0 : Profile := ⟨HS63, ML129, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_25_9_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML110).getD i (fun _ => 0)
private theorem p_25_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 0) i k = p_25_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_seedLimit_eq : p_25_9_9_0_0.seedLimit = (402236613308386870345903 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0.history p_25_9_9_0_0_seedTab p_25_9_9_0_0_seedRun]; decide +kernel
private def p_25_9_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML111).getD i (fun _ => 0)
private theorem p_25_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 2) i k = p_25_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 2) p_25_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_pointLimit_eq : p_25_9_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 2) (fun _ => p_25_9_9_0_0.initialMass) p_25_9_9_0_0_pointTab p_25_9_9_0_0_pointRun]; decide +kernel
theorem p_25_9_9_0_0_valid : p_25_9_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_25_9_9_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_9_0_0

section Prof_p_26_0_0_0_0
def p_26_0_0_0_0 : Profile := ⟨HS64, ML132, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_26_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML130).getD i (fun _ => 0)
private theorem p_26_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 0) i k = p_26_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_seedLimit_eq : p_26_0_0_0_0.seedLimit = (8379911501376125940473427 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0.history p_26_0_0_0_0_seedTab p_26_0_0_0_0_seedRun]; decide +kernel
private def p_26_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML131).getD i (fun _ => 0)
private theorem p_26_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 2) i k = p_26_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 2) p_26_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_pointLimit_eq : p_26_0_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 2) (fun _ => p_26_0_0_0_0.initialMass) p_26_0_0_0_0_pointTab p_26_0_0_0_0_pointRun]; decide +kernel
theorem p_26_0_0_0_0_valid : p_26_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_0_0_0_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_0_0_0_0

section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS65, ML135, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML133).getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = (3786545605123902263884231 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML134).getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
theorem p_26_24_24_0_0_valid : p_26_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_24_24_0_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_24_24_0_0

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

section Prof_p_26_2_0_0_0
def p_26_2_0_0_0 : Profile := ⟨HS66, ML138, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_26_2_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML136).getD i (fun _ => 0)
private theorem p_26_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 0) i k = p_26_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_seedLimit_eq : p_26_2_0_0_0.seedLimit = (7870357433082352550768427 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0.history p_26_2_0_0_0_seedTab p_26_2_0_0_0_seedRun]; decide +kernel
private def p_26_2_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML137).getD i (fun _ => 0)
private theorem p_26_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 2) i k = p_26_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 2) p_26_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_pointLimit_eq : p_26_2_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 2) (fun _ => p_26_2_0_0_0.initialMass) p_26_2_0_0_0_pointTab p_26_2_0_0_0_pointRun]; decide +kernel
theorem p_26_2_0_0_0_valid : p_26_2_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_26_2_0_0_0 W45 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_2_0_0_0

section Prof_p_27_0_0_0_0
def p_27_0_0_0_0 : Profile := ⟨HS67, ML139, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML130).getD i (fun _ => 0)
private theorem p_27_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 0) i k = p_27_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_seedLimit_eq : p_27_0_0_0_0.seedLimit = (8322883684236398118722427 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0.history p_27_0_0_0_0_seedTab p_27_0_0_0_0_seedRun]; decide +kernel
private def p_27_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML131).getD i (fun _ => 0)
private theorem p_27_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 2) i k = p_27_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 2) p_27_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_pointLimit_eq : p_27_0_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 2) (fun _ => p_27_0_0_0_0.initialMass) p_27_0_0_0_0_pointTab p_27_0_0_0_0_pointRun]; decide +kernel
theorem p_27_0_0_0_0_valid : p_27_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_0_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_0_0_0_0

section Prof_p_27_10_10_0_0
def p_27_10_10_0_0 : Profile := ⟨HS68, ML142, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_10_10_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML140).getD i (fun _ => 0)
private theorem p_27_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 0) i k = p_27_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_seedLimit_eq : p_27_10_10_0_0.seedLimit = (330740304162880720623943 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0.history p_27_10_10_0_0_seedTab p_27_10_10_0_0_seedRun]; decide +kernel
private def p_27_10_10_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML141).getD i (fun _ => 0)
private theorem p_27_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 2) i k = p_27_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 2) p_27_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_pointLimit_eq : p_27_10_10_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 2) (fun _ => p_27_10_10_0_0.initialMass) p_27_10_10_0_0_pointTab p_27_10_10_0_0_pointRun]; decide +kernel
theorem p_27_10_10_0_0_valid : p_27_10_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_10_10_0_0 W47 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_10_0_0

section Prof_p_27_10_8_0_0
def p_27_10_8_0_0 : Profile := ⟨HS69, ML145, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_10_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML143).getD i (fun _ => 0)
private theorem p_27_10_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 0) i k = p_27_10_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_seedLimit_eq : p_27_10_8_0_0.seedLimit = (352289720086456516748383 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0.history p_27_10_8_0_0_seedTab p_27_10_8_0_0_seedRun]; decide +kernel
private def p_27_10_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML144).getD i (fun _ => 0)
private theorem p_27_10_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 2) i k = p_27_10_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 2) p_27_10_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_pointLimit_eq : p_27_10_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 2) (fun _ => p_27_10_8_0_0.initialMass) p_27_10_8_0_0_pointTab p_27_10_8_0_0_pointRun]; decide +kernel
theorem p_27_10_8_0_0_valid : p_27_10_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_10_8_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_8_0_0

section Prof_p_27_11_8_0_0
def p_27_11_8_0_0 : Profile := ⟨HS70, ML146, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_11_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML143).getD i (fun _ => 0)
private theorem p_27_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 0) i k = p_27_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_seedLimit_eq : p_27_11_8_0_0.seedLimit = (349965531107786185015423 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0.history p_27_11_8_0_0_seedTab p_27_11_8_0_0_seedRun]; decide +kernel
private def p_27_11_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML144).getD i (fun _ => 0)
private theorem p_27_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 2) i k = p_27_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 2) p_27_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_pointLimit_eq : p_27_11_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 2) (fun _ => p_27_11_8_0_0.initialMass) p_27_11_8_0_0_pointTab p_27_11_8_0_0_pointRun]; decide +kernel
theorem p_27_11_8_0_0_valid : p_27_11_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_11_8_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_8_0_0

section Prof_p_27_11_9_0_0
def p_27_11_9_0_0 : Profile := ⟨HS71, ML147, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_11_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML143).getD i (fun _ => 0)
private theorem p_27_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 0) i k = p_27_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_seedLimit_eq : p_27_11_9_0_0.seedLimit = (349040103381292123424623 / 305004952472220 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 0) p_27_11_9_0_0.history p_27_11_9_0_0_seedTab p_27_11_9_0_0_seedRun]; decide +kernel
private def p_27_11_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML144).getD i (fun _ => 0)
private theorem p_27_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_9_0_0.cutWeight 2) i k = p_27_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_9_0_0.cutWeight 2) p_27_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_9_0_0_pointLimit_eq : p_27_11_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_9_0_0.cutWeight 2) (fun _ => p_27_11_9_0_0.initialMass) p_27_11_9_0_0_pointTab p_27_11_9_0_0_pointRun]; decide +kernel
theorem p_27_11_9_0_0_valid : p_27_11_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_11_9_0_0 W48 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_9_0_0

section Prof_p_27_16_0_0_0
def p_27_16_0_0_0 : Profile := ⟨HS72, ML150, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_16_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML148).getD i (fun _ => 0)
private theorem p_27_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 0) i k = p_27_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_seedLimit_eq : p_27_16_0_0_0.seedLimit = (33264887073818683569194367 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 0) p_27_16_0_0_0.history p_27_16_0_0_0_seedTab p_27_16_0_0_0_seedRun]; decide +kernel
private def p_27_16_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML149).getD i (fun _ => 0)
private theorem p_27_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_0_0_0.cutWeight 2) i k = p_27_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_0_0_0.cutWeight 2) p_27_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_0_0_0_pointLimit_eq : p_27_16_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_0_0_0.cutWeight 2) (fun _ => p_27_16_0_0_0.initialMass) p_27_16_0_0_0_pointTab p_27_16_0_0_0_pointRun]; decide +kernel
theorem p_27_16_0_0_0_valid : p_27_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_16_0_0_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_0_0_0

section Prof_p_27_16_16_0_0
def p_27_16_16_0_0 : Profile := ⟨HS73, ML153, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_16_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML151).getD i (fun _ => 0)
private theorem p_27_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 0) i k = p_27_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_seedLimit_eq : p_27_16_16_0_0.seedLimit = (33264887073818683569194367 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 0) p_27_16_16_0_0.history p_27_16_16_0_0_seedTab p_27_16_16_0_0_seedRun]; decide +kernel
private def p_27_16_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML152).getD i (fun _ => 0)
private theorem p_27_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_16_16_0_0.cutWeight 2) i k = p_27_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_16_16_0_0.cutWeight 2) p_27_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_16_16_0_0_pointLimit_eq : p_27_16_16_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_16_16_0_0.cutWeight 2) (fun _ => p_27_16_16_0_0.initialMass) p_27_16_16_0_0_pointTab p_27_16_16_0_0_pointRun]; decide +kernel
theorem p_27_16_16_0_0_valid : p_27_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_16_16_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_16_16_0_0

section Prof_p_27_17_0_0_0
def p_27_17_0_0_0 : Profile := ⟨HS74, ML154, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_17_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML148).getD i (fun _ => 0)
private theorem p_27_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 0) i k = p_27_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_seedLimit_eq : p_27_17_0_0_0.seedLimit = (33067448393913456398747967 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 0) p_27_17_0_0_0.history p_27_17_0_0_0_seedTab p_27_17_0_0_0_seedRun]; decide +kernel
private def p_27_17_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML149).getD i (fun _ => 0)
private theorem p_27_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_0_0_0.cutWeight 2) i k = p_27_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_0_0_0.cutWeight 2) p_27_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_0_0_0_pointLimit_eq : p_27_17_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_0_0_0.cutWeight 2) (fun _ => p_27_17_0_0_0.initialMass) p_27_17_0_0_0_pointTab p_27_17_0_0_0_pointRun]; decide +kernel
theorem p_27_17_0_0_0_valid : p_27_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_17_0_0_0 W49 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_0_0_0

section Prof_p_27_17_16_0_0
def p_27_17_16_0_0 : Profile := ⟨HS75, ML155, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_17_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML151).getD i (fun _ => 0)
private theorem p_27_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 0) i k = p_27_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_seedLimit_eq : p_27_17_16_0_0.seedLimit = (33067448393913456398747967 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 0) p_27_17_16_0_0.history p_27_17_16_0_0_seedTab p_27_17_16_0_0_seedRun]; decide +kernel
private def p_27_17_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML152).getD i (fun _ => 0)
private theorem p_27_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_16_0_0.cutWeight 2) i k = p_27_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_16_0_0.cutWeight 2) p_27_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_16_0_0_pointLimit_eq : p_27_17_16_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_16_0_0.cutWeight 2) (fun _ => p_27_17_16_0_0.initialMass) p_27_17_16_0_0_pointTab p_27_17_16_0_0_pointRun]; decide +kernel
theorem p_27_17_16_0_0_valid : p_27_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_17_16_0_0 W50 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_16_0_0

section Prof_p_27_17_17_0_0
def p_27_17_17_0_0 : Profile := ⟨HS76, ML156, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_17_17_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML151).getD i (fun _ => 0)
private theorem p_27_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 0) i k = p_27_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_seedLimit_eq : p_27_17_17_0_0.seedLimit = (32988833775935526520175967 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 0) p_27_17_17_0_0.history p_27_17_17_0_0_seedTab p_27_17_17_0_0_seedRun]; decide +kernel
private def p_27_17_17_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML152).getD i (fun _ => 0)
private theorem p_27_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_17_0_0.cutWeight 2) i k = p_27_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_17_0_0.cutWeight 2) p_27_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_17_0_0_pointLimit_eq : p_27_17_17_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_17_0_0.cutWeight 2) (fun _ => p_27_17_17_0_0.initialMass) p_27_17_17_0_0_pointTab p_27_17_17_0_0_pointRun]; decide +kernel
theorem p_27_17_17_0_0_valid : p_27_17_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_17_17_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_17_0_0

section Prof_p_27_17_1_0_0
def p_27_17_1_0_0 : Profile := ⟨HS77, ML157, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_17_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML148).getD i (fun _ => 0)
private theorem p_27_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 0) i k = p_27_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_seedLimit_eq : p_27_17_1_0_0.seedLimit = (32988833775935526520175967 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 0) p_27_17_1_0_0.history p_27_17_1_0_0_seedTab p_27_17_1_0_0_seedRun]; decide +kernel
private def p_27_17_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML149).getD i (fun _ => 0)
private theorem p_27_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_17_1_0_0.cutWeight 2) i k = p_27_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_17_1_0_0.cutWeight 2) p_27_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_17_1_0_0_pointLimit_eq : p_27_17_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_17_1_0_0.cutWeight 2) (fun _ => p_27_17_1_0_0.initialMass) p_27_17_1_0_0_pointTab p_27_17_1_0_0_pointRun]; decide +kernel
theorem p_27_17_1_0_0_valid : p_27_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_17_1_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_17_1_0_0

section Prof_p_27_1_0_0_0
def p_27_1_0_0_0 : Profile := ⟨HS78, ML158, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_1_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML130).getD i (fun _ => 0)
private theorem p_27_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 0) i k = p_27_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_seedLimit_eq : p_27_1_0_0_0.seedLimit = (8273524014260091326110827 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 0) p_27_1_0_0_0.history p_27_1_0_0_0_seedTab p_27_1_0_0_0_seedRun]; decide +kernel
private def p_27_1_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML131).getD i (fun _ => 0)
private theorem p_27_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_0_0_0.cutWeight 2) i k = p_27_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_0_0_0.cutWeight 2) p_27_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_0_0_0_pointLimit_eq : p_27_1_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_0_0_0.cutWeight 2) (fun _ => p_27_1_0_0_0.initialMass) p_27_1_0_0_0_pointTab p_27_1_0_0_0_pointRun]; decide +kernel
theorem p_27_1_0_0_0_valid : p_27_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_1_0_0_0 W46 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_0_0_0

section Prof_p_27_1_1_0_0
def p_27_1_1_0_0 : Profile := ⟨HS79, ML159, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_1_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML130).getD i (fun _ => 0)
private theorem p_27_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 0) i k = p_27_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_seedLimit_eq : p_27_1_1_0_0.seedLimit = (8253870359765608856467827 / 6477504167402450 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 0) p_27_1_1_0_0.history p_27_1_1_0_0_seedTab p_27_1_1_0_0_seedRun]; decide +kernel
private def p_27_1_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML131).getD i (fun _ => 0)
private theorem p_27_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_1_1_0_0.cutWeight 2) i k = p_27_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_1_1_0_0.cutWeight 2) p_27_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_1_1_0_0_pointLimit_eq : p_27_1_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_1_1_0_0.cutWeight 2) (fun _ => p_27_1_1_0_0.initialMass) p_27_1_1_0_0_pointTab p_27_1_1_0_0_pointRun]; decide +kernel
theorem p_27_1_1_0_0_valid : p_27_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_1_1_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_1_1_0_0

section Prof_p_27_24_0_0_0
def p_27_24_0_0_0 : Profile := ⟨HS80, ML162, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_24_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML160).getD i (fun _ => 0)
private theorem p_27_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 0) i k = p_27_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_seedLimit_eq : p_27_24_0_0_0.seedLimit = (38959390527129289492963 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 0) p_27_24_0_0_0.history p_27_24_0_0_0_seedTab p_27_24_0_0_0_seedRun]; decide +kernel
private def p_27_24_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML161).getD i (fun _ => 0)
private theorem p_27_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_0_0_0.cutWeight 2) i k = p_27_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_0_0_0.cutWeight 2) p_27_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_0_0_0_pointLimit_eq : p_27_24_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_0_0_0.cutWeight 2) (fun _ => p_27_24_0_0_0.initialMass) p_27_24_0_0_0_pointTab p_27_24_0_0_0_pointRun]; decide +kernel
theorem p_27_24_0_0_0_valid : p_27_24_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_24_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_0_0_0

section Prof_p_27_24_16_0_0
def p_27_24_16_0_0 : Profile := ⟨HS81, ML163, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_24_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML133).getD i (fun _ => 0)
private theorem p_27_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 0) i k = p_27_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_seedLimit_eq : p_27_24_16_0_0.seedLimit = (38959390527129289492963 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 0) p_27_24_16_0_0.history p_27_24_16_0_0_seedTab p_27_24_16_0_0_seedRun]; decide +kernel
private def p_27_24_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML134).getD i (fun _ => 0)
private theorem p_27_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_16_0_0.cutWeight 2) i k = p_27_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_16_0_0.cutWeight 2) p_27_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_16_0_0_pointLimit_eq : p_27_24_16_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_16_0_0.cutWeight 2) (fun _ => p_27_24_16_0_0.initialMass) p_27_24_16_0_0_pointTab p_27_24_16_0_0_pointRun]; decide +kernel
theorem p_27_24_16_0_0_valid : p_27_24_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_24_16_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_16_0_0

section Prof_p_27_24_24_0_0
def p_27_24_24_0_0 : Profile := ⟨HS82, ML164, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_24_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML133).getD i (fun _ => 0)
private theorem p_27_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 0) i k = p_27_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_seedLimit_eq : p_27_24_24_0_0.seedLimit = (3759693030109238509528231 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 0) p_27_24_24_0_0.history p_27_24_24_0_0_seedTab p_27_24_24_0_0_seedRun]; decide +kernel
private def p_27_24_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML134).getD i (fun _ => 0)
private theorem p_27_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_24_0_0.cutWeight 2) i k = p_27_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_24_0_0.cutWeight 2) p_27_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_24_0_0_pointLimit_eq : p_27_24_24_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_24_0_0.cutWeight 2) (fun _ => p_27_24_24_0_0.initialMass) p_27_24_24_0_0_pointTab p_27_24_24_0_0_pointRun]; decide +kernel
theorem p_27_24_24_0_0_valid : p_27_24_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_24_24_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_24_0_0

section Prof_p_27_24_8_0_0
def p_27_24_8_0_0 : Profile := ⟨HS83, ML165, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_24_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML160).getD i (fun _ => 0)
private theorem p_27_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 0) i k = p_27_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_seedLimit_eq : p_27_24_8_0_0.seedLimit = (3759693030109238509528231 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 0) p_27_24_8_0_0.history p_27_24_8_0_0_seedTab p_27_24_8_0_0_seedRun]; decide +kernel
private def p_27_24_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML161).getD i (fun _ => 0)
private theorem p_27_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_24_8_0_0.cutWeight 2) i k = p_27_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_24_8_0_0.cutWeight 2) p_27_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_24_8_0_0_pointLimit_eq : p_27_24_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_24_8_0_0.cutWeight 2) (fun _ => p_27_24_8_0_0.initialMass) p_27_24_8_0_0_pointTab p_27_24_8_0_0_pointRun]; decide +kernel
theorem p_27_24_8_0_0_valid : p_27_24_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_24_8_0_0 W57 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_24_8_0_0

section Prof_p_27_25_0_0_0
def p_27_25_0_0_0 : Profile := ⟨HS84, ML166, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_25_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML160).getD i (fun _ => 0)
private theorem p_27_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 0) i k = p_27_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_seedLimit_eq : p_27_25_0_0_0.seedLimit = (38724623963627235782563 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 0) p_27_25_0_0_0.history p_27_25_0_0_0_seedTab p_27_25_0_0_0_seedRun]; decide +kernel
private def p_27_25_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML161).getD i (fun _ => 0)
private theorem p_27_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_0_0_0.cutWeight 2) i k = p_27_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_0_0_0.cutWeight 2) p_27_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_0_0_0_pointLimit_eq : p_27_25_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_0_0_0.cutWeight 2) (fun _ => p_27_25_0_0_0.initialMass) p_27_25_0_0_0_pointTab p_27_25_0_0_0_pointRun]; decide +kernel
theorem p_27_25_0_0_0_valid : p_27_25_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_0_0_0 W54 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_0_0_0

section Prof_p_27_25_17_0_0
def p_27_25_17_0_0 : Profile := ⟨HS85, ML167, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_25_17_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML133).getD i (fun _ => 0)
private theorem p_27_25_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 0) i k = p_27_25_17_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_seedLimit_eq : p_27_25_17_0_0.seedLimit = (38631146415496522490563 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 0) p_27_25_17_0_0.history p_27_25_17_0_0_seedTab p_27_25_17_0_0_seedRun]; decide +kernel
private def p_27_25_17_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML134).getD i (fun _ => 0)
private theorem p_27_25_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_17_0_0.cutWeight 2) i k = p_27_25_17_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_17_0_0.cutWeight 2) p_27_25_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_17_0_0_pointLimit_eq : p_27_25_17_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_17_0_0.cutWeight 2) (fun _ => p_27_25_17_0_0.initialMass) p_27_25_17_0_0_pointTab p_27_25_17_0_0_pointRun]; decide +kernel
theorem p_27_25_17_0_0_valid : p_27_25_17_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_17_0_0 W58 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_17_0_0

section Prof_p_27_25_1_0_0
def p_27_25_1_0_0 : Profile := ⟨HS86, ML168, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_25_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML160).getD i (fun _ => 0)
private theorem p_27_25_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 0) i k = p_27_25_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_seedLimit_eq : p_27_25_1_0_0.seedLimit = (38631146415496522490563 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 0) p_27_25_1_0_0.history p_27_25_1_0_0_seedTab p_27_25_1_0_0_seedRun]; decide +kernel
private def p_27_25_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML161).getD i (fun _ => 0)
private theorem p_27_25_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_1_0_0.cutWeight 2) i k = p_27_25_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_1_0_0.cutWeight 2) p_27_25_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_1_0_0_pointLimit_eq : p_27_25_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_1_0_0.cutWeight 2) (fun _ => p_27_25_1_0_0.initialMass) p_27_25_1_0_0_pointTab p_27_25_1_0_0_pointRun]; decide +kernel
theorem p_27_25_1_0_0_valid : p_27_25_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_1_0_0 W59 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_1_0_0

section Prof_p_27_25_24_0_0
def p_27_25_24_0_0 : Profile := ⟨HS87, ML169, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_25_24_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML133).getD i (fun _ => 0)
private theorem p_27_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 0) i k = p_27_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_seedLimit_eq : p_27_25_24_0_0.seedLimit = (3736451140322535192198631 / 3050049524722200 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 0) p_27_25_24_0_0.history p_27_25_24_0_0_seedTab p_27_25_24_0_0_seedRun]; decide +kernel
private def p_27_25_24_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML134).getD i (fun _ => 0)
private theorem p_27_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_24_0_0.cutWeight 2) i k = p_27_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_24_0_0.cutWeight 2) p_27_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_24_0_0_pointLimit_eq : p_27_25_24_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_24_0_0.cutWeight 2) (fun _ => p_27_25_24_0_0.initialMass) p_27_25_24_0_0_pointTab p_27_25_24_0_0_pointRun]; decide +kernel
theorem p_27_25_24_0_0_valid : p_27_25_24_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_27_25_24_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_24_0_0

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

namespace p_24_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571344395556,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3],
![795197184881,82177214493,10669833305,576862094],
![2804064175,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,390275264461,71767643884,1595683629],
![4480587730520,0,0,0],
![0,0,0,159090973],
![42336613645762,690251452547,51245516602,0],
![21289714892645,204067972333,3845625031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2024312519333,131149970987,21358194357,397482534]
  | some i => match i.val with
    | 1 => ![440665989387,119794491253,19166807545,406539177]
    | 3 => ![440665989387,119794491253,19166807545,406539177]
    | 4 => ![440665989387,119794491253,19166807545,406539177]
    | 5 => ![1844718760401,110343053320,19136787078,446824733]
    | 7 => ![1867562907114,110343053320,19136787078,446824733]
    | 9 => ![1690487980402,110343053320,20581298083,480368293]
    | 10 => ![2018624348252,110343053320,19136787078,446824733]
    | 12 => ![1924183084584,111694281131,22344350516,418123660]
    | 13 => ![2435056396894,110343053320,19136787078,446824733]
    | 15 => ![1949398356482,110343053320,19136787078,446824733]
    | 16 => ![2202128909671,114799990513,22788987277,370881480]
    | 17 => ![2103047202280,110343053320,19136787078,446824733]
    | 18 => ![2439752609215,117731644365,26841490105,338380415]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,123213798,119726616,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,123213798,119726616,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213799,119726616,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920450,128920450,139618808,128920450,128920450,156591633,107168382,178204269,178204269,178204269,178204269,107168382,107168382,107168382,107168382,77313856,123213798,119726616,156348149,174072210],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,2461269,3682279,2136795,2136795,2136795,2136795,3682279,3682279,3682279,3682279,5179791,3178814,3276453,2465324,2186703]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985281,123985280,123985281,123985281,128920450,128920450,139618808,128920450,128920450,157705592,107168382,179471976,179471976,170456466,179471976,107168382,107168382,107168382,107168382,77669459,123213798,119726616,156417121,174072210],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,2442718,3682279,2121483,2121483,2230374,2121483,3682279,3682279,3682279,3682279,5155192,3178814,3276453,2464175,2186703]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482,112229483,112229483,112229483,112229483,125517126,125517126,150160366,125517126,125517126,149070833,107168383,169645455,169645455,169645455,169645455,107168382,107168383,107168383,107168383,74913038,123213798,121429674,155882489,174072210],[3506301,3506301,3506301,3506301,3506301,3114322,3114322,2568370,3114322,3114322,2586515,3682279,2243880,2243880,2243880,2243880,3682279,3682279,3682279,3682279,5345868,3178814,3228768,2473078,2186703]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139618808,128920451,128920451,165071844,107168382,170456466,187854911,187854911,170456466,107168382,107168382,107168382,107168382,80020942,123213798,119726616,156873212,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2320046,3682279,2230374,2020232,2020232,2230374,3682279,3682279,3682279,3682279,4992528,3178814,3276453,2456580,2186703]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223,127744223,127744223,127744223,127744223,138485699,138485699,163023574,138485699,138485699,160466576,118702385,182614028,182614028,182614028,182614028,118702385,118702385,118702385,118702385,78550830,124557068,123507810,156588071,174072210],[3051965,3051965,3051965,3051965,3051965,2807687,2807687,2354156,2807687,2807687,2396738,3305131,2083533,2083533,2083533,2083533,3305131,3305131,3305131,3305131,5094223,3141203,3170582,2461328,2186703]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,185378446,107168382,201302772,201302772,170456466,201302772,107168382,107168382,107168382,107168382,86503293,123213798,119726616,158130521,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2050144,3682279,1857807,1857807,2230374,1857807,3682279,3682279,3682279,3682279,4603269,3178814,3276453,2435641,2186703]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920450,128920450,139618808,128920450,128920450,161696154,107168382,184013311,170456466,184013311,184013311,107168382,107168382,107168382,107168382,78943341,123213798,119726616,156664202,174072210],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,2376262,3682279,2066632,2230374,2066632,2066632,3682279,3682279,3682279,3682279,5067071,3178814,3276453,2460060,2186703]⟩,
⟨48940,114747567969,10334218632,0,0,0,0,[146196702,146196702,146196702,146196702,146196702,153909889,153909889,166267618,153909889,153909889,174020119,120301069,198038219,198038219,198038219,198038219,120301069,120301069,120301069,120301069,82877444,127644486,124031907,157427256,174072210],[2638351,2638351,2638351,2638351,2638351,2505929,2505929,2300132,2505929,2505929,2187332,3260369,1897237,1897237,1897237,1897237,3260369,3260369,3260369,3260369,4818920,3054757,3155907,2447353,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,169188586,107168383,192539842,170456466,192539842,192539842,107168383,107168383,107168383,107168383,81335104,123213798,119726616,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2251489,3682279,1963647,2230374,1963647,1963647,3682279,3682279,3682279,3682279,4910652,3178814,3276453,2452335,2186703]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272,161972272,161972272,161972272,161972272,167096486,167096486,195834647,167096486,167096486,185607443,134871871,170456466,170456466,211224815,211224815,134871871,134871871,134871871,134871871,86576394,130131824,128808655,158144700,174072210],[2371664,2371664,2371664,2371664,2371664,2286329,2286329,1923852,2286329,2286329,2047378,2887048,2230374,2230374,1769866,1769866,2887048,2887048,2887048,2887048,4598922,2991141,3022161,2435405,2186703]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683,134391683,134391683,134391683,134391683,144042225,144042225,155607660,144042225,144042225,165349206,115047780,170456466,188170555,188170555,188170555,115047780,115047780,115047780,115047780,80109482,125872139,122309720,156890385,174072210],[2897593,2897593,2897593,2897593,2897593,2685664,2685664,2477655,2685664,2685664,2315427,3408308,2230374,2016420,2016420,2016420,3408308,3408308,3408308,3408308,4986404,3104382,3204128,2456294,2186703]⟩]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg mn ≤ 121439162957788687 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 ![5000000000000,1490000000000,0,0] 121439162957788687 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_0_0_0 121439162957788687 ≤ 124008817380641445 := by decide +kernel
end p_24_16_0_0_0_v

namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571344395556,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![795197184881,9001868098,6271891750,576862094],
![2804053127,73175346397,4397941555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,236622492441,0,1595683629],
![4480587730519,153652772021,71767643884,0],
![0,0,0,159090973],
![40248199498351,706090231946,23586317805,0],
![20479979760057,190865668444,25234789304,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2024312530381,131149970987,21358194357,397482534]
  | some i => match i.val with
    | 1 => ![440666000435,119794491253,19166807545,406539177]
    | 3 => ![440666000435,119794491253,19166807545,406539177]
    | 4 => ![440666000435,119794491253,19166807545,406539177]
    | 5 => ![1844718776387,110343053320,19136787102,446824734]
    | 7 => ![1867562923098,110343053320,19136787102,446824734]
    | 9 => ![1690487996387,110343053320,20581281941,480368293]
    | 10 => ![2018624364237,110343053320,19136787102,446824734]
    | 12 => ![1924183100569,111694281131,22344334375,418123660]
    | 13 => ![2435056412879,110343053320,19136787102,446824734]
    | 15 => ![1949398372467,110343053320,19136787102,446824734]
    | 16 => ![2202128920719,114799990513,22788987277,370881480]
    | 17 => ![2103047218265,110343053320,19136787102,446824734]
    | 18 => ![2439752625200,117731644365,26841473964,338380415]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,123213799,119726616,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,97317394,97317394,116424077,97317394,97317394,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5098210,5098210,5098210,5098210,5098210,4074469,4074469,3368922,4074469,4074469,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618808,128920451,128920451,156591633,107168382,178204269,178204269,178204269,178204269,107168382,107168382,107168382,107168382,77313856,123213798,119726616,150042722,167105505],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,2461269,3682279,2136795,2136795,2136795,2136795,3682279,3682279,3682279,3682279,5179791,3178814,3276453,2570330,2286179]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920451,128920451,139618808,128920451,128920451,157705592,107168382,179471976,179471976,170456466,170456466,107168382,107168382,107168382,107168382,77669459,123213798,119726616,150111694,167105505],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,2442718,3682279,2121483,2121483,2230374,2230374,3682279,3682279,3682279,3682279,5155192,3178814,3276453,2569181,2286179]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229483,112229482,112229483,112229483,112229483,125517126,125517126,150160366,125517126,125517126,149070833,107168383,169645455,169645455,169645455,169645455,107168383,107168383,107168383,107168383,74913038,123213799,121429674,149577062,167105505],[3506301,3506301,3506301,3506301,3506301,3114322,3114322,2568370,3114322,3114322,2586515,3682279,2243880,2243880,2243880,2243880,3682279,3682279,3682279,3682279,5345868,3178814,3228768,2578084,2286179]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,165071844,107168382,170456466,170456466,187854911,187854911,107168382,107168382,107168382,107168382,80020942,123213798,119726616,150567785,167105505],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2320046,3682279,2230374,2230374,2020232,2020232,3682279,3682279,3682279,3682279,4992528,3178814,3276453,2561586,2286179]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223,127744223,127744223,127744223,127744223,138485699,138485699,163023574,138485699,138485699,160466576,118702385,170456466,182614028,182614028,182614028,118702385,118702385,118702385,118702385,78550830,124557068,123507810,150282644,167105505],[3051965,3051965,3051965,3051965,3051965,2807687,2807687,2354156,2807687,2807687,2396738,3305131,2230374,2083533,2083533,2083533,3305131,3305131,3305131,3305131,5094223,3141203,3170582,2566334,2286179]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,185378446,107168382,201302772,170456466,201302772,201302772,107168382,107168382,107168382,107168382,86503293,123213798,119726616,151825094,167105505],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2050144,3682279,1857807,2230374,1857807,1857807,3682279,3682279,3682279,3682279,4603269,3178814,3276453,2540647,2286179]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618809,128920451,128920451,161696154,107168383,170456466,184013311,170456466,184013311,107168383,107168383,107168383,107168383,78943341,123213799,119726616,150358775,167105505],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,2376262,3682279,2230374,2066632,2230374,2066632,3682279,3682279,3682279,3682279,5067071,3178814,3276453,2565066,2286179]⟩,
⟨48940,114747567969,10334218632,0,0,0,0,[146196702,146196702,146196702,146196702,146196702,153909889,153909889,166267618,153909889,153909889,174020119,120301069,198038219,170456466,198038219,198038219,120301069,120301069,120301069,120301069,82877444,127644486,124031907,151121829,167105505],[2638351,2638351,2638351,2638351,2638351,2505929,2505929,2300132,2505929,2505929,2187332,3260369,1897237,2230374,1897237,1897237,3260369,3260369,3260369,3260369,4818920,3054757,3155907,2552359,2286179]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,169188586,107168383,170456466,192539842,192539842,192539842,107168382,107168383,107168383,107168383,81335104,123213798,119726616,150822678,167105505],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2251489,3682279,2230374,1963647,1963647,1963647,3682279,3682279,3682279,3682279,4910652,3178814,3276453,2557341,2286179]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272,161972272,161972272,161972272,161972272,167096486,167096486,195834647,167096486,167096486,185607443,134871871,170456466,211224815,211224815,211224815,134871871,134871871,134871871,134871871,86576394,130131824,128808655,151839273,167105505],[2371664,2371664,2371664,2371664,2371664,2286329,2286329,1923852,2286329,2286329,2047378,2887048,2230374,1769866,1769866,1769866,2887048,2887048,2887048,2887048,4598922,2991141,3022161,2540411,2286179]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683,134391683,134391683,134391683,134391683,144042225,144042225,155607660,144042225,144042225,165349206,115047780,188170555,188170555,188170555,188170555,115047780,115047780,115047780,115047780,80109482,125872139,122309720,150584958,167105505],[2897593,2897593,2897593,2897593,2897593,2685664,2685664,2477655,2685664,2685664,2315427,3408308,2016420,2016420,2016420,2016420,3408308,3408308,3408308,3408308,4986404,3104382,3204128,2561300,2286179]⟩]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg mn ≤ 119376540354671156 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 ![5000000000000,1490000000000,0,0] 119376540354671156 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_16_16_0_0 119376540354671156 ≤ 121968149221126004 := by decide +kernel
end p_24_16_16_0_0_v

namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571344395556,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4134841618,957128636,707472286],
![0,37005391891,6462185818,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2123493299840,314933059237,58649791649,2189199992],
![3492077870855,102416809436,0,0],
![0,0,0,0],
![41663864952020,720052608720,61435337955,0],
![20482783813183,190865668445,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2024312530381,131149970987,21358194357,397482534]
  | some i => match i.val with
    | 1 => ![440666000435,119794491253,19166807545,406539177]
    | 3 => ![440666000435,119794491253,19166807545,406539177]
    | 4 => ![440666000435,119794491253,19166807545,406539177]
    | 5 => ![1844718776387,110343053320,19136787103,446824837]
    | 7 => ![1867562923098,110343053320,19136787103,446824837]
    | 9 => ![1690487996387,110343053320,21385869515,480368293]
    | 10 => ![2018624364237,110343053320,19136787103,446824837]
    | 12 => ![1907034973313,112410409917,22551739119,422490719]
    | 13 => ![2435056412879,110343053320,19136787103,446824837]
    | 15 => ![1949398372467,110343053320,19136787103,446824837]
    | 16 => ![2309152264951,113034549780,21729189313,388674348]
    | 17 => ![2103047218265,110343053320,19136787103,446824837]
    | 18 => ![2439752625200,117731644365,24886092720,338380415]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481128,97317394,97317394,97317394,97317394,95481128,95481128,95481128,95481128,60353500,103358207,100432974,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481128,97317394,97317394,97317394,97317394,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481128,97317394,97317394,97317394,97317394,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920450,128920450,139618808,128920450,128920450,117815193,95481128,134075940,134075940,134075940,134075940,95481128,95481128,95481128,95481128,70664578,103358207,100432974,150042722,167105505],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,3329972,4152095,2904527,2904527,2904527,2904527,4152095,4152095,4152095,4152095,5682492,3819102,3942763,2570330,2286179]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985281,123985280,123985281,123985281,128920450,128920450,139618808,128920450,128920450,118929152,95481128,135343647,135343647,135343647,135343647,95481128,95481128,95481128,95481129,71020181,103358206,100432974,150111694,167105505],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,3298782,4152095,2876688,2876688,2876688,2876688,4152095,4152095,4152095,4152095,5654184,3819102,3942763,2569181,2286179]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482,112229483,112229483,112229483,112229483,125517126,125517126,150160366,125517126,125517126,110294393,95481128,125517126,125517126,125517126,125517126,95481128,95481128,95481128,95481128,68263760,103949432,103084412,149577062,167105505],[3506301,3506301,3506301,3506301,3506301,3114322,3114322,2568370,3114322,3114322,3573586,4152095,3114322,3114322,3114322,3114322,4152095,4152095,4152095,4152095,5891423,3794203,3830677,2578084,2286179]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,126295404,95481128,143726582,143726582,143726582,143726582,95481128,95481129,95481129,95481129,73371664,103358207,100432974,150567785,167105505],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,3092531,4152095,2692595,2692595,2692595,2692595,4152095,4152095,4152095,4152095,5466991,3819102,3942763,2561586,2286179]⟩,
⟨51784,112359062321,10815715378,0,0,0,0,[126605774,126605774,126605774,126605774,126605774,137534083,137534083,164536657,137534083,137534083,120853933,102946770,137534083,137534083,137534083,137534083,102946770,102946770,102946770,102946770,71634616,107501101,104458617,150230869,167105505],[3083841,3083841,3083841,3083841,3083841,2828585,2828585,2328958,2828585,2828585,3244889,3836495,2828585,2828585,2828585,2828585,3836495,3836495,3836495,3836495,5605271,3670710,3776499,2567196,2286179]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,146602006,95481128,166835883,166835883,166835883,166835883,95481128,95481129,95481129,95481129,79854015,103358207,100432974,151825094,167105505],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2629450,4152095,2290669,2290669,2290669,2290669,4152095,4152095,4152095,4152095,5004076,3819102,3942763,2540647,2286179]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920450,139618808,128920450,128920451,122919714,95481128,139884982,139884982,139884982,139884982,95481128,95481129,95481129,95481129,72294063,103358207,100432974,150358775,167105505],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,3187048,4152095,2776958,2776958,2776958,2776958,4152095,4152095,4152095,4152095,5552775,3819102,3942763,2565066,2286179]⟩,
⟨48940,112982921416,10701284556,0,0,0,0,[153301854,153301854,153301854,153301854,153301854,146752312,146752312,158535344,146752312,146752312,140462489,104803306,159848995,159848995,159848995,159848995,104803306,104803306,104803306,104803306,77894134,106503310,103489066,151444958,167105505],[2516054,2516054,2516054,2516054,2516054,2626149,2626149,2428900,2626149,2626149,2764276,3764514,2407023,2407023,2407023,2407023,3764514,3764514,3764514,3764514,5139650,3705404,3813570,2546978,2286179]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,130412146,95481129,148411512,148411512,148411512,148411512,95481128,95481128,95481128,95481128,74685826,103358207,100432974,150822678,167105505],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2984985,4152095,2597494,2597494,2597494,2597494,4152095,4152095,4152095,4152095,5362376,3819102,3942763,2557341,2286179]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272,161972272,161972272,161972272,161972272,167096486,167096486,181568069,167096486,167096486,146831003,116153966,167096486,167096486,167096486,167096486,116153966,116153966,116153966,116153966,79927116,110332780,107210154,151839273,167105505],[2371664,2371664,2371664,2371664,2371664,2286329,2286329,2096166,2286329,2286329,2624421,3376485,2286329,2286329,2286329,2286329,3376485,3376485,3376485,3376485,4999019,3572251,3680826,2540411,2286179]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683,134391683,134391683,134391683,134391683,144042225,144042225,155607660,144042225,144042225,126572766,103360526,144042225,144042225,144042225,144042225,103360526,103360526,103360526,103360526,73460204,106016547,103016079,150584958,167105505],[2897593,2897593,2897593,2897593,2897593,2685664,2685664,2477655,2685664,2685664,3084765,3819004,2685664,2685664,2685664,2685664,3819004,3819004,3819004,3819004,5459943,3722329,3833565,2561300,2286179]⟩]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg mn ≤ 115310041090592156 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 ![5000000000000,1490000000000,0,0] 115310041090592156 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_24_0_0 115310041090592156 ≤ 117900928885626115 := by decide +kernel
end p_24_24_24_0_0_v

namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571344395556,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4134841618,957128636,707472286],
![0,37005391891,6462185818,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2123493299840,417343300022,0,453659272],
![3492077870855,0,61622442296,1609931316],
![0,0,0,0],
![43752279099431,908288370303,42180048447,0],
![21292518956819,0,26306813626,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2024312519334,131149970987,21358194357,397482534]
  | some i => match i.val with
    | 1 => ![440665989387,119794491253,19166807545,406539900]
    | 3 => ![440665989387,119794491253,19166807545,406539900]
    | 4 => ![440665989387,119794491253,19166807545,406539900]
    | 5 => ![1844718760402,110343053320,19136787077,446824553]
    | 7 => ![1867562907115,110343053320,19136787077,446824553]
    | 9 => ![1690487980403,110343053320,21385886235,480368293]
    | 10 => ![2018624348253,110343053320,19136787077,446824553]
    | 12 => ![1900469608855,112684587840,22491995192,424162597]
    | 13 => ![2435056396895,110343053320,19136787077,446824553]
    | 15 => ![1949398356483,110343053320,19136787077,446824553]
    | 16 => ![2242568328453,113992101506,22388534409,377547439]
    | 17 => ![2103047202281,110343053320,19136787077,446824553]
    | 18 => ![2439752609216,117731644365,24886092826,338380415]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481128,97317394,97317394,97317394,97317394,95481128,95481128,95481128,95481128,60353500,103358206,103936882,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481129,97317394,97317394,97317394,97317394,95481129,95481129,95481129,95481129,60353500,103358206,103936882,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481128,97317394,97317394,97317394,97317394,95481128,95481128,95481128,95481128,60353500,103358206,103936882,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618808,128920451,128920451,117815193,95481128,134075940,134075940,134075940,134075940,95481128,95481128,95481128,95481128,70664578,103936882,103936882,156348149,174072210],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,3329972,4152095,2904527,2904527,2904527,2904527,4152095,4152095,4152095,4152095,5682492,3794640,3794640,2465324,2186703]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985280,123985281,123985281,123985281,128920451,128920451,139618808,128920451,128920451,118929152,95481128,135343647,135343647,135343647,135343647,95481128,95481128,95481128,95481128,71020181,103936882,103936882,156417121,174072210],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,3298782,4152095,2876688,2876688,2876688,2876688,4152095,4152095,4152095,4152095,5654184,3794640,3794640,2464175,2186703]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482,112229483,112229483,112229483,112229483,125517126,125517126,150160366,125517126,125517126,110294393,95481128,125517126,125517126,125517126,125517126,95481128,95481128,95481128,95481128,68263760,103936882,106588320,155882489,174072210],[3506301,3506301,3506301,3506301,3506301,3114322,3114322,2568370,3114322,3114322,3573586,4152095,3114322,3114322,3114322,3114322,4152095,4152095,4152095,4152095,5891423,3794640,3702448,2473078,2186703]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,126295404,95481128,143726582,143726582,143726582,143726582,95481128,95481128,95481128,95481128,73371664,103936882,103936882,156873212,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,3092531,4152095,2692595,2692595,2692595,2692595,4152095,4152095,4152095,4152095,5466991,3794640,3794640,2456580,2186703]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906,126169906,126169906,126169906,126169906,137169747,137169747,164100789,137169747,137169747,120533783,103936882,137169747,137169747,137169747,137169747,103936882,103936882,103936882,103936882,71532417,108410833,107892107,156516474,174072210],[3096045,3096045,3096045,3096045,3096045,2836586,2836586,2336217,2836586,2836586,3253853,3794640,2836586,2836586,2836586,2836586,3794640,3794640,3794640,3794640,5613407,3639078,3657114,2462520,2186703]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,146602006,95481128,166835883,166835883,166835883,166835883,95481128,95481128,95481128,95481128,79854015,103936882,103936882,158130521,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2629450,4152095,2290669,2290669,2290669,2290669,4152095,4152095,4152095,4152095,5004076,3794640,3794640,2435641,2186703]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618808,128920451,128920451,122919714,95481128,139884982,139884982,139884982,139884982,95481128,95481128,95481128,95481128,72294063,103936882,103936882,156664202,174072210],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,3187048,4152095,2776958,2776958,2776958,2776958,4152095,4152095,4152095,4152095,5552775,3794640,3794640,2460060,2186703]⟩,
⟨48940,113940042389,10502192849,0,0,0,0,[148881443,148881443,148881443,148881443,148881443,151205339,151205339,163345914,151205339,151205339,137215649,107173983,156154030,156154030,156154030,156154030,107173983,107173983,107173983,107173983,76857666,110909089,107770152,157549353,174072210],[2589669,2589669,2589669,2589669,2589669,2550968,2550968,2348788,2550968,2550968,2835578,3682084,2468556,2468556,2468556,2468556,3682084,3682084,3682084,3682084,5211348,3552212,3661355,2445320,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,130412146,95481129,148411512,148411512,148411512,148411512,95481129,95481129,95481129,95481129,74685826,103936882,103936882,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2984985,4152095,2597494,2597494,2597494,2597494,4152095,4152095,4152095,4152095,5362376,3794640,3794640,2452335,2186703]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272,161972272,161972272,161972272,161972272,167096486,167096486,181568069,167096486,167096486,146831003,116153966,167096486,167096486,167096486,167096486,116153966,116153966,116153966,116153966,79927116,113938743,110714062,158144700,174072210],[2371664,2371664,2371664,2371664,2371664,2286329,2286329,2096166,2286329,2286329,2624421,3376485,2286329,2286329,2286329,2286329,3376485,3376485,3376485,3376485,4999019,3446870,3558993,2435405,2186703]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683,134391683,134391683,134391683,134391683,144042225,144042225,155607660,144042225,144042225,126572766,103360526,144042225,144042225,144042225,144042225,103360526,103360526,103360526,103360526,73460204,109622510,106519986,156890385,174072210],[2897593,2897593,2897593,2897593,2897593,2685664,2685664,2477655,2685664,2685664,3084765,3819004,2685664,2685664,2685664,2685664,3819004,3819004,3819004,3819004,5459943,3596947,3704824,2456294,2186703]⟩]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg mn ≤ 117453228324802786 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 ![5000000000000,1490000000000,0,0] 117453228324802786 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_24_8_0_0 117453228324802786 ≤ 120022980224254956 := by decide +kernel
end p_24_24_8_0_0_v

namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571344395556,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4134841618,957128636,25134763],
![0,37005391891,6462185818,682337526],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2123493299840,314933059237,0,453659272],
![4905576019437,146758436778,74340393664,1189473923],
![44075751071935,0,0,0],
![0,646698815558,57061702405,0],
![21978788589539,217241358754,3949794326,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2024312334696,131149970987,21358194357,397486361]
  | some i => match i.val with
    | 1 => ![440665755581,119794491253,19166807545,406539899]
    | 3 => ![440665755581,119794491253,19166807545,406539899]
    | 4 => ![440665755581,119794491253,19166807545,406539899]
    | 5 => ![1844718894796,110343053320,19136786551,448129111]
    | 7 => ![1867563041509,110343053320,19136786551,446824852]
    | 9 => ![1690488115411,110343053320,20581243766,500651426]
    | 10 => ![2018624482648,110343053320,19136786551,446824852]
    | 12 => ![1923069941868,111740778561,20803460601,426035148]
    | 13 => ![2435056531290,110343053320,19136786551,446824852]
    | 15 => ![1949398490877,110343053320,19136786551,446824852]
    | 16 => ![2313873343975,113109611566,21682768256,389700598]
    | 17 => ![2103047336675,110343053320,19136786551,446824852]
    | 18 => ![2439752770577,117731644365,26841504180,338380415]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481128,97317394,97317394,97317394,97317394,95481128,95481128,95481128,95481128,60353500,107343770,118927719,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3676180,3298822,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481129,97317394,97317394,97317394,97317394,95481129,95481129,95481129,95481129,60353500,107343770,118927719,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3676180,3298822,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,85514728,95481129,97317394,97317394,97317394,97317394,95481129,95481129,95481129,95481129,60353500,107343770,118927719,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,4662065,4152095,4074469,4074469,4074469,4074469,4152095,4152095,4152095,4152095,6689122,3676180,3298822,2411294,2116346]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618809,128920451,128920451,117815193,95481128,134075940,134075940,134075940,134075940,95481128,95481129,95481129,95481129,70664578,115439622,118927719,161592482,179897305],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,3329972,4152095,2904527,2904527,2904527,2904527,4152095,4152095,4152095,4152095,5682492,3396486,3298822,2377988,2116346]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920450,128920451,139618809,128920450,128920451,118929152,95481128,135343647,135343647,135343647,135343647,95481128,95481128,95481128,95481128,71020181,115718827,118927719,161661454,179897305],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,3298782,4152095,2876688,2876688,2876688,2876688,4152095,4152095,4152095,4152095,5654184,3388669,3298822,2376840,2116346]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482,112229483,112229483,112229483,112229483,125517126,125517126,150160366,125517126,125517126,110294393,95481128,125517126,125517126,125517126,125517126,95481128,95481128,95481128,95481128,68263760,113554594,118927719,161126822,179897305],[3506301,3506301,3506301,3506301,3506301,3114322,3114322,2568370,3114322,3114322,3573586,4152095,3114322,3114322,3114322,3114322,4152095,4152095,4152095,4152095,5891423,3460227,3298822,2385743,2116346]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618809,128920451,128920451,126295404,95481128,143726582,143726582,143726582,143726582,95481128,95481128,95481128,95481128,73371664,117565119,118927719,162117545,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,3092531,4152095,2692595,2692595,2692595,2692595,4152095,4152095,4152095,4152095,5466991,3336974,3298822,2369244,2116346]⟩,
⟨51784,111689732198,10965057187,0,0,0,0,[127670305,127670305,127670305,127670305,127670305,138423911,138423911,151778836,138423911,138423911,121635842,100528596,138423911,138423911,138423911,138423911,100528596,100528596,100528596,100528596,71884220,116397237,120892252,161829042,179897305],[3054034,3054034,3054034,3054034,3054034,2809044,2809044,2541418,2809044,2809044,3222996,3938720,2809044,2809044,2809044,2809044,3938720,3938720,3938720,3938720,5585401,3369674,3243816,2374049,2116346]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920450,128920450,139618809,128920450,128920450,146602006,95481128,166835883,166835883,166835883,166835883,95481128,95481128,95481128,95481128,79854015,118927719,118927719,163374854,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2629450,4152095,2290669,2290669,2290669,2290669,4152095,4152095,4152095,4152095,5004076,3298822,3298822,2348306,2116346]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920450,128920451,139618809,128920451,128920450,122919714,95481128,139884982,139884982,139884982,139884982,95481128,95481128,95481128,95481128,72294063,116719029,118927719,161908535,179897305],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,3187048,4152095,2776958,2776958,2776958,2776958,4152095,4152095,4152095,4152095,5552775,3360664,3298822,2372725,2116346]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282,153615282,153615282,153615282,153615282,146436572,146436572,158194253,146436572,146436572,140692705,104635214,160110985,160110985,160110985,160110985,104635214,104635214,104635214,104635214,77967625,121173686,121928705,163008972,179897305],[2510835,2510835,2510835,2510835,2510835,2633083,2633083,2434580,2633083,2633083,2759220,3770358,2402660,2402660,2402660,2402660,3770358,3770358,3770358,3770358,5134567,3235936,3214796,2354399,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920451,139618808,128920451,128920451,130412146,95481128,148411512,148411512,148411512,148411512,95481128,95481128,95481128,95481128,74685826,118596947,118927719,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2984985,4152095,2597494,2597494,2597494,2597494,4152095,4152095,4152095,4152095,5362376,3308083,3298822,2365000,2116346]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272,161972272,161972272,161972272,161972272,167096486,167096486,195834647,167096486,167096486,146831003,116153966,167096486,167096486,167096486,167096486,116153966,116153966,116153966,116153966,79927116,122712201,128009759,163389032,179897305],[2371664,2371664,2371664,2371664,2371664,2286329,2286329,1923852,2286329,2286329,2624421,3376485,2286329,2286329,2286329,2286329,3376485,3376485,3376485,3376485,4999019,3192858,3044530,2348070,2116346]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683,134391683,134391683,134391683,134391683,144042225,144042225,155607660,144042225,144042225,126572766,103360526,144042225,144042225,144042225,144042225,103360526,103360526,103360526,103360526,73460204,117634637,121510824,162134718,179897305],[2897593,2897593,2897593,2897593,2897593,2685664,2685664,2477655,2685664,2685664,3084765,3819004,2685664,2685664,2685664,2685664,3819004,3819004,3819004,3819004,5459943,3335027,3226496,2368958,2116346]⟩]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg mn ≤ 119424451518381788 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 ![5000000000000,1490000000000,0,0] 119424451518381788 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_24_8_8_0_0 119424451518381788 ≤ 121978727986535912 := by decide +kernel
end p_24_8_8_0_0_v

namespace p_25_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![835203729743,82177214493,5108279500,0],
![2804091296,0,5561553806,576862094],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,390275264461,0,429100780],
![4480587730519,0,71767643884,1325673822],
![0,0,0,0],
![42336613645762,894319424880,28350997059,0],
![21289714865524,0,26740144573,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891700093738,111526199318,19936599126,428616648]
  | some i => match i.val with
    | 1 => ![440665989388,119794491253,19166807545,406539177]
    | 3 => ![440665989388,119794491253,19166807545,406539177]
    | 4 => ![440665989388,119794491253,19166807545,406539177]
    | 5 => ![1844718760402,110343053320,19136787078,446824673]
    | 7 => ![1867562907115,110343053320,19136787078,446824673]
    | 9 => ![1700297561871,110343053320,21268505878,477266838]
    | 10 => ![2018624348253,110343053320,19136787078,446824673]
    | 12 => ![1927907551757,111538753333,22299310784,422086171]
    | 13 => ![2260956389364,110343053320,19136787078,446824673]
    | 15 => ![1949398356483,110343053320,19136787078,446824673]
    | 16 => ![2220271070886,114580771463,22609333789,373871981]
    | 17 => ![2103047202281,110343053320,19136787078,446824673]
    | 18 => ![2430121471658,118108246159,26947454669,345169714]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213799,119726616,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,123213799,119726616,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920450,128920450,139618809,128920450,128920450,156591633,107168382,178204269,178204269,178204269,178204269,107168382,107168382,107168382,107168382,77313856,123213798,119726616,156348149,174072210],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,2461269,3682279,2136795,2136795,2136795,2136795,3682279,3682279,3682279,3682279,5179791,3178814,3276453,2465324,2186703]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985280,123985281,123985281,123985281,128920451,128920451,139618809,128920451,128920451,157705592,107168382,179471976,179471976,170456466,179471976,107168382,107168382,107168382,107168383,77669459,123213798,119726616,156417121,174072210],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,2442718,3682279,2121483,2121483,2230374,2121483,3682279,3682279,3682279,3682279,5155192,3178814,3276453,2464175,2186703]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,149549167,107168382,170189808,170189808,170189808,170189808,107168383,107168383,107168383,107168383,75065733,123213798,122239696,155912106,174072210],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,2578549,3682279,2234815,2234815,2234815,2234815,3682279,3682279,3682279,3682279,5335305,3178814,3206088,2472585,2186703]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618809,128920451,128920451,165071844,107168382,187854911,187854911,187854911,170456466,107168382,107168382,107168382,107168382,80020942,123213798,119726616,156873212,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2320046,3682279,2020232,2020232,2020232,2230374,3682279,3682279,3682279,3682279,4992528,3178814,3276453,2456580,2186703]⟩,
⟨51784,111487797850,11010113042,0,0,0,0,[127991470,127991470,127991470,127991470,127991470,136472263,136472263,162694964,136472263,136472263,160648181,118540445,182820698,182820698,182820698,182820698,118540445,118540445,118540445,118540445,78608803,124402456,123454721,156599315,174072210],[3045042,3045042,3045042,3045042,3045042,2851903,2851903,2359628,2851903,2851903,2393714,3309665,2081037,2081037,2081037,2081037,3309665,3309665,3309665,3309665,5090213,3145532,3172068,2461141,2186703]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920450,128920451,139618809,128920451,128920451,176888747,107168382,201302772,201302772,201302772,201302772,107168383,107168383,107168383,107168383,83793178,123213798,119726616,157604871,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2152684,3682279,1857807,1857807,1857807,1857807,3682279,3682279,3682279,3682279,4764456,3178814,3276453,2444395,2186703]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920450,128920450,139618809,128920450,128920450,161696154,107168382,170456466,184013311,184013311,184013311,107168382,107168382,107168382,107168382,78943341,123213798,119726616,156664202,174072210],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,2376262,3682279,2230374,2066632,2066632,2066632,3682279,3682279,3682279,3682279,5067071,3178814,3276453,2460060,2186703]⟩,
⟨48940,114528447534,10379798097,0,0,0,0,[147401144,147401144,147401144,147401144,147401144,152696561,152696561,164956868,152696561,152696561,174904794,119655124,170456466,199044996,199044996,199044996,119655124,119655124,119655124,119655124,83159853,127426558,123820146,157482032,174072210],[2614320,2614320,2614320,2614320,2614320,2526134,2526134,2321960,2526134,2526134,2176646,3278455,2230374,1885077,1885077,1885077,3278455,3278455,3278455,3278455,4802123,3060859,3161837,2446441,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920451,139618808,128920451,128920450,169188586,107168382,192539842,192539842,192539842,192539842,107168382,107168382,107168382,107168382,81335104,123213798,119726616,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2251489,3682279,1963647,1963647,1963647,1963647,3682279,3682279,3682279,3682279,4910652,3178814,3276453,2452335,2186703]⟩,
⟨50132,118054335403,9089974354,0,0,0,0,[161332863,161332863,161332863,161332863,161332863,164341906,164341906,196607759,164341906,164341906,185137791,135252865,202924354,202924354,210690341,210690341,135252865,135252865,135252865,135252865,86426470,130394025,128933557,158115621,174072210],[2382312,2382312,2382312,2382312,2382312,2332202,2332202,1914514,2332202,2332202,2053050,2878681,1838221,1838221,1774267,1774267,2878681,2878681,2878681,2878681,4607838,2985383,3018664,2435889,2186703]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587703,125587704,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,158882589,109948041,180811421,180811421,180811421,170456466,109948041,109948041,109948041,109948041,78045184,124151596,120637872,156489997,174072210],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,2423117,3585628,2105305,2105305,2105305,2230374,3585628,3585628,3585628,3585628,5129202,3152556,3250938,2462961,2186703]⟩]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg mn ≤ 118123200750794250 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 ![5000000000000,1490000000000,0,0] 118123200750794250 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_16_0_0_0 118123200750794250 ≤ 120609864713367439 := by decide +kernel
end p_25_16_0_0_0_v

namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443432428585,13563843167,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![923109151853,9009025517,6319843402,0],
![2804053127,73264150382,4397561400,576092416],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,236308296319,71767643884,1596005599],
![4480587730519,153966968144,0,0],
![0,0,0,159090973],
![40248199498351,894319424880,45066966869,0],
![20479979760057,2636475506,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197249266,110239647055,19089215607,458211610]
  | some i => match i.val with
    | 1 => ![440666000434,120005281110,19119236049,406539177]
    | 3 => ![440666000434,120005281110,19119236049,406539177]
    | 4 => ![440666000434,120005281110,19119236049,406539177]
    | 5 => ![1844718776386,110239647055,19089215607,458211610]
    | 7 => ![1867562923097,110312039387,19089215607,449618860]
    | 9 => ![1788202598539,110239647055,20187565698,467868810]
    | 10 => ![2018624364236,110335608457,19089215607,447591726]
    | 12 => ![1930708022585,111416076656,22228839748,437435940]
    | 13 => ![2435113380826,110329124025,19089215607,447591726]
    | 15 => ![1949398372466,110329124025,19089215607,447591726]
    | 16 => ![2290177329114,113659934061,21891865357,385814886]
    | 17 => ![2103047218264,110343053320,19136786707,445941271]
    | 18 => ![2472320866010,116458168278,26483158088,351421086]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171801,126171801,139271728,126171801,126171801,156591633,107168383,178204269,178204269,178204269,170456466,107168383,107168382,107168382,107168382,77313856,123213798,119726616,150042722,167105505],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,2461269,3682279,2136795,2136795,2136795,2230374,3682279,3682279,3682279,3682279,5179791,3178814,3276453,2570330,2286179]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281,123985281,123985280,123985281,123985281,128245355,128245355,139271728,128245355,128245355,157705592,107168382,179471976,179471976,179471976,179471976,107168382,107168382,107168382,107168382,77669459,123213798,119726616,150111694,167105505],[3157213,3157213,3157213,3157213,3157213,3037933,3037933,2790426,3037933,3037933,2442718,3682279,2121483,2121483,2121483,2121483,3682279,3682279,3682279,3682279,5155192,3178814,3276453,2569181,2286179]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,153835725,107168382,175067993,170456466,175067993,175067993,107168383,107168383,107168383,107168383,76434105,123213798,121021257,149872086,167105505],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,2507164,3682279,2174675,2230374,2174675,2174675,3682279,3682279,3682279,3682279,5240648,3178814,3240204,2573171,2286179]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139271728,128920451,128920451,165071844,107168382,170456466,187854911,170456466,187854911,107168382,107168382,107168382,107168382,80020942,123213798,119726616,150567785,167105505],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,2320046,3682279,2230374,2020232,2230374,2020232,3682279,3682279,3682279,3682279,4992528,3178814,3276453,2561586,2286179]⟩,
⟨51784,111365176359,11037472508,0,0,0,0,[128177390,128177390,128177390,128177390,128177390,131749486,131749486,157616348,131749486,131749486,160784741,118458168,182976106,182976106,182976106,182976106,118458168,118458168,118458168,118458168,78652396,124383299,123427748,150302344,167105505],[3039836,3039836,3039836,3039836,3039836,2955617,2955617,2444204,2955617,2955617,2391440,3311969,2079160,2079160,2079160,2079160,3311969,3311969,3311969,3311969,5087198,3146069,3172824,2566006,2286179]⟩,
⟨46746,110278712691,8756453466,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128734715,128734715,139271728,128734715,128734715,185381220,107168382,201302772,201302772,170456466,170456466,107168382,107168382,107168382,107168382,86504178,123213798,119726616,151825266,167105505],[2790426,2790426,2790426,2790426,2790426,3024231,3024231,2790426,3024231,3024231,2050110,3682279,1857807,1857807,2230374,2230374,3682279,3682279,3682279,3682279,4603217,3178814,3276453,2540644,2286179]⟩,
⟨49416,110278712691,10639321345,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128734715,128734715,139271728,128734715,128734715,161696154,107168382,184013311,184013311,184013311,184013311,107168382,107168382,107168382,107168382,78943341,123213798,119726616,150358775,167105505],[3006812,3006812,3006812,3006812,3006812,3024231,3024231,2790426,3024231,3024231,2376262,3682279,2066632,2066632,2066632,2066632,3682279,3682279,3682279,3682279,5067071,3178814,3276453,2565066,2286179]⟩,
⟨48940,113608024369,10571256255,0,0,0,0,[152042150,152042150,152042150,152042150,152042150,147850977,147850977,159722223,147850977,147850977,170456466,117246505,202924354,202924354,202924354,170456466,117246505,117246505,117246505,117246505,84248046,126613942,123030528,151387669,167105505],[2537033,2537033,2537033,2537033,2537033,2606829,2606829,2409134,2606829,2606829,2230374,3345895,1838221,1838221,1838221,2230374,3345895,3345895,3345895,3345895,4737402,3083612,3183945,2547932,2286179]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,169188586,107339426,192539842,192539842,170456466,192539842,107339426,107339426,107339426,107339426,81335104,123271505,119782689,150822678,167105505],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,2251489,3676331,1963647,1963647,2230374,1963647,3676331,3676331,3676331,3676331,4910652,3177198,3274883,2557341,2286179]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427,164134427,164134427,164134427,164134427,161805512,161805512,193220375,161805512,161805512,187195569,133754586,213032133,213032133,170456466,213032133,133754586,133754586,133754586,133754586,87083362,129317188,128442376,151937604,167105505],[2335657,2335657,2335657,2335657,2335657,2374441,2374441,1955427,2374441,2374441,2028196,2911584,1754982,1754982,2230374,1754982,2911584,2911584,2911584,2911584,4569807,3009031,3032417,2538774,2286179]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171802,139271728,126171802,126171801,155883520,107168382,170456466,177398422,170456466,177398422,107168383,107168383,107168383,107168383,77087810,123213799,119726616,149998878,167105505],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,2473061,3682279,2230374,2146528,2230374,2146528,3682279,3682279,3682279,3682279,5195428,3178814,3276453,2571060,2286179]⟩]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg mn ≤ 114971979988150157 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 ![5000000000000,1490000000000,0,0] 114971979988150157 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_16_0_0 114971979988150157 ≤ 117408767037552565 := by decide +kernel
end p_25_17_16_0_0_v

namespace p_25_17_1_0_0_v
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
![923109151853,7108694585,10717404801,0],
![2804064174,75235283173,0,556446942],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,390275264461,71767643884,1597137494],
![4480587730519,0,0,0],
![42336613645762,0,0,157959078],
![0,894319424880,51245516602,0],
![21289714892646,0,3845625031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741015881747,110334355454,19089215582,496337725]
  | some i => match i.val with
    | 1 => ![440665989387,120005281110,19119236049,406539108]
    | 3 => ![440665989387,120005281110,19119236049,406539108]
    | 4 => ![440665989387,120005281110,19119236049,406539108]
    | 5 => ![1844718742505,110334355454,19089215582,472489821]
    | 7 => ![1867562889218,110334355454,19089215582,467237201]
    | 9 => ![1864813523361,110334355454,19270826379,467868810]
    | 10 => ![2018624330357,110501118716,19089215582,467237201]
    | 12 => ![1931739822168,111500276101,22216377043,452478322]
    | 13 => ![2337566998961,110334355454,19089215582,467237201]
    | 15 => ![1949398338587,110334355454,19089215582,467237201]
    | 16 => ![2293484152112,113714687228,21859121347,389387651]
    | 17 => ![2103047184384,110343053320,19136786682,465586745]
    | 18 => ![2487399784661,115868551519,26317274048,359837192]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,154348225,174072210],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213799,119726616,154348225,174072210],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,154348225,174072210],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,110283941767,12905731940,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,122726252,122726252,139271728,122726252,122726252,152855847,107168382,173952873,173952873,173952873,170456466,107168383,107168383,107168383,107168383,76121304,123213799,119726616,156116843,174072210],[3199677,3199677,3199677,3199677,3199677,3192465,3192465,2790426,3192465,3192465,2523482,3682279,2188144,2188144,2188144,2230374,3682279,3682279,3682279,3682279,5262286,3178814,3276453,2469176,2186703]⟩,
⟨49888,110283941767,10804653884,0,0,0,0,[123985281,123985280,123985281,123985281,123985281,123993959,123993959,139271728,123993959,123993959,153969806,107168382,170456466,175220580,175220580,175220580,107168382,107168382,107168382,107168382,76476907,123213798,119726616,156185815,174072210],[3157213,3157213,3157213,3157213,3157213,3156970,3156970,2790426,3156970,3156970,2504931,3682279,2230374,2172832,2172832,2172832,3682279,3682279,3682279,3682279,5237687,3178814,3276453,2468027,2186703]⟩,
⟨53272,110283941767,13923015806,0,0,0,0,[123802736,123802736,123802736,123802736,123802736,123841372,123841372,140596761,123841372,123841372,153835725,107168383,170456466,175067993,175067993,175067993,107168383,107168383,107168383,107168383,76434105,123213799,119940683,156177514,174072210],[3162324,3162324,3162324,3162324,3162324,3161242,3161242,2761327,3161242,3161242,2507164,3682279,2230374,2174675,2174675,2174675,3682279,3682279,3682279,3682279,5240648,3178814,3270459,2468165,2186703]⟩,
⟨58946,110450630011,16446549679,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139271728,128920450,128920450,161336058,107168382,183603515,170456466,170456466,183603515,107168382,107168382,107168382,107168382,78828390,123213799,119726616,156641906,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,2382259,3682279,2071582,2230374,2230374,2071582,3682279,3682279,3682279,3682279,5075023,3178814,3276453,2460432,2186703]⟩,
⟨51784,111449337927,11018694270,0,0,0,0,[128245895,128245895,128245895,128245895,128245895,127555352,127555352,152598764,127555352,127555352,157099273,118413299,178781972,178781972,170456466,170456466,118413299,118413299,118413299,118413299,77475907,124372852,123413039,156379580,174072210],[3037918,3037918,3037918,3037918,3037918,3057253,3057253,2527763,3057253,3057253,2452815,3313225,2129817,2129817,2230374,2230374,3313225,3313225,3313225,3313225,5168581,3146361,3173235,2464800,2186703]⟩,
⟨46746,110283941767,8755326128,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,124143804,124143804,139271728,124143804,124143804,176888747,107168382,201302772,201302772,170456466,201302772,107168382,107168382,107168382,107168382,83793178,123213798,119726616,157604871,174072210],[2790426,2790426,2790426,2790426,2790426,3152774,3152774,2790426,3152774,3152774,2152684,3682279,1857807,1857807,2230374,1857807,3682279,3682279,3682279,3682279,4764456,3178814,3276453,2444395,2186703]⟩,
⟨49416,110283941767,10638195006,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,124143804,124143804,139271728,124143804,124143804,157960367,107168382,179761915,170456466,179761915,170456466,107168383,107168382,107168382,107168382,77750789,123213799,119726616,156432896,174072210],[3006812,3006812,3006812,3006812,3006812,3152774,3152774,2790426,3152774,3152774,2438475,3682279,2117981,2230374,2117981,2230374,3682279,3682279,3682279,3682279,5149566,3178814,3276453,2463912,2186703]⟩,
⟨48940,113662752906,10559872117,0,0,0,0,[152261674,152261674,152261674,152261674,152261674,147629834,147629834,159483324,147629834,147629834,174739119,117128774,198856454,198856454,170456466,198856454,117128774,117128774,117128774,117128774,83106966,126574222,122991932,157471774,174072210],[2533377,2533377,2533377,2533377,2533377,2610512,2610512,2413113,2610512,2610512,2178647,3349191,1887354,1887354,2230374,1887354,3349191,3349191,3349191,3349191,4805269,3084724,3185026,2446612,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,124392940,124392940,139618808,124392940,124392940,165452799,107339426,188288445,170456466,188288445,170456466,107339426,107339426,107339426,107339426,80142552,123222445,119782689,156896799,174072210],[2782804,2782804,2782804,2782804,2782804,3145799,3145799,2782804,3145799,3145799,2313702,3676331,2014996,2230374,2014996,2230374,3676331,3676331,3676331,3676331,4984116,3178572,3274883,2456187,2186703]⟩,
⟨50132,115815648285,9578250843,0,0,0,0,[165135500,165135500,165135500,165135500,165135500,158390900,158390900,189488370,158390900,158390900,184195082,133158093,209617521,209617521,170456466,209617521,133158093,133158093,133158093,133158093,86125535,128715401,128246827,158057252,174072210],[2318986,2318986,2318986,2318986,2318986,2431305,2431305,2000503,2431305,2431305,2064437,2924683,1783102,1783102,2230374,1783102,2924683,2924683,2924683,2924683,4625737,3024772,3037892,2436861,2186703]⟩,
⟨45067,110283941767,10752507906,0,0,0,0,[115583958,115583958,115583958,115583958,115583958,116971401,116971401,139271728,116971401,116971401,147798945,107168382,168198022,168198022,168198022,168198022,107168382,107168382,107168382,107168382,74507021,123213798,119726616,155803739,174072210],[3392445,3392445,3392445,3392445,3392445,3353598,3353598,2790426,3353598,3353598,2607696,3682279,2267985,2267985,2267985,2267985,3682279,3682279,3682279,3682279,5376610,3178814,3276453,2474390,2186703]⟩]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg mn ≤ 116868170157172937 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 ![5000000000000,1490000000000,0,0] 116868170157172937 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_17_1_0_0 116868170157172937 ≤ 119254324814223910 := by decide +kernel
end p_25_17_1_0_0_v

namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443432428585,13563843167,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![923109151853,5185025520,4065512372,0],
![2804297980,77088150378,6651892431,576092416],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,426539621505,0,412952894],
![6102981255730,0,75053226633,1091098799],
![42451190241639,0,0,159090973],
![0,858055067835,28982645444,0],
![21975984291558,0,28065499465,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197367676,110239647055,19089215055,458211610]
  | some i => match i.val with
    | 1 => ![440665755580,120005281110,19119236049,406539177]
    | 3 => ![440665755580,120005281110,19119236049,406539177]
    | 4 => ![440665755580,120005281110,19119236049,406539177]
    | 5 => ![1844718894795,110239647055,19089215055,458211610]
    | 7 => ![1867563041508,110312039387,19089215055,449618860]
    | 9 => ![1788202716949,110239647055,20187565146,467869595]
    | 10 => ![2018624482647,110335608457,19089215055,447591726]
    | 12 => ![1930707777731,111416076656,22228869577,437435940]
    | 13 => ![2097819202709,110329124025,19089215055,447591726]
    | 15 => ![1949398490876,110329124025,19089215055,447591726]
    | 16 => ![2258742543497,113837884794,22203159372,380633295]
    | 17 => ![2103047336674,110343053320,19136787055,445941369]
    | 18 => ![2472320621156,116458168278,26483187917,351421086]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,127199362,123599381,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,127199362,123599381,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,127199362,123599381,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171802,126171802,139271728,126171802,126171802,156591633,107168382,170456466,178204269,170456466,178204269,107168382,107168383,107168383,107168383,77313856,127199362,123599381,161592482,179897305],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,2461269,3682279,2230374,2136795,2230374,2136795,3682279,3682279,3682279,3682279,5179791,3067220,3168018,2377988,2116346]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128245355,128245355,139271728,128245355,128245355,157705592,107168382,179471976,179471976,170456466,179471976,107168382,107168382,107168382,107168382,77669459,127199362,123599381,161661454,179897305],[3157213,3157213,3157213,3157213,3157213,3037933,3037933,2790426,3037933,3037933,2442718,3682279,2121483,2121483,2230374,2121483,3682279,3682279,3682279,3682279,5155192,3067220,3168018,2376840,2116346]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,153835725,107168382,175067993,175067993,175067993,175067993,107168383,107168383,107168383,107168383,76434105,127199362,124894022,161421846,179897305],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,2507164,3682279,2174675,2174675,2174675,2174675,3682279,3682279,3682279,3682279,5240648,3067220,3131769,2380830,2116346]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139271728,128920450,128920451,165071844,107168382,187854911,187854911,170456466,187854911,107168382,107168382,107168382,107168382,80020942,127199362,123599381,162117545,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,2320046,3682279,2020232,2020232,2230374,2020232,3682279,3682279,3682279,3682279,4992528,3067220,3168018,2369244,2116346]⟩,
⟨51784,111365176359,11037472508,0,0,0,0,[128177390,128177390,128177390,128177390,128177390,131749486,131749486,157616348,131749486,131749486,160784741,118458168,182976106,182976106,182976106,182976106,118458168,118458168,118458168,118458168,78652396,128852860,127300513,161852103,179897305],[3039836,3039836,3039836,3039836,3039836,2955617,2955617,2444204,2955617,2955617,2391440,3311969,2079160,2079160,2079160,2079160,3311969,3311969,3311969,3311969,5087198,3020923,3064388,2373665,2116346]⟩,
⟨46746,110278712691,8756453466,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128734715,128734715,139271728,128734715,128734715,168933651,107168382,170456466,192249721,192249721,170456466,107168382,107168382,107168382,107168382,81253722,127199362,123599381,162356653,179897305],[2790426,2790426,2790426,2790426,2790426,3024231,3024231,2790426,3024231,3024231,2255734,3682279,2230374,1967151,1967151,2230374,3682279,3682279,3682279,3682279,4915492,3067220,3168018,2365262,2116346]⟩,
⟨49416,110278712691,10639321345,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128734715,128734715,139271728,128734715,128734715,161696154,107168382,184013311,170456466,184013311,184013311,107168382,107168382,107168382,107168382,78943341,127199362,123599381,161908535,179897305],[3006812,3006812,3006812,3006812,3006812,3024231,3024231,2790426,3024231,3024231,2376262,3682279,2066632,2230374,2066632,2066632,3682279,3682279,3682279,3682279,5067071,3067220,3168018,2372725,2116346]⟩,
⟨48940,113785895051,10534257194,0,0,0,0,[149955226,149955226,149955226,149955226,149955226,149953300,149953300,161993346,149953300,149953300,176780795,118365727,201179920,201179920,201179920,201179920,118365727,118365727,118365727,118365727,83758718,130977107,127270208,162842519,179897305],[2571787,2571787,2571787,2571787,2571787,2571819,2571819,2371313,2571819,2571819,2153988,3314557,1859291,1859291,1859291,1859291,3314557,3314557,3314557,3314557,4766505,2972578,3065237,2357171,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,169188586,107339426,192539842,170456466,192539842,170456466,107339426,107339426,107339426,107339426,81335104,127257069,123655454,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,2251489,3676331,1963647,2230374,1963647,2230374,3676331,3676331,3676331,3676331,4910652,3065605,3166448,2365000,2116346]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427,164134427,164134427,164134427,164134427,161805512,161805512,193220375,161805512,161805512,187195569,133754586,170456466,213032133,213032133,213032133,133754586,133754586,133754586,133754586,87083362,133150943,132315141,163487363,179897305],[2335657,2335657,2335657,2335657,2335657,2374441,2374441,1955427,2374441,2374441,2028196,2911584,2230374,1754982,1754982,1754982,2911584,2911584,2911584,2911584,4569807,2924840,2943195,2346432,2116346]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171801,139271728,126171801,126171802,155883520,107168382,170456466,170456466,177398422,170456466,107168383,107168382,107168382,107168382,77087810,127199362,123599381,161548638,179897305],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,2473061,3682279,2230374,2230374,2146528,2230374,3682279,3682279,3682279,3682279,5195428,3067220,3168018,2378719,2116346]⟩]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg mn ≤ 119128214616977010 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 ![5000000000000,1490000000000,0,0] 119128214616977010 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_1_0_0_0 119128214616977010 ≤ 121518946934359180 := by decide +kernel
end p_25_1_0_0_0_v

namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13563843167,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![272615191782,64108895789,9215392348,632462663],
![1411414860,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,400548207292,0,429975237],
![4094530840596,0,66880874645,1464327664],
![40800751580979,0,0,0],
![0,902115226520,29975241068,0],
![20481372398323,2636475512,25234647733,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891699778514,111526199318,19936599126,428616648]
  | some i => match i.val with
    | 1 => ![440666000434,120005281110,19119236049,406539177]
    | 3 => ![440666000434,120005281110,19119236049,406539177]
    | 4 => ![440666000434,120005281110,19119236049,406539177]
    | 5 => ![1844718776387,110335182690,19089215606,447948434]
    | 7 => ![1867562923098,110335182690,19089215606,447948434]
    | 9 => ![1700297572918,110335182690,20306505822,477266785]
    | 10 => ![2018624364237,110335608457,19089215606,447948434]
    | 12 => ![1900798567879,112665120991,22590553664,426975627]
    | 13 => ![2435113380827,110335182690,19089215606,447948434]
    | 15 => ![1949398372467,110335182690,19089215606,447948434]
    | 16 => ![2303720621537,113591824183,21757755060,388047286]
    | 17 => ![2103047218265,110343053320,19136786706,445941266]
    | 18 => ![2430121482705,118108246159,26947437951,345169714]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463911,112196064,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,110284768631,12905548513,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128908255,128908255,139271728,128908255,128908255,129157959,101767890,146984224,146984224,146984224,146984224,101767891,101767891,101767891,101767891,74722124,115463911,112196064,150042722,167105505],[3199677,3199677,3199677,3199677,3199677,3019372,3019372,2790426,3019372,3019372,3012527,3886331,2621263,2621263,2621263,2621263,3886331,3886331,3886331,3886331,5359486,3395806,3507463,2570330,2286179]⟩,
⟨49888,110284768631,10804474745,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128908255,128908255,139271728,128908255,128908255,130271918,101767890,148251930,148251930,148251930,148251930,101767890,101767891,101767891,101767891,75077727,115463910,112196064,150111694,167105505],[3157213,3157213,3157213,3157213,3157213,3019372,3019372,2790426,3019372,3019372,2988064,3886331,2600152,2600152,2600152,2600152,3886331,3886331,3886331,3886331,5334476,3395806,3507463,2569181,2286179]⟩,
⟨53272,110284768631,13922841493,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,122115492,101767891,138969762,138969762,138969762,138969762,101767891,101767891,101767891,101767891,72474001,115463910,113631313,149606679,167105505],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,3209566,3886331,2797057,2797057,2797057,2797057,3886331,3886331,3886331,3886331,5538451,3395806,3457559,2577591,2286179]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139271728,128920450,128920451,137638170,101767890,156634866,156634866,156634866,156634866,101767890,101767890,101767890,101767890,77429210,115463910,112196064,150567785,167105505],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,2826299,3886331,2460549,2460549,2460549,2460549,3886331,3886331,3886331,3886331,5171812,3395806,3507463,2561586,2286179]⟩,
⟨51784,112613658814,10758909477,0,0,0,0,[126191750,126191750,126191750,126191750,126191750,134967901,134967901,161466646,134967901,134967901,131892594,114358221,150096290,150096290,150096290,150096290,114358221,114358221,114358221,114358221,75595085,117780127,116323554,150212040,167105505],[3095433,3095433,3095433,3095433,3095433,2884939,2884939,2380084,2884939,2884939,2952474,3432284,2569437,2569437,2569437,2569437,3432284,3432284,3432284,3432284,5298687,3330954,3371737,2567510,2286179]⟩,
⟨46746,110284768631,8755147864,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128908255,128908255,139271728,128908255,128908255,157947545,101767891,179747323,179747323,170456466,179747323,101767891,101767891,101767891,101767891,83912446,115463910,112196064,151825266,167105505],[2790426,2790426,2790426,2790426,2790426,3019372,3019372,2790426,3019372,3019372,2438688,3886331,2118157,2118157,2230374,2118157,3886331,3886331,3886331,3886331,4757362,3395806,3507463,2540644,2286179]⟩,
⟨49416,110284768631,10638016901,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128908255,128908255,139271728,128908255,128908255,134262479,101767890,152793265,152793265,152793265,152793265,101767890,101767891,101767890,101767891,76351609,115463910,112196064,150358775,167105505],[3006812,3006812,3006812,3006812,3006812,3019372,3019372,2790426,3019372,3019372,2900430,3886331,2524524,2524524,2524524,2524524,3886331,3886331,3886331,3886331,5246355,3395806,3507463,2565066,2286179]⟩,
⟨48940,113539945130,10585417487,0,0,0,0,[152941257,152941257,152941257,152941257,152941257,146945236,146945236,158743758,146945236,146945236,151540392,111363819,172455861,172455861,172455861,172455861,111363819,111363819,111363819,111363819,81867130,118701372,115341899,151428559,167105505],[2522059,2522059,2522059,2522059,2522059,2621913,2621913,2425429,2621913,2621913,2545388,3536401,2206225,2206225,2206225,2206225,3536401,3536401,3536401,3536401,4879009,3305159,3399223,2547251,2286179]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,141754911,101938934,161319796,161319796,161319796,161319796,101938934,101938934,101938934,101938934,78743372,115471735,112252137,150822678,167105505],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,2735894,3879100,2382530,2382530,2382530,2382530,3879100,3879100,3879100,3879100,5080904,3395587,3505514,2557341,2286179]⟩,
⟨50132,118054335403,9089974354,0,0,0,0,[161332863,161332863,161332863,161332863,161332863,164341906,164341906,196607759,164341906,164341906,157704116,129463028,179470296,170456466,179470296,179470296,129463028,129463028,129463028,129463028,83834738,123191194,121459078,151810194,167105505],[2382312,2382312,2382312,2382312,2382312,2332202,2332202,1914514,2332202,2332202,2442742,3005828,2121503,2230374,2121503,2121503,3005828,3005828,3005828,3005828,4761984,3179447,3227945,2540895,2286179]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587704,125587704,125587703,125587704,134462985,134462985,145259284,134462985,134462985,131448915,104718593,149591375,149591375,149591375,149591375,104718593,104718593,104718593,104718593,75453452,116459414,113163393,150184569,167105505],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,2962217,3767459,2577846,2577846,2577846,2577846,3767459,3767459,3767459,3767459,5308485,3367933,3473829,2567967,2286179]⟩]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg mn ≤ 114164949949318561 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 ![5000000000000,1490000000000,0,0] 114164949949318561 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_16_0_0 114164949949318561 ≤ 116677192588104583 := by decide +kernel
end p_25_24_16_0_0_v

namespace p_25_24_24_0_0_v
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
![0,5556871281,7419314452,26289749],
![0,35583362229,0,681182540],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2163499844702,314933059237,0,453659272],
![3492077870854,102416809436,58649791649,1735540722],
![0,0,0,0],
![41663864952020,908281801652,39954688892,0],
![20482783813183,2636475512,25234789304,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891699778515,111526199318,19936599126,428616648]
  | some i => match i.val with
    | 1 => ![440666000435,119794491253,19166807545,406539899]
    | 3 => ![440666000435,119794491253,19166807545,406539899]
    | 4 => ![440666000435,119794491253,19166807545,406539899]
    | 5 => ![1844718776388,110343053320,19136787103,446824836]
    | 7 => ![1867562923099,110343053320,19136787103,446824836]
    | 9 => ![1700297572919,110343053320,21268489978,477266176]
    | 10 => ![2018624364238,110343053320,19136787103,446824836]
    | 12 => ![1900469619904,112684587840,22631139223,427035001]
    | 13 => ![2435056412880,110343053320,19136787103,446824836]
    | 15 => ![1949398372468,110343053320,19136787103,446824836]
    | 16 => ![2313873188650,113109611566,21682767908,389700598]
    | 17 => ![2103047218266,110343053320,19136787103,446824836]
    | 18 => ![2449894377502,117335082260,26729913520,342465277]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481128,95097288,95097288,95097288,95097288,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481128,95097288,95097288,95097288,95097288,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481128,95097288,95097288,95097288,95097288,95481128,95481128,95481128,95481128,60353501,103358206,100432974,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920450,128920450,139618808,128920450,128920450,115864342,95481128,131855834,131855834,131855834,131855834,95481128,95481128,95481128,95481128,70664578,103358207,100432974,150042722,167105505],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,3384595,4152095,2953281,2953281,2953281,2953281,4152095,4152095,4152095,4152095,5682492,3819102,3942763,2570330,2286179]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985281,123985281,123985280,123985281,128920450,128920450,139618808,128920450,128920450,116978301,95481128,133123541,133123541,133123541,133123541,95481128,95481128,95481128,95481128,71020181,103358207,100432974,150111694,167105505],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,3353404,4152095,2925442,2925442,2925442,2925442,4152095,4152095,4152095,4152095,5654184,3819102,3942763,2569181,2286179]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,68416455,103949432,102946055,149606679,167105505],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5877563,3794203,3836525,2577591,2286179]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,124344553,95481128,141506476,141506476,141506476,141506476,95481128,95481128,95481129,95481129,73371664,103358207,100432974,150567785,167105505],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,3147153,4152095,2741350,2741350,2741350,2741350,4152095,4152095,4152095,4152095,5466991,3819102,3942763,2561586,2286179]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906,126169906,126169906,126169906,126169906,134949641,134949641,161444801,134949641,134949641,118582932,103936882,134949641,134949641,134949641,134949641,103936882,103936882,103936882,103936882,71532417,107597417,104552207,150211047,167105505],[3096045,3096045,3096045,3096045,3096045,2885340,2885340,2380448,2885340,2885340,3308476,3794640,2885340,2885340,2885340,2885340,3794640,3794640,3794640,3794640,5613407,3667361,3773244,2567526,2286179]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920450,139618808,128920450,128920450,144651155,95481128,164615777,164615777,164615777,164615777,95481128,95481128,95481128,95481128,79854015,103358207,100432974,151825094,167105505],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2672292,4152095,2327641,2327641,2327641,2327641,4152095,4152095,4152095,4152095,5004076,3819102,3942763,2540647,2286179]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920450,128920450,139618808,128920450,128920450,120968862,95481128,137664876,137664876,137664876,137664876,95481128,95481128,95481128,95481128,72294063,103358207,100432974,150358775,167105505],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,3241671,4152095,2825713,2825713,2825713,2825713,4152095,4152095,4152095,4152095,5552775,3819102,3942763,2565066,2286179]⟩,
⟨48940,113057949435,10685677902,0,0,0,0,[153615282,153615282,153615282,153615282,153615282,146436572,146436572,158194253,146436572,146436572,138741853,104635214,157890879,157890879,157890879,157890879,104635214,104635214,104635214,104635214,77967625,106446600,103433960,151459212,167105505],[2510835,2510835,2510835,2510835,2510835,2633083,2633083,2434580,2633083,2633083,2802062,3770358,2439632,2439632,2439632,2439632,3770358,3770358,3770358,3770358,5134567,3707375,3815900,2546740,2286179]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920450,139618808,128920450,128920450,128461294,95481128,146191406,146191406,146191406,146191406,95481128,95481128,95481128,95481128,74685826,103358207,100432974,150822678,167105505],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,3031887,4152095,2638467,2638467,2638467,2638467,4152095,4152095,4152095,4152095,5362376,3819102,3942763,2557341,2286179]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570,162645570,162645570,162645570,162645570,165439181,165439181,195020559,165439181,165439181,145374696,115389175,165439181,165439181,165439181,165439181,115389175,115389175,115389175,115389175,80084986,112569420,109383493,151869893,167105505],[2360451,2360451,2360451,2360451,2360451,2313928,2313928,1933684,2313928,2313928,2656402,3397899,2313928,2313928,2313928,2313928,3397899,3397899,3397899,3397899,4988098,3494482,3605258,2539901,2286179]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,118155298,98260787,134462985,134462985,134462985,134462985,98260787,98260787,98260787,98260787,71395906,104296004,101344230,150184569,167105505],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,3320449,4034589,2896027,2896027,2896027,2896027,4034589,4034589,4034589,4034589,5624274,3782153,3904240,2567967,2286179]⟩]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg mn ≤ 111969678745935593 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 ![5000000000000,1490000000000,0,0] 111969678745935593 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_24_0_0 111969678745935593 ≤ 114477576104879860 := by decide +kernel
end p_25_24_24_0_0_v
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

namespace p_25_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41140233508,689741737,707472286],
![0,0,6729572717,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2163499844702,314933059237,0,2063590586],
![3492077870854,102410240786,61622442296,0],
![43752279099431,0,0,0],
![0,908288370303,64641237040,0],
![21292518956819,0,3845625032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891700093739,111526199318,19936599126,428616648]
  | some i => match i.val with
    | 1 => ![440665989389,119794491253,19166807545,406539177]
    | 3 => ![440665989389,119794491253,19166807545,406539177]
    | 4 => ![440665989389,119794491253,19166807545,406539177]
    | 5 => ![1844718760403,110343053320,19136787078,446824554]
    | 7 => ![1867562907116,110343053320,19136787078,446824554]
    | 9 => ![1700297561872,110343053320,20306522510,477266176]
    | 10 => ![2018624348254,110343053320,19136787078,446824554]
    | 12 => ![1900469608856,112684587840,22631135720,427035001]
    | 13 => ![2435056396896,110343053320,19136787078,446824554]
    | 15 => ![1949398356484,110343053320,19136787078,446824554]
    | 16 => ![2306267435746,113591637033,21757754694,388047286]
    | 17 => ![2103047202282,110343053320,19136787078,446824554]
    | 18 => ![2449894366455,117335082260,26729913625,342465277]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481129,95097288,95097288,95097288,95097288,95481129,95481129,95481129,95481129,60353500,103358206,103936882,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481129,95097288,95097288,95097288,95097288,95481129,95481129,95481129,95481129,60353500,103358206,103936882,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481129,95097288,95097288,95097288,95097288,95481129,95481129,95481129,95481129,60353500,103358206,103936882,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618808,128920451,128920451,115864342,95481128,131855834,131855834,131855834,131855834,95481128,95481128,95481128,95481128,70664578,103936882,103936882,156348149,174072210],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,3384595,4152095,2953281,2953281,2953281,2953281,4152095,4152095,4152095,4152095,5682492,3794640,3794640,2465324,2186703]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920450,128920450,139618808,128920450,128920450,116978301,95481128,133123541,133123541,133123541,133123541,95481128,95481128,95481128,95481128,71020181,103936882,103936882,156417121,174072210],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,3353404,4152095,2925442,2925442,2925442,2925442,4152095,4152095,4152095,4152095,5654184,3794640,3794640,2464175,2186703]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,68416455,103936882,105316058,155912106,174072210],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5877563,3794640,3746685,2472585,2186703]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,124344553,95481128,141506476,141506476,141506476,141506476,95481128,95481129,95481129,95481129,73371664,103936882,103936882,156873212,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,3147153,4152095,2741350,2741350,2741350,2741350,4152095,4152095,4152095,4152095,5466991,3794640,3794640,2456580,2186703]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906,126169906,126169906,126169906,126169906,134949641,134949641,161444801,134949641,134949641,118582932,103936882,134949641,134949641,134949641,134949641,103936882,103936882,103936882,103936882,71532417,108410833,108056114,156516474,174072210],[3096045,3096045,3096045,3096045,3096045,2885340,2885340,2380448,2885340,2885340,3308476,3794640,2885340,2885340,2885340,2885340,3794640,3794640,3794640,3794640,5613407,3639078,3651412,2462520,2186703]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920450,139618808,128920450,128920450,144651155,95481128,164615777,164615777,164615777,164615777,95481128,95481128,95481128,95481128,79854015,103936882,103936882,158130521,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2672292,4152095,2327641,2327641,2327641,2327641,4152095,4152095,4152095,4152095,5004076,3794640,3794640,2435641,2186703]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920450,128920450,139618808,128920450,128920450,120968862,95481128,137664876,137664876,137664876,137664876,95481128,95481128,95481128,95481128,72294063,103936882,103936882,156664202,174072210],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,3241671,4152095,2825713,2825713,2825713,2825713,4152095,4152095,4152095,4152095,5552775,3794640,3794640,2460060,2186703]⟩,
⟨48940,113539758064,10585456399,0,0,0,0,[153110343,153110343,153110343,153110343,153110343,146945236,146945236,158743758,146945236,146945236,138370971,104906014,157468808,157468808,157468808,157468808,104906014,104906014,104906014,104906014,77849230,110143924,107026643,157741676,174072210],[2519244,2519244,2519244,2519244,2519244,2621913,2621913,2425429,2621913,2621913,2810207,3760942,2446661,2446661,2446661,2446661,3760942,3760942,3760942,3760942,5142757,3578817,3687207,2442117,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920451,139618808,128920451,128920451,128461294,95481128,146191406,146191406,146191406,146191406,95481128,95481128,95481128,95481128,74685826,103936882,103936882,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,3031887,4152095,2638467,2638467,2638467,2638467,4152095,4152095,4152095,4152095,5362376,3794640,3794640,2452335,2186703]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570,162645570,162645570,162645570,162645570,165439181,165439181,195020559,165439181,165439181,145374696,115389175,165439181,165439181,165439181,165439181,115389175,115389175,115389175,115389175,80084986,116175383,112887400,158175320,174072210],[2360451,2360451,2360451,2360451,2360451,2313928,2313928,1933684,2313928,2313928,2656402,3397899,2313928,2313928,2313928,2313928,3397899,3397899,3397899,3397899,4988098,3375886,3483425,2434895,2186703]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587704,125587703,125587704,125587704,134462985,134462985,145259284,134462985,134462985,118155298,98260787,134462985,134462985,134462985,134462985,98260787,98260787,98260787,98260787,71395906,106197509,104848138,156489997,174072210],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,3320449,4034589,2896027,2896027,2896027,2896027,4034589,4034589,4034589,4034589,5624274,3716036,3762955,2462961,2186703]⟩]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg mn ≤ 114112859565997781 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 ![5000000000000,1490000000000,0,0] 114112859565997781 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_24_8_0_0 114112859565997781 ≤ 116599621029256402 := by decide +kernel
end p_25_24_8_0_0_v

namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443432428585,13563843167,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360520613892,64204431424,1440758891,0],
![1411448322,0,7774633457,632462663],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,266910890923,0,409089548],
![4094530840597,133637316369,66880874645,1309349224],
![42889165728390,0,0,175864130],
![0,697306174243,34756541574,0],
![21291107508497,204809052279,26723381751,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197233281,110239647055,19089215582,458211610]
  | some i => match i.val with
    | 1 => ![440665989386,120882274298,19119236049,406539177]
    | 3 => ![440665989386,120882274298,19119236049,406539177]
    | 4 => ![440665989386,120882274298,19119236049,406539177]
    | 5 => ![1844718760400,110239647055,19089215582,458211610]
    | 7 => ![1867562907113,110312039387,19089215582,449618860]
    | 9 => ![1788202913762,110239647055,20187565673,467869378]
    | 10 => ![2018624348251,110335608457,19089215582,447948434]
    | 12 => ![1903742281058,112542194964,22554971712,442299632]
    | 13 => ![2267691193040,110326118231,19089215582,447948434]
    | 15 => ![1949398356481,110326118231,19089215582,447948434]
    | 16 => ![2258742588448,114039772769,22203148611,380633295]
    | 17 => ![2103047202279,110343053320,19136786682,445941266]
    | 18 => ![2420526355312,118483431659,27053019918,358505333]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,115463911,112196064,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,115463910,112196064,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,115463911,112196064,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171802,126171802,139271728,126171802,126171802,129157959,101767890,146984224,146984224,146984224,146984224,101767890,101767890,101767890,101767890,74722124,115463910,112196064,156348149,174072210],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,3012527,3886331,2621263,2621263,2621263,2621263,3886331,3886331,3886331,3886331,5359486,3395806,3507463,2465324,2186703]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128245355,128245355,139271728,128245355,128245355,130271918,101767890,148251930,148251930,148251930,148251930,101767890,101767890,101767890,101767890,75077727,115463910,112196064,156417121,174072210],[3157213,3157213,3157213,3157213,3157213,3037933,3037933,2790426,3037933,3037933,2988064,3886331,2600152,2600152,2600152,2600152,3886331,3886331,3886331,3886331,5334476,3395806,3507463,2464175,2186703]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,126402051,101767891,143847948,143847948,143847948,143847948,101767891,101767891,101767891,101767891,73842373,115463910,113490706,156177514,174072210],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,3089545,3886331,2689930,2689930,2689930,2689930,3886331,3886331,3886331,3886331,5429520,3395806,3462448,2468165,2186703]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139271728,128920450,128920451,137638170,101767890,156634866,156634866,156634866,156634866,101767890,101767890,101767890,101767890,77429210,115463910,112196064,156873212,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,2826299,3886331,2460549,2460549,2460549,2460549,3886331,3886331,3886331,3886331,5171812,3395806,3507463,2456580,2186703]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169,126387169,126387169,126387169,126387169,130253063,130253063,155826127,130253063,130253063,132036131,114230227,150259638,150259638,150259638,150259638,114230227,114230227,114230227,114230227,75640905,117752897,116281594,156526355,174072210],[3089961,3089961,3089961,3089961,3089961,2988479,2988479,2474017,2988479,2988479,2949322,3436735,2566717,2566717,2566717,2566717,3436735,3436735,3436735,3436735,5295518,3331716,3372912,2462356,2186703]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128648619,128648619,139271728,128648619,128648619,149783485,101767890,170456466,170456466,170456466,170456466,101767890,101767890,101767890,101767890,81306284,115463910,112196064,157625205,174072210],[2790426,2790426,2790426,2790426,2790426,3026642,3026642,2790426,3026642,3026642,2574647,3886331,2230374,2230374,2230374,2230374,3886331,3886331,3886331,3886331,4912366,3395806,3507463,2444056,2186703]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128648619,128648619,139271728,128648619,128648619,134262479,101767890,152793265,152793265,152793265,152793265,101767890,101767890,101767890,101767890,76351609,115463910,112196064,156664202,174072210],[3006812,3006812,3006812,3006812,3006812,3026642,3026642,2790426,3026642,3026642,2900430,3886331,2524524,2524524,2524524,2524524,3886331,3886331,3886331,3886331,5246355,3395806,3507463,2460060,2186703]⟩,
⟨48940,113987692207,10492281162,0,0,0,0,[149955226,149955226,149955226,149955226,149955226,149953300,149953300,161993346,149953300,149953300,149347120,112965235,169959875,169959875,169959875,169959875,112965235,112965235,112965235,112965235,81166986,119241655,115866891,157598187,174072210],[2571787,2571787,2571787,2571787,2571787,2571819,2571819,2371313,2571819,2571819,2581914,3480719,2238644,2238644,2238644,2238644,3480719,3480719,3480719,3480719,4920651,3290032,3384523,2444506,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,141754911,101938934,161319796,161319796,161319796,161319796,101938934,101938934,101938934,101938934,78743372,115521617,112252137,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,2735894,3879100,2382530,2382530,2382530,2382530,3879100,3879100,3879100,3879100,5080904,3394191,3505514,2452335,2186703]⟩,
⟨50132,118429352127,9008180053,0,0,0,0,[160695859,160695859,160695859,160695859,160695859,158931257,158931257,190134817,158931257,158931257,157236230,130402978,178937833,170456466,170456466,178937833,130402978,130402978,130402978,130402978,83685377,123659143,121583510,158086651,174072210],[2392920,2392920,2392920,2392920,2392920,2422306,2422306,1992695,2422306,2422306,2450534,2985186,2127935,2230374,2230374,2127935,2985186,2985186,2985186,2985186,4770867,3166345,3224461,2436372,2186703]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171801,139271728,126171801,126171801,128449845,101767890,146178377,146178377,146178377,146178377,101767890,101767890,101767890,101767890,74496078,115463910,112196064,156304305,174072210],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,3032208,3886331,2638753,2638753,2638753,2638753,3886331,3886331,3886331,3886331,5377481,3395806,3507463,2466054,2186703]⟩]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg mn ≤ 115293066108427398 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 ![5000000000000,1490000000000,0,0] 115293066108427398 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_0_0_0 115293066108427398 ≤ 117710762844035632 := by decide +kernel
end p_25_25_0_0_0_v

namespace p_25_25_24_0_0_v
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
![0,8687230543,150170565,706345831],
![0,32548964370,7316715385,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,417349868673,0,1992675867],
![3492077870855,0,58649791649,0],
![0,0,0,196524127],
![41663864952020,719311528774,39954830462,0],
![20482783813184,191606748388,25234647733,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197249267,110239647055,19089215606,458211610]
  | some i => match i.val with
    | 1 => ![440666000434,120005281110,19119236049,406539177]
    | 3 => ![440666000434,120005281110,19119236049,406539177]
    | 4 => ![440666000434,120005281110,19119236049,406539177]
    | 5 => ![1844718776387,110239647055,19089215606,458211610]
    | 7 => ![1867562923098,110312039387,19089215606,449618860]
    | 9 => ![1788202598540,110239647055,20187565697,467868810]
    | 10 => ![2018624364237,110335608457,19089215606,447951293]
    | 12 => ![1902808672120,112581181573,22566265006,442467983]
    | 13 => ![2435113380827,110326118231,19089215606,447951293]
    | 15 => ![1949398372467,110326118231,19089215606,447951293]
    | 16 => ![2303720621537,113041715630,21757755060,388047286]
    | 17 => ![2103047218265,110343053320,19136786706,445941477]
    | 18 => ![2472320866011,116458168278,26483177325,351421086]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353500,103358207,100432974,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,90219102,90219102,107932151,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353500,103358206,100432974,148042798,167105505],[5098210,5098210,5098210,5098210,5098210,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353500,103358206,100432974,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171802,126171802,139271728,126171802,126171802,111577784,95481128,126977649,126977649,126977649,126977649,95481128,95481128,95481128,95481128,70664578,103358207,100432974,150042722,167105505],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,3528961,4152095,3073428,3073428,3073428,3073428,4152095,4152095,4152095,4152095,5682492,3819102,3942763,2570330,2286179]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128245355,128245355,139271728,128245355,128245355,112691742,95481128,128245355,128245355,128245355,128245355,95481128,95481128,95481128,95481128,71020181,103358207,100432974,150111694,167105505],[3157213,3157213,3157213,3157213,3157213,3037933,3037933,2790426,3037933,3037933,3490228,4152095,3037933,3037933,3037933,3037933,4152095,4152095,4152095,4152095,5654184,3819102,3942763,2569181,2286179]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,69784827,103949432,101727616,149872086,167105505],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5753356,3794203,3888033,2573171,2286179]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139271728,128920450,128920450,120057994,95481128,136628290,136628290,136628290,136628290,95481128,95481128,95481128,95481128,73371664,103358207,100432974,150567785,167105505],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,3267175,4152095,2848476,2848476,2848476,2848476,4152095,4152095,4152095,4152095,5466991,3819102,3942763,2561586,2286179]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191,126325191,126325191,126325191,126325191,130201256,130201256,155764149,130201256,130201256,114410432,103936882,130201256,130201256,130201256,130201256,103936882,103936882,103936882,103936882,71568827,107576428,104531812,150218109,167105505],[3091697,3091697,3091697,3091697,3091697,2989616,2989616,2475049,2989616,2989616,3430469,3794640,2989616,2989616,2989616,2989616,3794640,3794640,3794640,3794640,5610508,3668091,3773954,2567409,2286179]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128648619,128648619,139271728,128648619,128648619,140367370,95481128,159740748,159740748,159740748,159740748,95481128,95481128,95481128,95481128,79854900,103358207,100432974,151825266,167105505],[2790426,2790426,2790426,2790426,2790426,3026642,3026642,2790426,3026642,3026642,2766365,4152095,2408826,2408826,2408826,2408826,4152095,4152095,4152095,4152095,5004014,3819102,3942763,2540644,2286179]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128648619,128648619,139271728,128648619,128648619,116682304,95481128,132786690,132786690,132786690,132786690,95481128,95481128,95481128,95481128,72294063,103358207,100432974,150358775,167105505],[3006812,3006812,3006812,3006812,3006812,3026642,3026642,2790426,3026642,3026642,3361692,4152095,2932839,2932839,2932839,2932839,4152095,4152095,4152095,4152095,5552775,3819102,3942763,2565066,2286179]⟩,
⟨48940,112990084042,10699794651,0,0,0,0,[152941257,152941257,152941257,152941257,152941257,146945236,146945236,158743758,146945236,146945236,133960217,105077057,152449285,152449285,152449285,152449285,105077057,105077057,105077057,105077057,77809584,106595668,103578809,151428559,167105505],[2522059,2522059,2522059,2522059,2522059,2621913,2621913,2425429,2621913,2621913,2907068,3754995,2530252,2530252,2530252,2530252,3754995,3754995,3754995,3754995,5145499,3702192,3809777,2547251,2286179]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,124174736,95652172,141313221,141313221,141313221,141313221,95652172,95652172,95652172,95652172,74685826,103415913,100489047,150822678,167105505],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,3151908,4144864,2745594,2745594,2745594,2745594,4144864,4144864,4144864,4144864,5362376,3816663,3940392,2557341,2286179]⟩,
⟨50132,116404999806,9449708319,0,0,0,0,[164134427,164134427,164134427,164134427,164134427,161805512,161805512,193220375,161805512,161805512,142181719,113535403,161805512,161805512,161805512,161805512,113535403,113535403,113535403,113535403,80434084,112327824,109148734,151937604,167105505],[2335657,2335657,2335657,2335657,2335657,2374441,2374441,1955427,2374441,2374441,2726521,3460894,2374441,2374441,2374441,2374441,3460894,3460894,3460894,3460894,4964241,3502882,3613421,2538774,2286179]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171801,139271728,126171801,126171802,110869670,95481128,126171801,126171801,126171801,126171801,95481128,95481128,95481128,95481128,70438532,103358206,100432974,149998878,167105505],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,3553583,4152095,3095992,3095992,3095992,3095992,4152095,4152095,4152095,4152095,5700487,3819102,3942763,2571060,2286179]⟩]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg mn ≤ 110826917588387141 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 ![5000000000000,1490000000000,0,0] 110826917588387141 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_24_0_0 110826917588387141 ≤ 113262983827077929 := by decide +kernel
end p_25_25_24_0_0_v

namespace p_25_25_8_0_0_v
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
![0,8687230543,7466885949,706345831],
![0,32548964370,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,417343300022,0,454785727],
![3492077870854,0,61574870800,1610814995],
![43752279099431,0,0,0],
![0,703479318026,64688808537,0],
![21292518956820,204809052279,3845625032,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197233284,110239647055,19089215582,458211610]
  | some i => match i.val with
    | 1 => ![440665989388,120005281110,19119236049,406539900]
    | 3 => ![440665989388,120005281110,19119236049,406539900]
    | 4 => ![440665989388,120005281110,19119236049,406539900]
    | 5 => ![1844718760403,110239647055,19089215582,458211610]
    | 7 => ![1867562907116,110312039387,19089215582,449618860]
    | 9 => ![1788202913765,110239647055,20187565673,467868810]
    | 10 => ![2018624348254,110335608457,19089215582,447951540]
    | 12 => ![1902808661074,112581181573,22566261672,442467983]
    | 13 => ![2435113364843,110326118231,19089215582,447951540]
    | 15 => ![1949398356484,110326118231,19089215582,447951540]
    | 16 => ![2258742588451,113770999191,22203149069,380633295]
    | 17 => ![2103047202282,110343053320,19136786682,445940874]
    | 18 => ![2463790217475,116791725897,26453939822,352587851]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,90219102,90219102,107932151,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353501,103358206,103880808,154348225,174072210],[5098210,5098210,5098210,5098210,5098210,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3797010,2498629,2186703]⟩,
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,103358206,103880808,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3797010,2498629,2186703]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,90219102,90219102,107932151,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353501,103358206,103880808,154348225,174072210],[5098210,5098210,5098210,5098210,5098210,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3819102,3797010,2498629,2186703]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171802,126171802,139271728,126171802,126171802,111577784,95481128,126977649,126977649,126977649,126977649,95481128,95481128,95481128,95481128,70664578,103936882,103880808,156348149,174072210],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,3528961,4152095,3073428,3073428,3073428,3073428,4152095,4152095,4152095,4152095,5682492,3794640,3797010,2465324,2186703]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281,123985280,123985281,123985281,123985281,128245355,128245355,139271728,128245355,128245355,112691742,95481128,128245355,128245355,128245355,128245355,95481128,95481128,95481128,95481128,71020181,104075201,103880808,156417121,174072210],[3157213,3157213,3157213,3157213,3157213,3037933,3037933,2790426,3037933,3037933,3490228,4152095,3037933,3037933,3037933,3037933,4152095,4152095,4152095,4152095,5654184,3789830,3797010,2464175,2186703]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,69784827,103936882,105175450,156177514,174072210],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5753356,3794640,3751574,2468165,2186703]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139271728,128920450,128920451,120057994,95481128,136628290,136628290,136628290,136628290,95481128,95481128,95481128,95481128,73371664,104120234,103880808,156873212,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,3267175,4152095,2848476,2848476,2848476,2848476,4152095,4152095,4152095,4152095,5466991,3788264,3797010,2456580,2186703]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191,126325191,126325191,126325191,126325191,130201256,130201256,155764149,130201256,130201256,114410432,103936882,130201256,130201256,130201256,130201256,103936882,103936882,103936882,103936882,71568827,108410833,107979646,156523536,174072210],[3091697,3091697,3091697,3091697,3091697,2989616,2989616,2475049,2989616,2989616,3430469,3794640,2989616,2989616,2989616,2989616,3794640,3794640,3794640,3794640,5610508,3639078,3654071,2462403,2186703]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128648619,128648619,139271728,128648619,128648619,140367370,95481129,159740748,159740748,159740748,159740748,95481129,95481129,95481129,95481129,79854900,104102101,103880808,158130693,174072210],[2790426,2790426,2790426,2790426,2790426,3026642,3026642,2790426,3026642,3026642,2766365,4152095,2408826,2408826,2408826,2408826,4152095,4152095,4152095,4152095,5004014,3788895,3797010,2435638,2186703]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128648619,128648619,139271728,128648619,128648619,116682304,95481128,132786690,132786690,132786690,132786690,95481128,95481128,95481128,95481128,72294063,104102101,103880808,156664202,174072210],[3006812,3006812,3006812,3006812,3006812,3026642,3026642,2790426,3026642,3026642,3361692,4152095,2932839,2932839,2932839,2932839,4152095,4152095,4152095,4152095,5552775,3788895,3797010,2460060,2186703]⟩,
⟨48940,113719039537,10548163877,0,0,0,0,[149955226,149955226,149955226,149955226,149955226,149953300,149953300,161993346,149953300,149953300,131766945,106678473,149953300,149953300,149953300,149953300,106678473,106678473,106678473,106678473,77109440,110684208,107551636,157598187,174072210],[2571787,2571787,2571787,2571787,2571787,2571819,2571819,2371313,2571819,2571819,2955233,3699313,2571819,2571819,2571819,2571819,3699313,3699313,3699313,3699313,5193932,3560031,3668953,2444506,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,124174736,95652172,141313221,141313221,141313221,141313221,95652172,95652172,95652172,95652172,74685826,104134459,103936882,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,3151908,4144864,2745594,2745594,2745594,2745594,4144864,4144864,4144864,4144864,5362376,3787770,3794640,2452335,2186703]⟩,
⟨50132,116738407375,9376989325,0,0,0,0,[163568100,163568100,163568100,163568100,163568100,161332127,161332127,193007058,161332127,161332127,141765747,114361214,161332127,161332127,161332127,161332127,114361214,114361214,114361214,114361214,80301295,115840614,112562106,158217275,174072210],[2345088,2345088,2345088,2345088,2345088,2382324,2382324,1958004,2382324,2382324,2735656,3432180,2382324,2382324,2382324,2382324,3432180,3432180,3432180,3432180,4973135,3385259,3494736,2434197,2186703]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171802,139271728,126171802,126171802,110869670,95481128,126171801,126171801,126171801,126171801,95481128,95481128,95481128,95481128,70438532,103936882,103880808,156304305,174072210],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,3553583,4152095,3095992,3095992,3095992,3095992,4152095,4152095,4152095,4152095,5700487,3794640,3797010,2466054,2186703]⟩]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg mn ≤ 112970274235845090 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 ![5000000000000,1490000000000,0,0] 112970274235845090 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_25_8_0_0 112970274235845090 ≤ 115385160309876751 := by decide +kernel
end p_25_25_8_0_0_v

namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![272615191782,64108470022,9167820851,0],
![1411659713,0,0,633589118],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![22414,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,267225087047,70166457394,1784897090],
![5635389865472,171869390839,0,0],
![0,0,0,0],
![43085276824602,863568955929,35794233699,0],
![21977376907410,0,27642692903,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891699896923,111526199318,19936599126,428616648]
  | some i => match i.val with
    | 1 => ![440665755582,120671484442,19166807545,406539177]
    | 3 => ![440665755582,120671484442,19166807545,406539177]
    | 4 => ![440665755582,120671484442,19166807545,406539177]
    | 5 => ![1844718894796,110343053320,19136786553,446824836]
    | 7 => ![1867563041509,110343053320,19136786553,446824836]
    | 9 => ![1700297328065,110343053320,21268520031,477266176]
    | 10 => ![2018624482648,110343053320,19136786553,446824836]
    | 12 => ![1900992958869,112662731219,22624820128,426940534]
    | 13 => ![2267690996228,110343053320,19136786553,446824836]
    | 15 => ![1949398490877,110343053320,19136786553,446824836]
    | 16 => ![2220270837080,114286011047,22609344798,373871981]
    | 17 => ![2103047336675,110343053320,19136786553,446824836]
    | 18 => ![2434137844714,117951189248,26903277472,344620239]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,95097288,95097288,113768089,95097288,95097288,96857494,88680762,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,119449474,116068829,159592557,179897305],[5098210,5098210,5098210,5098210,5098210,4168321,4168321,3452803,4168321,4168321,4093911,4489125,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618809,128920451,128920451,129157959,101767890,146984224,146984224,146984224,146984224,101767890,101767890,101767890,101767890,74722124,119449474,116068829,161592482,179897305],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,3012527,3886331,2621263,2621263,2621263,2621263,3886331,3886331,3886331,3886331,5359486,3284213,3378869,2377988,2116346]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920451,128920451,139618809,128920451,128920451,130271918,101767890,148251930,148251930,148251930,148251930,101767890,101767890,101767890,101767890,75077727,119449474,116068829,161661454,179897305],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,2988064,3886331,2600152,2600152,2600152,2600152,3886331,3886331,3886331,3886331,5334476,3284213,3378869,2376840,2116346]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,122115492,101767890,138969762,138969762,138969762,138969762,101767891,101767891,101767891,101767891,72474001,119449475,118581910,161156438,179897305],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,3209566,3886331,2797057,2797057,2797057,2797057,3886331,3886331,3886331,3886331,5538451,3284213,3308504,2385250,2116346]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618809,128920451,128920451,137638170,101767890,156634866,156634866,156634866,156634866,101767890,101767890,101767890,101767890,77429210,119449474,116068829,162117545,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2826299,3886331,2460549,2460549,2460549,2460549,3886331,3886331,3886331,3886331,5171812,3284213,3378869,2369244,2116346]⟩,
⟨51784,112611270116,10759442446,0,0,0,0,[126204652,126204652,126204652,126204652,126204652,134978685,134978685,161479548,134978685,134978685,131902070,114310275,150107074,150107074,150107074,150107074,114310275,114310275,114310275,114310275,75598110,122709832,120180601,161762387,179897305],[3095072,3095072,3095072,3095072,3095072,2884702,2884702,2379869,2884702,2884702,2952266,3433951,2569258,2569258,2569258,2569258,3433951,3433951,3433951,3433951,5298478,3192925,3263742,2375159,2116346]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920451,128920451,139618809,128920451,128920451,149783485,101767890,170456466,170456466,170456466,170456466,101767891,101767890,101767890,101767890,81306284,119449474,116068829,162869537,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2574647,3886331,2230374,2230374,2230374,2230374,3886331,3886331,3886331,3886331,4912366,3284213,3378869,2356721,2116346]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618809,128920451,128920451,134262479,101767890,152793265,152793265,152793265,152793265,101767890,101767890,101767890,101767890,76351609,119449474,116068829,161908535,179897305],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,2900430,3886331,2524524,2524524,2524524,2524524,3886331,3886331,3886331,3886331,5246355,3284213,3378869,2372725,2116346]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144,147401144,147401144,147401144,147401144,152696561,152696561,164956868,152696561,152696561,147471120,114254632,167824950,167824950,167824950,167824950,114254632,114254632,114254632,114254632,80568121,123662234,120162360,162726364,179897305],[2614320,2614320,2614320,2614320,2614320,2526134,2526134,2321960,2526134,2526134,2613155,3435886,2274197,2274197,2274197,2274197,3435886,3435886,3435886,3435886,4956269,3166258,3264253,2359106,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,141754911,101767890,161319796,161319796,161319796,161319796,101767890,101767890,101767890,101767890,78743372,119449474,116068829,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2735894,3886331,2382530,2382530,2382530,2382530,3886331,3886331,3886331,3886331,5080904,3284213,3378869,2365000,2116346]⟩,
⟨50132,117897349144,9124214378,0,0,0,0,[161599520,161599520,161599520,161599520,161599520,164564801,164564801,170456466,164564801,164564801,157899979,129133696,179693191,179693191,179693191,179693191,129133696,129133696,129133696,129133696,83897262,128870973,125223682,163372080,179897305],[2377871,2377871,2377871,2377871,2377871,2328490,2328490,2230374,2328490,2328490,2439481,3013060,2118811,2118811,2118811,2118811,3013060,3013060,3013060,3013060,4758265,3020416,3122538,2348352,2116346]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,131448915,104547549,149591375,149591375,149591375,149591375,104547549,104547549,104547549,104547549,75453452,120387272,116980085,161734329,179897305],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,2962217,3773406,2577846,2577846,2577846,2577846,3773406,3773406,3773406,3773406,5308485,3257955,3353354,2375626,2116346]⟩]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg mn ≤ 118443977831867362 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 ![5000000000000,1490000000000,0,0] 118443977831867362 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_0_0_0 118443977831867362 ≤ 120908786565649624 := by decide +kernel
end p_25_8_0_0_0_v

namespace p_25_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5556871281,7419314452,707472286],
![0,35583362229,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2163499844703,314933059237,0,1649393940],
![4905576019436,146570833846,74116692441,0],
![44075751071935,0,0,0],
![0,864127777242,57285403630,0],
![21978788589539,0,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891699896923,111526199318,19936599126,428619902]
  | some i => match i.val with
    | 1 => ![440665755582,119794491253,19166807545,406539177]
    | 3 => ![440665755582,119794491253,19166807545,406539177]
    | 4 => ![440665755582,119794491253,19166807545,406539177]
    | 5 => ![1844718894796,110343053320,19136786552,446825163]
    | 7 => ![1867563041509,110343053320,19136786552,446825163]
    | 9 => ![1700297328065,110343053320,20306468038,490955528]
    | 10 => ![2018624482648,110343053320,19136786552,446825163]
    | 12 => ![1900469775229,112684587840,22127907124,427035001]
    | 13 => ![2435056531290,110343053320,19136786552,446825163]
    | 15 => ![1949398490877,110343053320,19136786552,446825163]
    | 16 => ![2306267522512,113076034855,21757765479,388047286]
    | 17 => ![2103047336675,110343053320,19136786552,446825163]
    | 18 => ![2449894532828,117335082260,26729924130,342465277]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481128,95097288,95097288,95097288,95097288,95481128,95481128,95481128,95481128,60353501,107343770,118664039,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3676180,3306205,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481128,95097288,95097288,95097288,95097288,95481128,95481128,95481128,95481128,60353501,107343770,118664039,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3676180,3306205,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,83563877,95481128,95097288,95097288,95097288,95097288,95481128,95481128,95481128,95481128,60353500,107343770,118664039,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,4778094,4152095,4168321,4168321,4168321,4168321,4152095,4152095,4152095,4152095,6689122,3676180,3306205,2411294,2116346]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618809,128920451,128920451,115864342,95481128,131855834,131855834,131855834,131855834,95481128,95481128,95481128,95481128,70664578,115439622,118664039,161592482,179897305],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,3384595,4152095,2953281,2953281,2953281,2953281,4152095,4152095,4152095,4152095,5682492,3396486,3306205,2377988,2116346]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985280,123985281,123985281,123985281,128920451,128920451,139618809,128920451,128920451,116978301,95481128,133123541,133123541,133123541,133123541,95481128,95481128,95481128,95481128,71020181,115718827,118664039,161661454,179897305],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,3353404,4152095,2925442,2925442,2925442,2925442,4152095,4152095,4152095,4152095,5654184,3388669,3306205,2376840,2116346]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,68416455,113674484,118664039,161156438,179897305],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5877563,3456058,3306205,2385250,2116346]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618809,128920451,128920451,124344553,95481128,141506476,141506476,141506476,141506476,95481128,95481128,95481128,95481128,73371664,117565119,118664039,162117545,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,3147153,4152095,2741350,2741350,2741350,2741350,4152095,4152095,4152095,4152095,5466991,3336974,3306205,2369244,2116346]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126169906,126169906,126169906,126169906,126169906,134949641,134949641,161444801,134949641,134949641,118582932,103936882,134949641,134949641,134949641,134949641,103936882,103936882,103936882,103936882,71532417,116121015,121955116,161760807,179897305],[3096045,3096045,3096045,3096045,3096045,2885340,2885340,2380448,2885340,2885340,3308476,3794640,2885340,2885340,2885340,2885340,3794640,3794640,3794640,3794640,5613407,3377408,3214056,2375185,2116346]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920451,128920451,139618809,128920451,128920451,144651155,95481128,164615777,164615777,164615777,164615777,95481128,95481128,95481128,95481128,79854015,118664039,118664039,163374854,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2672292,4152095,2327641,2327641,2327641,2327641,4152095,4152095,4152095,4152095,5004076,3306205,3306205,2348306,2116346]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618809,128920451,128920451,120968862,95481128,137664876,137664876,137664876,137664876,95481128,95481128,95481128,95481128,72294063,116719029,118664039,161908535,179897305],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,3241671,4152095,2825713,2825713,2825713,2825713,4152095,4152095,4152095,4152095,5552775,3360664,3306205,2372725,2116346]⟩,
⟨48940,113024387829,10692659085,0,0,0,0,[153110343,153110343,153110343,153110343,153110343,146945236,146945236,158743758,146945236,146945236,138370971,104906014,157468808,157468808,157468808,157468808,104906014,104906014,104906014,104906014,77849230,121080727,121753801,162986008,179897305],[2519244,2519244,2519244,2519244,2519244,2621913,2621913,2425429,2621913,2621913,2810207,3760942,2446661,2446661,2446661,2446661,3760942,3760942,3760942,3760942,5142757,3238539,3219693,2354782,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920450,139618808,128920450,128920450,128461294,95481128,146191406,146191406,146191406,146191406,95481128,95481128,95481128,95481128,74685826,118596947,118664039,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,3031887,4152095,2638467,2638467,2638467,2638467,4152095,4152095,4152095,4152095,5362376,3308083,3306205,2365000,2116346]⟩,
⟨50132,117281519311,9258532044,0,0,0,0,[162645570,162645570,162645570,162645570,162645570,165439181,165439181,195020559,165439181,165439181,145374696,115389175,165439181,165439181,165439181,165439181,115389175,115389175,115389175,115389175,80084986,122836155,127614558,163419653,179897305],[2360451,2360451,2360451,2360451,2360451,2313928,2313928,1933684,2313928,2313928,2656402,3397899,2313928,2313928,2313928,2313928,3397899,3397899,3397899,3397899,4988098,3189388,3055595,2347560,2116346]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,118155298,98260787,134462985,134462985,134462985,134462985,98260787,98260787,98260787,98260787,71395906,116013832,119575295,161734329,179897305],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,3320449,4034589,2896027,2896027,2896027,2896027,4034589,4034589,4034589,4034589,5624274,3380409,3280690,2375626,2116346]⟩]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg mn ≤ 116084450363697187 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 ![5000000000000,1490000000000,0,0] 116084450363697187 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_8_8_0_0 116084450363697187 ≤ 118555502414753497 := by decide +kernel
end p_25_8_8_0_0_v

namespace p_25_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443432428584,13563843167,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![360520613892,3528631646,2559738528,0],
![1411682128,60675799780,6655653820,632462663],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,266910890923,70166457394,1785575837],
![5635389865473,172183586962,0,0],
![0,0,0,0],
![43085276824602,863568955929,36210943395,0],
![21977376907409,0,27225983207,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197367676,110239647055,19089215056,458211610]
  | some i => match i.val with
    | 1 => ![440665755581,120882274298,19119236049,406539177]
    | 3 => ![440665755581,120882274298,19119236049,406539177]
    | 4 => ![440665755581,120882274298,19119236049,406539177]
    | 5 => ![1844718894795,110239647055,19089215056,458211610]
    | 7 => ![1867563041508,110312039387,19089215056,449618860]
    | 9 => ![1788202716949,110239647055,20187565147,467868810]
    | 10 => ![2018624482647,110335608457,19089215056,447948434]
    | 12 => ![1903742047253,112542194964,22554985400,442299632]
    | 13 => ![2435113168026,110326118231,19089215056,447948434]
    | 15 => ![1949398490876,110326118231,19089215056,447948434]
    | 16 => ![2303720376683,112948191717,21757765580,388047286]
    | 17 => ![2103047336674,110343053320,19136787056,445941435]
    | 18 => ![2436782634466,117847782982,26700014688,356281817]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,119449474,116068829,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3284213,3378869,2411294,2116346]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,119449474,116068829,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3284213,3378869,2411294,2116346]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171801,126171801,139271728,126171801,126171801,129157959,101767891,146984224,146984224,146984224,146984224,101767891,101767891,101767891,101767891,74722124,119449474,116068829,161592482,179897305],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,3012527,3886331,2621263,2621263,2621263,2621263,3886331,3886331,3886331,3886331,5359486,3284213,3378869,2377988,2116346]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985281,123985281,123985281,123985280,123985281,128245355,128245355,139271728,128245355,128245355,130271918,101767890,148251930,148251930,148251930,148251930,101767890,101767890,101767890,101767890,75077727,119449474,116068829,161661454,179897305],[3157213,3157213,3157213,3157213,3157213,3037933,3037933,2790426,3037933,3037933,2988064,3886331,2600152,2600152,2600152,2600152,3886331,3886331,3886331,3886331,5334476,3284213,3378869,2376840,2116346]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,126402051,101767890,143847948,143847948,143847948,143847948,101767891,101767891,101767891,101767891,73842373,119449474,117363471,161421846,179897305],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,3089545,3886331,2689930,2689930,2689930,2689930,3886331,3886331,3886331,3886331,5429520,3284213,3342620,2380830,2116346]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139271728,128920450,128920451,137638170,101767890,156634866,156634866,156634866,156634866,101767890,101767890,101767890,101767890,77429210,119449474,116068829,162117545,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,2826299,3886331,2460549,2460549,2460549,2460549,3886331,3886331,3886331,3886331,5171812,3284213,3378869,2369244,2116346]⟩,
⟨51784,112490788085,10786324554,0,0,0,0,[126387169,126387169,126387169,126387169,126387169,130253063,130253063,155826127,130253063,130253063,132036131,114230227,150259638,150259638,150259638,150259638,114230227,114230227,114230227,114230227,75640905,122685755,120154359,161770687,179897305],[3089961,3089961,3089961,3089961,3089961,2988479,2988479,2474017,2988479,2988479,2949322,3436735,2566717,2566717,2566717,2566717,3436735,3436735,3436735,3436735,5295518,3193599,3264477,2375021,2116346]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128648619,128648619,139271728,128648619,128648619,157947545,101767890,179747323,179747323,170456466,170456466,101767890,101767890,101767890,101767890,83912446,119449474,116068829,163375025,179897305],[2790426,2790426,2790426,2790426,2790426,3026642,3026642,2790426,3026642,3026642,2438688,3886331,2118157,2118157,2230374,2230374,3886331,3886331,3886331,3886331,4757362,3284213,3378869,2348303,2116346]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128648619,128648619,139271728,128648619,128648619,134262479,101767890,152793265,152793265,152793265,152793265,101767890,101767890,101767890,101767890,76351609,119449474,116068829,161908535,179897305],[3006812,3006812,3006812,3006812,3006812,3026642,3026642,2790426,3026642,3026642,2900430,3886331,2524524,2524524,2524524,2524524,3886331,3886331,3886331,3886331,5246355,3284213,3378869,2372725,2116346]⟩,
⟨48940,112896602201,10719239904,0,0,0,0,[152941257,152941257,152941257,152941257,152941257,146945236,146945236,158743758,146945236,146945236,151540392,111363819,172455861,172455861,172455861,170456466,111363819,111363819,111363819,111363819,81867130,122686936,119214664,162978318,179897305],[2522059,2522059,2522059,2522059,2522059,2621913,2621913,2425429,2621913,2621913,2545388,3536401,2206225,2206225,2206225,2230374,3536401,3536401,3536401,3536401,4879009,3193566,3290787,2354910,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,141754911,101938934,161319796,161319796,161319796,161319796,101938934,101938934,101938934,101938934,78743372,119507181,116124902,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,2735894,3879100,2382530,2382530,2382530,2382530,3879100,3879100,3879100,3879100,5080904,3282597,3377299,2365000,2116346]⟩,
⟨50132,117793989395,9146758008,0,0,0,0,[161775087,161775087,161775087,161775087,161775087,159833370,159833370,191214045,159833370,159833370,158028934,129133696,179839945,179839945,179839945,179839945,129133696,129133696,129133696,129133696,83938428,128682113,125040166,163380065,179897305],[2374947,2374947,2374947,2374947,2374947,2407283,2407283,1979660,2407283,2407283,2437333,3013060,2117039,2117039,2117039,2117039,3013060,3013060,3013060,3013060,4755817,3025704,3127677,2348219,2116346]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171802,139271728,126171801,126171802,128449845,101767890,146178377,146178377,146178377,146178377,101767891,101767890,101767890,101767890,74496078,119449474,116068829,161548638,179897305],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,3032208,3886331,2638753,2638753,2638753,2638753,3886331,3886331,3886331,3886331,5377481,3284213,3378869,2378719,2116346]⟩]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg mn ≤ 117355146511435122 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 ![5000000000000,1490000000000,0,0] 117355146511435122 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_0_0_0 117355146511435122 ≤ 119748124125641191 := by decide +kernel
end p_25_9_0_0_0_v

namespace p_25_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![443432428585,13563843167,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41236194911,0,706345831],
![0,0,7466885948,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,314618863115,71703920707,454785727],
![4905576019437,147175237719,0,1183482532],
![966887879693,0,2834552911,0],
![43108863192243,645855130794,56863622453,0],
![21978788589539,217982438701,3949794325,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1830197367676,110239647055,19089215056,458215153]
  | some i => match i.val with
    | 1 => ![440665755581,120005281110,19119236049,406539900]
    | 3 => ![440665755581,120005281110,19119236049,406539900]
    | 4 => ![440665755581,120005281110,19119236049,406539900]
    | 5 => ![1844718894795,110239647055,19089215056,458211610]
    | 7 => ![1867563041508,110312039387,19089215056,449618860]
    | 9 => ![1788202716949,110239647055,20187565147,472424833]
    | 10 => ![2018624482647,110335608457,19089215056,447948368]
    | 12 => ![1902808827446,112581181573,21440654045,442467983]
    | 13 => ![2435113168026,110326118231,19089215056,447948368]
    | 15 => ![1949398490876,110326118231,19089215056,447948368]
    | 16 => ![2303720376683,113041715630,21757765528,388047286]
    | 17 => ![2103047336674,110343053320,19136787056,445940959]
    | 18 => ![2470778414884,116518475249,26500156131,351632081]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119950516977,19109559587,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353500,107343770,119161199,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3292284,2411294,2116346]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,107343770,119161199,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3292284,2411294,2116346]⟩,
⟨66736,119950516977,19109559587,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,90219102,90219102,107932151,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,107343770,119161199,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3292284,2411294,2116346]⟩,
⟨53888,110189275972,12926732065,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,126171802,126171802,139271728,126171802,126171802,111577784,95481128,126977649,126977649,126977649,126977649,95481128,95481128,95481128,95481128,70664578,115439622,119071932,161592482,179897305],[3199677,3199677,3199677,3199677,3199677,3095992,3095992,2790426,3095992,3095992,3528961,4152095,3073428,3073428,3073428,3073428,4152095,4152095,4152095,4152095,5682492,3396486,3294784,2377988,2116346]⟩,
⟨49888,110261635739,10809486443,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128245355,128245355,139271728,128245355,128245355,112691742,95481128,128245355,128245355,128245355,128245355,95481128,95481128,95481128,95481128,71020181,115718827,119161199,161661454,179897305],[3157213,3157213,3157213,3157213,3157213,3037933,3037933,2790426,3037933,3037933,3490228,4152095,3037933,3037933,3037933,3037933,4152095,4152095,4152095,4152095,5654184,3388669,3292284,2376840,2116346]⟩,
⟨53272,110189275972,13942972578,0,0,0,0,[118716648,118716648,118716648,118716648,118716648,123841372,123841372,147285275,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,69784827,114748876,119071932,161421846,179897305],[3304732,3304732,3304732,3304732,3304732,3161242,3161242,2616250,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5753356,3418701,3294784,2380830,2116346]⟩,
⟨58946,110285194207,16483162052,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920450,139271728,128920450,128920451,120057994,95481128,136628290,136628290,136628290,136628290,95481128,95481128,95481128,95481128,73371664,117565119,119161199,162117545,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2790426,3019031,3019031,3267175,4152095,2848476,2848476,2848476,2848476,4152095,4152095,4152095,4152095,5466991,3336974,3292284,2369244,2116346]⟩,
⟨51784,112529757156,10777629724,0,0,0,0,[126325191,126325191,126325191,126325191,126325191,130201256,130201256,155764149,130201256,130201256,114410432,103936882,130201256,130201256,130201256,130201256,103936882,103936882,103936882,103936882,71568827,116149603,121933250,161767869,179897305],[3091697,3091697,3091697,3091697,3091697,2989616,2989616,2475049,2989616,2989616,3430469,3794640,2989616,2989616,2989616,2989616,3794640,3794640,3794640,3794640,5610508,3376607,3214669,2375068,2116346]⟩,
⟨46746,110275708249,8757101194,0,0,0,0,[139271728,139271728,139271728,139271728,139271728,128648619,128648619,139271728,128648619,128648619,139271728,95481128,159740748,159740748,159740748,159740748,95481128,95481128,95481128,95481128,79854900,119193469,119161199,163375025,179897305],[2790426,2790426,2790426,2790426,2790426,3026642,3026642,2790426,3026642,3026642,2790426,4152095,2408826,2408826,2408826,2408826,4152095,4152095,4152095,4152095,5004014,3291381,3292284,2348303,2116346]⟩,
⟨49416,110275708249,10639968499,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128648619,128648619,139271728,128648619,128648619,116682304,95481128,132786690,132786690,132786690,132786690,95481128,95481128,95481128,95481128,72294063,116719029,119161199,161908535,179897305],[3006812,3006812,3006812,3006812,3006812,3026642,3026642,2790426,3026642,3026642,3361692,4152095,2932839,2932839,2932839,2932839,4152095,4152095,4152095,4152095,5552775,3360664,3292284,2372725,2116346]⟩,
⟨48940,112990084042,10699794651,0,0,0,0,[152941257,152941257,152941257,152941257,152941257,146945236,146945236,158743758,146945236,146945236,133960217,105077057,152449285,152449285,152449285,152449285,105077057,105077057,105077057,105077057,77809584,121049599,122307034,162978318,179897305],[2522059,2522059,2522059,2522059,2522059,2621913,2621913,2425429,2621913,2621913,2907068,3754995,2530252,2530252,2530252,2530252,3754995,3754995,3754995,3754995,5145499,3239410,3204203,2354910,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,129133696,129133696,139618808,129133696,129133696,124174736,95652172,141313221,141313221,141313221,141313221,95652172,95652172,95652172,95652172,74685826,118596947,119217272,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3013060,3013060,2782804,3013060,3013060,3151908,4144864,2745594,2745594,2745594,2745594,4144864,4144864,4144864,4144864,5362376,3308083,3290714,2365000,2116346]⟩,
⟨50132,116465279648,9436560779,0,0,0,0,[164032035,164032035,164032035,164032035,164032035,161719924,161719924,193344177,161719924,161719924,142106512,113684709,161719924,161719924,161719924,161719924,113684709,113684709,113684709,113684709,80410076,123091402,127896960,163482707,179897305],[2337362,2337362,2337362,2337362,2337362,2375866,2375866,1953932,2375866,2375866,2728173,3455702,2375866,2375866,2375866,2375866,3455702,3455702,3455702,3455702,4965669,3182241,3047688,2346510,2116346]⟩,
⟨51867,110189275972,15729198776,0,0,0,0,[121504618,121504618,121504618,121504618,121504618,126171801,126171801,139271728,126171802,126171801,110869670,95481128,126171801,126171801,126171801,126171801,95481128,95481128,95481128,95481128,70438532,115262139,119071932,161548638,179897305],[3226670,3226670,3226670,3226670,3226670,3095992,3095992,2790426,3095992,3095992,3553583,4152095,3095992,3095992,3095992,3095992,4152095,4152095,4152095,4152095,5700487,3401456,3294784,2378719,2116346]⟩]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg mn ≤ 114941206898560002 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 ![5000000000000,1490000000000,0,0] 114941206898560002 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_8_0_0 114941206898560002 ≤ 117340869792404249 := by decide +kernel
end p_25_9_8_0_0_v

namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![818270773709,0,0,247940802],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![366821818987,13384403612,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41312228199,0,687057134],
![0,0,7419314453,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,460357147051,72749291143,1687663525],
![4905576019436,0,0,0],
![44075751071935,0,0,0],
![0,865274523275,35185792597,0],
![21978788589540,0,27416806655,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1741015684934,110343053320,19136786552,496337725]
  | some i => match i.val with
    | 1 => ![440665755582,119794491253,19166807545,406542488]
    | 3 => ![440665755582,119794491253,19166807545,406542488]
    | 4 => ![440665755582,119794491253,19166807545,406542488]
    | 5 => ![1844718876902,110343053320,19136786552,472489821]
    | 7 => ![1867563023614,110343053320,19136786552,467240378]
    | 9 => ![1864813326548,110343053320,19300203765,467868810]
    | 10 => ![2018624464752,110515048011,19136786552,467240378]
    | 12 => ![1903636982370,112684587840,21928557556,458940838]
    | 13 => ![2435056513394,110343053320,19136786552,467240378]
    | 15 => ![1949398472982,110343053320,19136786552,467240378]
    | 16 => ![2328057471149,113335130167,21542308672,399916204]
    | 17 => ![2103047318781,110343053320,19136786552,467240378]
    | 18 => ![2487399550856,115868551519,25725174848,359837192]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353501,107343770,117052263,159592557,179897305],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3351333,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353500,107343770,117052263,159592557,179897305],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3351333,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[83579282,83579282,83579282,83579282,83579282,90219102,90219102,107932151,90219102,90219102,79277319,95481128,90219102,90219102,90219102,90219102,95481128,95481128,95481128,95481128,60353501,107343770,117052263,159592557,179897305],[4777177,4777177,4777177,4777177,4777177,4411425,4411425,3655722,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3676180,3351333,2411294,2116346]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,122726252,122726252,139618808,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,69472026,114503277,117052263,161361176,179897305],[3199677,3199677,3199677,3199677,3199677,3192465,3192465,2782804,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5781749,3427240,3351333,2381840,2116346]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,123993959,123993959,139618808,123993959,123993959,108955956,95481128,123993959,123993959,123993959,123993959,95481128,95481129,95481129,95481129,69827629,114782482,117052263,161430148,179897305],[3157213,3157213,3157213,3157213,3157213,3156970,3156970,2782804,3156970,3156970,3620124,4152095,3156970,3156970,3156970,3156970,4152095,4152095,4152095,4152095,5749471,3417532,3351333,2380692,2116346]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[123802736,123802736,123802736,123802736,123802736,123841372,123841372,140811101,123841372,123841372,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,69784827,114748876,117052263,161421846,179897305],[3162324,3162324,3162324,3162324,3162324,3161242,3161242,2756620,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5753356,3418701,3351333,2380830,2116346]⟩,
⟨58946,110464553040,16443468392,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,116322208,95481128,132376894,132376894,132376894,132376894,95481128,95481128,95481128,95481128,72179112,116628774,117052263,161886239,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,3371775,4152095,2941838,2941838,2941838,2941838,4152095,4152095,4152095,4152095,5561926,3363191,3351333,2373096,2116346]⟩,
⟨51784,112633116905,10754567962,0,0,0,0,[126380193,126380193,126380193,126380193,126380193,125995835,125995835,150733062,125995835,125995835,110715045,103936882,125995835,125995835,125995835,125995835,103936882,103936882,103936882,103936882,70389172,115223384,120343340,161539064,179897305],[3090157,3090157,3090157,3090157,3090157,3100919,3100919,2558833,3100919,3100919,3558959,3794640,3100919,3100919,3100919,3100919,3794640,3794640,3794640,3794640,5704416,3402541,3259185,2378878,2116346]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,123993959,123993959,139618808,123993959,123993959,136628810,95481128,155486195,155486195,155486195,155486195,95481128,95481128,95481128,95481128,78661463,117052263,117052263,163143548,179897305],[2782804,2782804,2782804,2782804,2782804,3156970,3156970,2782804,3156970,3156970,2848465,4152095,2479678,2479678,2479678,2479678,4152095,4152095,4152095,4152095,5086570,3351333,3351333,2352158,2116346]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,123993959,123993959,139618808,123993959,123993959,112946518,95481128,128535294,128535294,128535294,128535294,95481128,95481128,95481129,95481128,71101511,115782684,117052263,161677229,179897305],[3006812,3006812,3006812,3006812,3006812,3156970,3156970,2782804,3156970,3156970,3481370,4152095,3029815,3029815,3029815,3029815,4152095,4152095,4152095,4152095,5647710,3386881,3351333,2376577,2116346]⟩,
⟨48940,113283366587,10638788651,0,0,0,0,[154556956,154556956,154556956,154556956,154556956,145487949,145487949,157169463,145487949,145487949,131411179,104130192,149548431,149548431,149548431,149548431,104130192,104130192,104130192,104130192,76995871,120410703,119887687,162820491,179897305],[2495153,2495153,2495153,2495153,2495153,2653915,2653915,2451646,2653915,2653915,2963046,3787918,2578561,2578561,2578561,2578561,3787918,3787918,3787918,3787918,5201788,3257299,3271943,2357538,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,123993959,123993959,139618808,123993959,123993959,120438950,95481129,137061825,137061825,137061825,137061825,95481129,95481129,95481129,95481129,73493274,117052263,117052263,162141132,179897305],[2782804,2782804,2782804,2782804,2782804,3156970,3156970,2782804,3156970,3156970,3256508,4152095,2838956,2838956,2838956,2838956,4152095,4152095,4152095,4152095,5457310,3351333,3351333,2368852,2116346]⟩,
⟨50132,115815648285,9578250843,0,0,0,0,[165135500,165135500,165135500,165135500,165135500,158390900,158390900,187689925,158390900,158390900,139181232,111819638,158390900,158390900,158390900,158390900,111819638,111819638,111819638,111819638,79476257,122358204,124818469,163301584,179897305],[2318986,2318986,2318986,2318986,2318986,2431305,2431305,2022225,2431305,2431305,2792413,3520552,2431305,2431305,2431305,2431305,3520552,3520552,3520552,3520552,5030207,3202770,3133884,2349526,2116346]⟩,
⟨45067,110292635720,10750848825,0,0,0,0,[115583958,115583958,115583958,115583958,115583958,116971401,116971401,139618808,116971401,116971401,102785095,95481128,116971401,116971401,116971401,116971401,95481128,95481128,95481128,95481128,67857743,113235806,117052263,161048071,179897305],[3392445,3392445,3392445,3392445,3392445,3353598,3353598,2782804,3353598,3353598,3843330,4152095,3353598,3353598,3353598,3353598,4152095,4152095,4152095,4152095,5928277,3471311,3351333,2387055,2116346]⟩]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg mn ≤ 114778233075871836 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 ![5000000000000,1490000000000,0,0] 114778233075871836 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_25_9_9_0_0 114778233075871836 ≤ 117147345763953507 := by decide +kernel
end p_25_9_9_0_0_v

namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985988110287,11841214964,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![674991923993,3171575505,2239717634,521581902],
![3648198769,79186879359,9246348012,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708962,426539621505,0,485898659],
![6102981255731,0,75053226633,1052379175],
![0,0,0,124542863],
![42451190241639,858055067835,53098350585,0],
![21975140390770,0,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563727090916,133158259901,20980702983,428493701]
  | some i => match i.val with
    | 1 => ![440665796022,123411226343,18350575204,406539117]
    | 3 => ![415912069843,123411226343,18350575204,431079839]
    | 4 => ![415912069843,123411226343,18350575204,431079839]
    | 5 => ![1398256506479,111876996292,18320554212,502105231]
    | 7 => ![1410799391070,111876996292,18320554212,502105231]
    | 9 => ![1294150233165,111880914838,18337172987,522485695]
    | 10 => ![1530204539011,112058236660,19089215592,480592818]
    | 12 => ![1326526905925,112037611394,20140640168,509688934]
    | 13 => ![1821273652333,111876996292,18320554212,502105231]
    | 15 => ![1461831079190,111876996292,18320554212,502105231]
    | 16 => ![1514756261489,114176978465,20546604357,443511179]
    | 17 => ![1578271906637,111876996292,18320554212,502105231]
    | 18 => ![1654825671425,114567952217,23363128757,403191876]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,105361683,105361683,133663588,105361683,105361683,125498240,94994938,142819394,142819394,142819394,142819394,94994938,94994938,94994938,94994938,67388104,127199363,123599381,159667295,179897305],[5498297,5498297,5498297,5498297,5498297,3745099,3745099,2913582,3745099,3745099,3114851,4172648,2712518,2712518,2712518,2712518,4172648,4172648,4172648,4172648,5970905,3067220,3168018,2410049,2116346]⟩,
⟨66736,123354930052,18341244523,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,103988013,103988013,133663588,103988013,103988013,124291168,94081255,141445723,141445723,141445723,141445723,94081254,94081255,94081255,94081255,67002778,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3792862,3792862,2913582,3792862,3792862,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,123354930052,18341244523,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,103988013,103988013,133663588,103988013,103988013,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3792862,3792862,2913582,3792862,3792862,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,111825888651,12563675157,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729132,149178449,107168382,169767924,169767924,169767924,169767924,107168382,107168382,107168382,107168382,74947391,127199362,123599381,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,3067220,3168018,2385632,2116346]⟩,
⟨49888,111825888651,10470593963,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729133,123729133,133663588,123729133,123729133,149790076,107168382,170463967,170463967,170456466,170463967,107168382,107168382,107168382,107168383,75142637,127199362,123599381,161171355,179897305],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,2574537,3682279,2230284,2230284,2230374,2230284,3682279,3682279,3682279,3682279,5329985,3067220,3168018,2385002,2116346]⟩,
⟨53272,111829805434,13597127793,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841373,144101885,107228136,163990697,163990697,163990697,163990697,107228136,107228136,107228136,107228136,73326831,127204870,123618970,160819163,179897305],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,2684354,3680201,2338050,2338050,2338050,2338050,3680201,3680201,3680201,3680201,5470560,3067066,3167469,2390867,2116346]⟩,
⟨58946,112007047489,16102101037,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920450,128920450,155612677,109932106,177090198,170456466,177090198,177090198,109932106,109932106,109932106,109932106,77001350,127454100,124505412,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2150251,2230374,2150251,2150251,3586182,3586182,3586182,3586182,5201409,3060088,3142650,2378998,2116346]⟩,
⟨51784,111986431501,10898857252,0,0,0,0,[106074363,106074363,106074363,106074363,106074363,128329675,128329675,146945236,128329675,128329675,145680671,110271876,165787386,165787386,165787386,165787386,110271876,110271876,110271876,110271876,73830817,127425110,125745118,160916916,179897305],[3720318,3720318,3720318,3720318,3720318,3035572,3035572,2621913,3035572,3035572,2649683,3574368,2308130,2308130,2308130,2308130,3574368,3574368,3574368,3574368,5430440,3060900,3107938,2389239,2116346]⟩,
⟨46746,111825888651,8422897433,0,0,0,0,[133663588,133663588,133663588,133663588,133663588,123729133,123729133,133663588,123729133,123729133,150004538,107168382,170456466,193242650,193242650,193242650,107168382,107168382,107168382,107168383,81532247,127199362,123599381,162410676,179897305],[2913582,2913582,2913582,2913582,2913582,3164385,3164385,2913582,3164385,3164385,2570965,3682279,2230374,1955158,1955158,1955158,3682279,3682279,3682279,3682279,4898927,3067220,3168018,2364363,2116346]⟩,
⟨49416,111825888651,10306061035,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,150004538,107168382,173295900,173295900,173295900,173295900,107168382,107168382,107168382,107168382,75937018,127199362,123599381,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2570965,3682279,2196079,2196079,2196079,2196079,3682279,3682279,3682279,3682279,5275034,3067220,3168018,2382436,2116346]⟩,
⟨48940,114124836182,10463753704,0,0,0,0,[121125925,121125925,121125925,121125925,121125925,138765395,138765395,149907141,138765395,138765395,154859348,115173299,176232895,176232895,176232895,176232895,115173299,115173299,115173299,115173299,76760870,129900050,126223634,161485225,179897305],[3237273,3237273,3237273,3237273,3237273,2801545,2801545,2572587,2801545,2801545,2490117,3403943,2160605,2160605,2160605,2160605,3403943,3403943,3403943,3403943,5218044,2996231,3094540,2379775,2116346]⟩,
⟨54848,111825888651,13103679841,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,150004538,107168382,170456466,179757626,170456466,179757626,107168382,107168382,107168382,107168382,77749586,127199362,123599381,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2570965,3682279,2230374,2118033,2230374,2118033,3682279,3682279,3682279,3682279,5149650,3067220,3168018,2376581,2116346]⟩,
⟨50132,114515634055,9861794880,0,0,0,0,[132326452,132326452,132326452,132326452,132326452,146548147,146548147,170456466,146548147,146548147,161689604,122389716,184005857,184005857,184005857,184005857,122389716,122389716,122389716,122389716,78941250,130224409,129543513,161908129,179897305],[2942946,2942946,2942946,2942946,2942946,2630633,2630633,2230374,2630633,2630633,2376371,3201888,2066722,2066722,2066722,2066722,3201888,3201888,3201888,3201888,5067216,2989108,3004061,2372732,2116346]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,141492755,141492755,152853488,141492755,141492755,157247331,116625275,170456466,178950466,178950466,178950466,116625275,116625275,116625275,116625275,77523171,130389916,126699636,161633080,179897305],[3127630,3127630,3127630,3127630,3127630,2741651,2741651,2523521,2741651,2741651,2450349,3363289,2230374,2127782,2127782,2127782,3363289,3363289,3363289,3363289,5165312,2985473,3081213,2377312,2116346]⟩]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg mn ≤ 120529884800103107 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 ![5000000000000,1490000000000,0,0] 120529884800103107 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_0_0_0_0 120529884800103107 ≤ 123074978152687207 := by decide +kernel
end p_26_0_0_0_0_v

namespace p_26_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985988110287,13051018216,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41356486631,8235546794,616752866],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2003288038950,311605451113,0,2006735863],
![3492077870854,105744417561,58649791649,0],
![0,0,0,182464130],
![41663864952020,720786494071,39159848659,0],
![20482783813184,190131783092,26029629536,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563726935591,133158259901,20980702983,428493410]
  | some i => match i.val with
    | 1 => ![440665677614,123411226343,18350575204,406539117]
    | 3 => ![415912314699,123411226343,18350575204,431079839]
    | 4 => ![415912314699,123411226343,18350575204,431079839]
    | 5 => ![1398256388071,110632180286,18320554762,537544258]
    | 7 => ![1410799272662,110632180286,18320554762,537544258]
    | 9 => ![1294150114758,110671111585,18337173537,536841799]
    | 10 => ![1530204751812,110848433408,19089215242,528363761]
    | 12 => ![1322953824302,111256382033,20140610579,511050751]
    | 13 => ![1821273533925,110632180286,18320554762,537544258]
    | 15 => ![1461830960782,110632180286,18320554762,537544258]
    | 16 => ![1661981218084,111397311029,19089025257,505072450]
    | 17 => ![1578272119437,110667193040,18320554762,537544258]
    | 18 => ![1660943868429,113524345471,23363118189,424990496]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,105361683,105361683,133663588,105361683,105361683,92583405,95481128,105361683,105361683,105361683,105361683,95481128,95481128,95481128,95481128,60738826,103358206,100432974,148117535,167105505],[5498297,5498297,5498297,5498297,5498297,3745099,3745099,2913582,3745099,3745099,4292007,4152095,3745099,3745099,3745099,3745099,4152095,4152095,4152095,4152095,6644697,3819102,3942763,2602390,2286179]⟩,
⟨66736,123354930052,18341244523,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,103988013,103988013,133663588,103988013,103988013,91376334,95481128,103988013,103988013,103988013,103988013,95481128,95481128,95481128,95481128,60353500,103358207,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3792862,3792862,2913582,3792862,3792862,4352974,4152095,3792862,3792862,3792862,3792862,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,123354930052,18341244523,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,103988013,103988013,133663588,103988013,103988013,91376334,95481128,103988013,103988013,103988013,103988013,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3792862,3792862,2913582,3792862,3792862,4352974,4152095,3792862,3792862,3792862,3792862,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,110581632622,12839693883,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726253,133663588,122726253,122726253,116263615,95481128,132310214,132310214,132310214,132310214,95481128,95481128,95481128,95481128,68298113,103358207,100432974,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,3373415,4152095,2943303,2943303,2943303,2943303,4152095,4152095,4152095,4152095,5888304,3819102,3942763,2577973,2286179]⟩,
⟨49888,110581632622,10740159715,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,122726253,122726253,133663588,122726253,122726253,116875241,95481128,133006257,133006257,133006257,133006257,95481128,95481128,95481128,95481128,68493359,103358207,100432974,149621595,167105505],[3486008,3486008,3486008,3486008,3486008,3192465,3192465,2913582,3192465,3192465,3356290,4152095,2928017,2928017,2928017,2928017,4152095,4152095,4152095,4152095,5870582,3819102,3942763,2577343,2286179]⟩,
⟨53272,110620546409,13852055203,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841373,111187050,95540882,126532986,126532986,126532986,126532986,95540882,95540882,95540882,95540882,66677553,103378366,100452563,149269403,167105505],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,3542547,4149569,3085879,3085879,3085879,3085879,4149569,4149569,4149569,4149569,6035402,3818250,3941934,2583208,2286179]⟩,
⟨58946,110797788464,16369720512,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,122697843,96262062,139632488,139632488,139632488,139632488,96262062,96262062,96262062,96262062,70352072,104290628,101339006,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3193260,4119082,2782503,2782503,2782503,2782503,4119082,4119082,4119082,4119082,5707370,3782340,3904461,2571339,2286179]⟩,
⟨51784,111205553574,11073087752,0,0,0,0,[105788652,105788652,105788652,105788652,105788652,128131397,128131397,146945236,128131397,128131397,112591605,97735247,128131397,128131397,128131397,128131397,97735247,97735247,97735247,97735247,67125920,105142089,102578712,149356368,167105505],[3730253,3730253,3730253,3730253,3730253,3041124,3041124,2621913,3041124,3041124,3493710,4056805,3041124,3041124,3041124,3041124,4056805,4056805,4056805,4056805,5994704,3752734,3852054,2581760,2286179]⟩,
⟨46746,110581632622,8691146886,0,0,0,0,[133663588,133663588,133663588,133663588,133663588,122726253,122726253,133663588,122726253,122726253,136891323,95481128,155784940,155784940,155784940,155784940,95481128,95481128,95481128,95481128,74882969,103358207,100432974,150860916,167105505],[2913582,2913582,2913582,2913582,2913582,3192465,3192465,2913582,3192465,3192465,2842700,4152095,2474703,2474703,2474703,2474703,4152095,4152095,4152095,4152095,5347948,3819102,3942763,2556704,2286179]⟩,
⟨49416,110581632622,10574072664,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,122726253,122726253,133663588,122726253,122726253,119363717,95481128,135838190,135838190,135838190,135838190,95481128,95481128,95481128,95481128,69287740,103358207,100432974,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3192465,3192465,2913582,3192465,3192465,3286614,4152095,2865827,2865827,2865827,2865827,4152095,4152095,4152095,4152095,5798477,3819102,3942763,2574777,2286179]⟩,
⟨48940,111346419174,11041695052,0,0,0,0,[132898641,132898641,132898641,132898641,132898641,128919170,128919170,139270344,128919170,128919170,129123699,98244170,146945236,146945236,146945236,146945236,98244170,98244170,98244170,98244170,72403359,104290398,101338783,150379974,167105505],[2930381,2930381,2930381,2930381,2930381,3019067,3019067,2790456,3019067,3019067,3013340,4035291,2621913,2621913,2621913,2621913,4035291,4035291,4035291,4035291,5544074,3782348,3904471,2564713,2286179]⟩,
⟨54848,110616629626,13373076425,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,125041764,95481128,142299915,142299915,142299915,142299915,95481128,95481128,95481128,95481128,71100308,103358207,100432974,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3127632,4152095,2723926,2723926,2723926,2723926,4152095,4152095,4152095,4152095,5647805,3819102,3942763,2568922,2286179]⟩,
⟨50132,113472496773,10089311894,0,0,0,0,[132815680,132815680,132815680,132815680,132815680,146887662,146887662,170456466,146887662,146887662,129073108,105300116,146887662,146887662,146887662,146887662,105300116,105300116,105300116,105300116,72387209,109475469,106377107,150376841,167105505],[2932203,2932203,2932203,2932203,2932203,2623177,2623177,2230374,2623177,2623177,3014757,3747239,2623177,2623177,2623177,2623177,3747239,3747239,3747239,3747239,5545360,3602060,3709792,2564765,2286179]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,141492755,141492755,152853488,141492755,141492755,124332497,104938021,141492755,141492755,141492755,141492755,104938021,104938021,104938021,104938021,70873893,106548760,103533229,150083320,167105505],[3127630,3127630,3127630,3127630,3127630,2741651,2741651,2523521,2741651,2741651,3147491,3759829,2741651,2741651,2741651,2741651,3759829,3759829,3759829,3759829,5665829,3703823,3811703,2569653,2286179]⟩]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg mn ≤ 112379647982142523 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 ![5000000000000,1490000000000,0,0] 112379647982142523 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_24_24_0_0 112379647982142523 ≤ 114970830652015069 := by decide +kernel
end p_26_24_24_0_0_v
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

namespace p_26_2_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![258746693413,0,0,418606697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1269702745346,10764455764,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![631738816398,82369162123,2381624511,487705386],
![3435622735,0,9087822139,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1728218884093,426539621505,0,529045867],
![6102981255730,0,75053226633,1133774829],
![0,0,0,0],
![42451190241639,642185191136,28451134192,0],
![21975352966803,215869876701,28597010719,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1221094176103,132231647232,21154875279,457960328]
  | some i => match i.val with
    | 1 => ![440665796022,123337587377,18367194200,406538938]
    | 3 => ![415912069843,123337587377,18367194200,432250768]
    | 4 => ![415912069843,123337587377,18367194200,432250768]
    | 5 => ![1072235574713,112943048232,18337173206,535981745]
    | 7 => ![1191031960523,112943048232,18337173206,535981745]
    | 9 => ![1001984822316,112957674038,18337173206,564092817]
    | 10 => ![1173516966518,113047173750,18716751559,525358311]
    | 12 => ![1001984822316,112943048232,20238817485,564092817]
    | 13 => ![1376606041222,112943048232,18337173206,535981745]
    | 15 => ![1109179288287,112943048232,18337173206,535981745]
    | 16 => ![1109448892407,112957674038,18337173206,535981745]
    | 17 => ![1198454354071,112943048232,18337173206,535981745]
    | 18 => ![1063863446182,113142440724,19212883743,529649360]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123281324212,18357856043,135946600,2863447,100334165,3946940,[67220893,67220893,67220893,67220893,67220893,109273199,109273199,133784840,109273199,109273199,126826202,96000129,144330640,144330640,144330640,144330640,96000129,96000129,96000129,96000129,67388104,127199363,123599381,159667295,179897305],[5986083,5986083,5986083,5986083,5986083,3609093,3609093,2910920,3609093,3609093,3077669,4130155,2679330,2679330,2679330,2679330,4130155,4130155,4130155,4130155,5970905,3067220,3168018,2410049,2116346]⟩,
⟨66736,123281324212,18357856043,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,107899529,107899529,133784840,107899529,107899529,125619131,95086446,142956970,142956970,142956970,142956970,95086446,95086446,95086446,95086446,67002779,127199362,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3656856,3656856,2910920,3656856,3656856,3111466,4168780,2709496,2709496,2709496,2709496,4168780,4168780,4168780,4168780,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,123281324212,18357856043,128310011,3036123,94698049,4185199,[64841802,64841802,64841802,64841802,64841802,107899529,107899529,133784840,107899529,107899529,125619131,95086446,142956970,142956970,142956970,142956970,95086446,95086446,95086446,95086446,67002779,127199363,123599381,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3656856,3656856,2910920,3656856,3656856,3111466,4168780,2709496,2709496,2709496,2709496,4168780,4168780,4168780,4168780,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,112891461030,12327294602,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,123422441,123422441,133784840,123422441,123422441,145006297,107168382,165019935,165019935,165019935,165019935,107168382,107168382,107168382,107168382,73191624,127199362,123599381,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3172972,3172972,2910920,3172972,3172972,2664493,3682279,2320910,2320910,2320910,2320910,3682279,3682279,3682279,3682279,5481324,3067220,3168018,2391303,2116346]⟩,
⟨49888,112891461030,10239739691,0,0,0,0,[114470738,114470738,114470738,114470738,114470738,123422441,123422441,133784840,123422441,123422441,150799194,107168382,171612363,171612363,170456466,171612363,107168382,107168382,107168382,107168382,75040854,127199363,123599381,161151613,179897305],[3428372,3428372,3428372,3428372,3428372,3172972,3172972,2910920,3172972,3172972,2557732,3682279,2216413,2216413,2230374,2216413,3682279,3682279,3682279,3682279,5337026,3067220,3168018,2385330,2116346]⟩,
⟨53272,112906080256,13370235169,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,123841372,123841373,133784840,123841373,123841373,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72098070,127199363,123599381,160580834,179897305],[4117423,4117423,4117423,4117423,4117423,3161242,3161242,2910920,3161242,3161242,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5568377,3067220,3168018,2394836,2116346]⟩,
⟨58946,112995539707,15883339164,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,136554239,126404937,126404937,149945107,108533158,170456466,170640395,170456466,170456466,108533158,108533158,108533158,108533158,74768209,127345713,124046795,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2850103,3089464,3089464,2571955,3634825,2230374,2228153,2230374,2230374,3634825,3634825,3634825,3634825,5355886,3063123,3155491,2386211,2116346]⟩,
⟨51784,112891461030,10696925884,0,0,0,0,[96301307,96301307,96301307,96301307,96301307,123422442,123422442,147661536,123422442,123422442,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72098070,127199362,125841252,160580834,179897305],[4117423,4117423,4117423,4117423,4117423,3172972,3172972,2609984,3172972,3172972,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5568377,3067220,3105247,2394836,2116346]⟩,
⟨46746,112891461030,8193170431,0,0,0,0,[132306361,132306361,132306361,132306361,132306361,123422442,123422442,133784840,123422442,123422442,151161141,107168382,181910524,170456466,170456466,170456466,107168382,107168382,107168382,107168382,77929574,127199363,123599381,161711906,179897305],[2943387,2943387,2943387,2943387,2943387,3172972,3172972,2910920,3172972,3172972,2551704,3682279,2092030,2230374,2230374,2230374,3682279,3682279,3682279,3682279,5137199,3067220,3168018,2376000,2116346]⟩,
⟨49416,112891461030,10076537703,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,123422442,123422442,133784840,123422442,123422442,146807789,107168382,167070068,167070068,167070068,167070068,107168382,107168382,107168382,107168382,73766703,127199363,123599381,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3172972,3172972,2910920,3172972,3172972,2624931,3682279,2286769,2286769,2286769,2286769,3682279,3682279,3682279,3682279,5435544,3067220,3168018,2389446,2116346]⟩,
⟨48940,112906080256,10717268364,0,0,0,0,[106629731,106629731,106629731,106629731,106629731,123841373,123841373,133784840,123841373,123841373,146820929,107168383,167085022,167085022,167085022,167085022,107168383,107168383,107168383,107168383,73770898,127199363,123599381,160905294,179897305],[3701008,3701008,3701008,3701008,3701008,3161242,3161242,2910920,3161242,3161242,2624643,3682279,2286520,2286520,2286520,2286520,3682279,3682279,3682279,3682279,5435210,3067220,3168018,2389432,2116346]⟩,
⟨54848,112891461030,12866293513,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133784840,123422442,123422442,151161141,107168382,170456466,172024265,172024265,170456466,107168382,107168382,107168382,107168382,75156396,127199362,123599381,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2910920,3172972,3172972,2551704,3682279,2230374,2211438,2211438,2230374,3682279,3682279,3682279,3682279,5329034,3067220,3168018,2384957,2116346]⟩,
⟨50132,113090763825,10172571061,0,0,0,0,[102248492,102248492,102248492,102248492,102248492,129133696,129133696,140174012,129133696,129133696,144598035,109452383,164555325,164555325,164555325,164555325,109452383,109452383,109452383,109452383,73061297,127479613,124631593,160767660,179897305],[3866014,3866014,3866014,3866014,3866014,3013060,3013060,2770611,3013060,3013060,2673458,3602863,2328647,2328647,2328647,2328647,3602863,3602863,3602863,3602863,5491699,3059374,3139117,2391724,2116346]⟩,
⟨65075,132171383093,21144232591,0,0,0,0,[117360035,117360035,117360035,117360035,117360035,138223181,138223181,154124246,138223181,138223181,152265127,115255930,173280623,173280623,173280623,173280623,115255930,115255930,115255930,115255930,75508815,130581036,126885346,161242378,179897305],[3342716,3342716,3342716,3342716,3342716,2813452,2813452,2502359,2813452,2813452,2533319,3401630,2196263,2196263,2196263,2196263,3401630,3401630,3401630,3401630,5304655,2981276,3076013,2383819,2116346]⟩]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg mn ≤ 118434374875055729 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 ![5000000000000,1490000000000,0,0] 118434374875055729 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_26_2_0_0_0 118434374875055729 ≤ 120979870382710958 := by decide +kernel
end p_26_2_0_0_0_v

namespace p_27_0_0_0_0_v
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
![691569848777,5465641839,4953760426,0],
![3749129285,76892813024,6532305221,555349512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708962,223220378367,0,452176300],
![6102981255731,203319243140,75053226633,1067188776],
![0,0,0,143455622],
![42451190241639,858055067835,29027179900,0],
![21975039460255,0,28020965008,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627694836,111526199318,19936599126,462261488]
  | some i => match i.val with
    | 1 => ![440665548339,123411226343,18350575204,406539173]
    | 3 => ![437124433370,123411226343,18350575204,410049830]
    | 4 => ![437124433370,123411226343,18350575204,410049830]
    | 5 => ![1398256506480,100557674335,18320554212,482365829]
    | 7 => ![1410799391071,100557674335,18320554212,477587997]
    | 9 => ![1294150233166,100561592881,18337172987,522485695]
    | 10 => ![1530204539012,100738914704,19089215592,446825205]
    | 12 => ![1386488160348,100828038996,21334703395,486848705]
    | 13 => ![1821273652334,100557674335,18320554212,468337619]
    | 15 => ![1461831079191,100557674335,18320554212,468337619]
    | 16 => ![1569855886108,102059857332,20000978733,426610646]
    | 17 => ![1578271906638,100557674335,18320554212,468337619]
    | 18 => ![1746705803515,103449243249,23496899878,386568693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,124463855,94211968,141642244,141642244,141642244,141642244,94211968,94211968,94211968,94211968,67057904,127199363,123599381,159603249,179897305],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,3143813,4209750,2738368,2738368,2738368,2738368,4209750,4209750,4209750,4209750,6000877,3067220,3168018,2411116,2116346]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,124291168,94081255,141445723,141445723,141445723,141445723,94081254,94081255,94081255,94081255,67002779,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002778,127199363,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729133,123729132,133663588,123729132,123729132,149178449,107168382,169767924,169767924,169767924,169767924,107168382,107168382,107168382,107168382,74947391,127199362,123599381,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,3067220,3168018,2385632,2116346]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729133,123729133,133663588,123729133,123729133,149790076,107168383,170463967,170463967,170463967,170456466,107168383,107168383,107168383,107168383,75142637,127199362,123599381,161171355,179897305],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,2574537,3682279,2230284,2230284,2230284,2230374,3682279,3682279,3682279,3682279,5329985,3067220,3168018,2385002,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841372,123841373,144101885,107228136,163990697,163990697,163990697,163990697,107228136,107228136,107228136,107228136,73326831,127204870,123618970,160819163,179897305],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,2684354,3680201,2338050,2338050,2338050,2338050,3680201,3680201,3680201,3680201,5470560,3067066,3167469,2390867,2116346]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,155612677,109932106,170456466,177090198,177090198,170456466,109932106,109932106,109932106,109932106,77001350,127454100,124505412,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2230374,2150251,2150251,2230374,3586182,3586182,3586182,3586182,5201409,3060088,3142650,2378998,2116346]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098,110869098,110869098,110869098,110869098,129702140,129702140,155657105,129702140,129702140,148604575,112485103,169114845,169114845,169114845,169114845,112485103,112485103,112485103,112485103,74764197,127579366,127152578,161097953,179897305],[3553603,3553603,3553603,3553603,3553603,3000577,3000577,2476832,3000577,3000577,2594279,3497413,2252717,2252717,2252717,2252717,3497413,3497413,3497413,3497413,5356164,3056581,3068530,2386224,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729133,123729133,133663588,123729133,123729133,169806158,107168383,193242650,193242650,193242650,170456466,107168383,107168383,107168383,107168383,81532247,127199363,123599381,162410676,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2241204,3682279,1955158,1955158,1955158,2230374,3682279,3682279,3682279,3682279,4898927,3067220,3168018,2364363,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168382,170456466,173295900,170456466,170456466,107168382,107168382,107168382,107168382,75937018,127199362,123599381,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2230374,2196079,2230374,2230374,3682279,3682279,3682279,3682279,5275034,3067220,3168018,2382436,2116346]⟩,
⟨48940,102013165910,12983114553,0,0,0,0,[125531925,125531925,125531925,125531925,125531925,135080394,135080394,145926265,135080394,135080394,157546195,113211500,179290579,179290579,179290579,179290579,113211500,113211500,113211500,113211500,77618575,129238181,125580497,161651585,179897305],[3113908,3113908,3113908,3113908,3113908,2882469,2882469,2644290,2882469,2882469,2445372,3472156,2123674,2123674,2123674,2123674,3472156,3472156,3472156,3472156,5158712,3010766,3112548,2377004,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729132,123729132,157956599,107168383,179757626,170456466,170456466,170456466,107168382,107168382,107168383,107168382,77749586,127199362,123599381,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2230374,2230374,2230374,3682279,3682279,3682279,3682279,5149650,3067220,3168018,2376581,2116346]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,147545180,147545180,171432456,147545180,147545180,166169974,125781098,170456466,189104604,189104604,170456466,125781098,125781098,125781098,125781098,80371491,130390842,129701191,162185537,179897305],[2781602,2781602,2781602,2781602,2781602,2611922,2611922,2218586,2611922,2611922,2301758,3106931,2230374,2005138,2005138,2230374,3106931,3106931,3106931,3106931,4968279,2985453,3000598,2368112,2116346]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,151878527,112882808,172840664,172840664,172840664,172840664,112882808,112882808,112882808,112882808,75809321,129127288,125472742,161300664,179897305],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,2539757,3483585,2201577,2201577,2201577,2201577,3483585,3483585,3483585,3483585,5283867,3013240,3115565,2382848,2116346]⟩]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg mn ≤ 117221782431233506 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 ![5000000000000,1490000000000,0,0] 117221782431233506 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_0_0_0_0 117221782431233506 ≤ 119683806469052836 := by decide +kernel
end p_27_0_0_0_0_v

namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003419,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1502907771118,31840200972,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5037485140,8734407033,0],
![0,36452136576,0,530468984],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,3],
![0,0,0,0],
![0,0,0,0],
![1903448084968,458457055232,68544146514,631291322],
![4905576019437,0,0,1206284390],
![388788753435,0,0,0],
![43686962318501,867174615092,37842415407,0],
![21978788589540,0,28965328474,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![811521028165,112310749595,19788518501,541848886]
  | some i => match i.val with
    | 1 => ![440665755582,125621681924,17851714966,407046737]
    | 3 => ![440665755582,125621681924,17851714966,407046737]
    | 4 => ![440665755582,125621681924,17851714966,407046737]
    | 5 => ![757384844359,91709862445,17821693972,623827924]
    | 7 => ![911200668846,93085016024,19202532680,565464554]
    | 9 => ![716630240104,91760385436,17845947649,623825215]
    | 10 => ![829017069469,95438758685,19788428760,541848806]
    | 12 => ![663752154641,91709862445,18255818863,668099999]
    | 13 => ![1024775164306,91709862445,17821693972,623827924]
    | 15 => ![829652328318,91709862445,17821693972,623827924]
    | 16 => ![635058101886,91787693291,17821693972,699658583]
    | 17 => ![835597529756,91726810227,17821693972,623825215]
    | 18 => ![652276663841,91709862445,18229998847,679638398]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,109528488,109528488,130023911,109528488,109528488,96244859,95481128,109528488,109528488,109528488,109528488,95481128,95481128,95481128,95481128,60353500,107343770,112095597,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,3600216,3600216,2993511,3600216,3600216,4119809,4152095,3600216,3600216,3600216,3600216,4152095,4152095,4152095,4152095,6689122,3676180,3510957,2411294,2116346]⟩,
⟨66736,125564391264,17842608695,135946601,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,109528488,109528488,130023911,109528488,109528488,96244859,95481128,109528488,109528488,109528488,109528488,95481128,95481128,95481128,95481128,60353500,107343770,112095597,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,3600216,3600216,2993511,3600216,3600216,4119809,4152095,3600216,3600216,3600216,3600216,4152095,4152095,4152095,4152095,6689122,3676180,3510957,2411294,2116346]⟩,
⟨66736,125564391264,17842608695,135946601,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,109528488,109528488,130023911,109528488,109528488,96244859,95481128,109528488,109528488,109528488,109528488,95481128,95481128,95481128,95481128,60353500,107343770,112095597,159592557,179897305],[6952844,6952844,6952844,6952844,6952844,3600216,3600216,2993511,3600216,3600216,4119809,4152095,3600216,3600216,3600216,3600216,4152095,4152095,4152095,4152095,6689122,3676180,3510957,2411294,2116346]⟩,
⟨53888,91667826948,17035425647,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,118912827,118912828,130023911,118912828,118912828,110219299,95481128,125431668,125431668,125431668,125431668,95481128,95481128,95481128,95481128,64814475,110846351,111602123,160457803,179897305],[4247622,4247622,4247622,4247622,4247622,3299239,3299239,2993511,3299239,3299239,3576197,4152095,3116715,3116715,3116715,3116715,4152095,4152095,4152095,4152095,6213383,3554394,3528115,2396885,2116346]⟩,
⟨49888,93042361916,14540010052,0,0,0,0,[112443253,112443253,112443253,112443253,112443253,129687917,129687917,140100816,129687917,129687917,117719877,100447085,133967469,133967469,133967469,133967469,100447085,100447085,100447085,100447085,67208838,112726311,113723587,160922210,179897305],[3498869,3498869,3498869,3498869,3498869,3000889,3000889,2772219,3000889,3000889,3332641,3942166,2906909,2906909,2906909,2906909,3942166,3942166,3942166,3942166,5987177,3489026,3454351,2389151,2116346]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006,88433006,88433006,88433006,88433006,120359971,120359971,130023911,120359971,120359971,108231976,95481128,123170056,123170056,123170056,123170056,95481128,95481128,95481128,95481128,64180074,110348245,111922456,160334755,179897305],[4501638,4501638,4501638,4501638,4501638,3258720,3258720,2993511,3258720,3258720,3645297,4152095,3180039,3180039,3180039,3180039,4152095,4152095,4152095,4152095,6278513,3571713,3516977,2398934,2116346]⟩,
⟨58946,95395045751,19778480619,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,129406794,129406794,144178889,129406794,129406794,113712322,102456783,129406794,129406794,129406794,129406794,102456783,102456783,102456783,102456783,65929531,111721849,114382427,160674078,179897305],[3863766,3863766,3863766,3863766,3863766,3007063,3007063,2682663,3007063,3007063,3454742,3857209,3007063,3007063,3007063,3007063,3857209,3857209,3857209,3857209,6103299,3523952,3431442,2393283,2116346]⟩,
⟨51784,91667826948,15432370767,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,118912827,118912828,133191276,118912828,118912828,105653454,95481128,120235648,120235648,120235648,120235648,95481128,95481128,95481128,95481128,63356948,109701959,111602123,160175102,179897305],[4876593,4876593,4876593,4876593,4876593,3299239,3299239,2923954,3299239,3299239,3734953,4152095,3262200,3262200,3262200,3262200,4152095,4152095,4152095,4152095,6363019,3594185,3528115,2401592,2116346]⟩,
⟨46746,91667826948,12768778742,0,0,0,0,[126458483,126458483,126458483,126458483,126458483,118912827,118912827,130023911,118912827,118912827,123258143,95481128,140270120,140270120,140270120,140270120,95481128,95481128,95481128,95481128,68976784,111602123,111602123,161265119,179897305],[3087965,3087965,3087965,3087965,3087965,3299239,3299239,2993511,3299239,3299239,3177572,4152095,2768501,2768501,2768501,2768501,4152095,4152095,4152095,4152095,5826702,3528115,3528115,2383440,2116346]⟩,
⟨49416,91667826948,14648089390,0,0,0,0,[102380079,102380079,102380079,102380079,102380079,118912827,118912827,130023911,118912827,118912827,113743308,95481128,129442057,129442057,129442057,129442057,95481128,95481128,95481128,95481128,65939422,111602123,111602123,160675996,179897305],[3860451,3860451,3860451,3860451,3860451,3299239,3299239,2993511,3299239,3299239,3453665,4152095,3006289,3006289,3006289,3006289,4152095,4152095,4152095,4152095,6102401,3528115,3528115,2393251,2116346]⟩,
⟨48940,91745622782,15118876640,0,0,0,0,[78366912,78366912,78366912,78366912,78366912,118643332,118643332,130023911,118643332,118643332,104254254,95481128,118643332,118643332,118643332,118643332,95481128,95481128,95481128,95481128,62910290,109351261,112095597,160088469,179897305],[5106946,5106946,5106946,5106946,5106946,3306784,3306784,2993511,3306784,3306784,3783604,4152095,3306784,3306784,3306784,3306784,4152095,4152095,4152095,4152095,6408875,3606379,3510957,2403035,2116346]⟩,
⟨54848,91684767106,17590683230,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,130023911,119398268,119398268,114033215,95481128,129771976,129771976,129771976,129771976,95481128,95481128,95481128,95481128,66031967,111709578,111709578,160693946,179897305],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,2993511,3285647,3285647,3443585,4152095,2999043,2999043,2999043,2999043,4152095,4152095,4152095,4152095,6094001,3524379,3524379,2392952,2116346]⟩,
⟨50132,91667826948,14845093767,0,0,0,0,[80491693,80491693,80491693,80491693,80491693,118912828,118912828,133002899,118912828,118912828,105093883,95481128,119598846,119598846,119598846,119598846,95481128,95481128,95481128,95481128,63178320,109561707,111602123,160140456,179897305],[4960815,4960815,4960815,4960815,4960815,3299239,3299239,2928091,3299239,3299239,3754410,4152095,3280031,3280031,3280031,3280031,4152095,4152095,4152095,4152095,6381358,3599061,3528115,2402169,2116346]⟩,
⟨57995,112259446831,19778529406,0,0,0,0,[100142655,100142655,100142655,100142655,100142655,128435888,128435888,144178889,128435888,128435888,112859167,102456783,128435888,128435888,128435888,128435888,102456783,102456783,102456783,102456783,65657183,111508013,114382427,160621253,179897305],[3955035,3955035,3955035,3955035,3955035,3032598,3032598,2682663,3032598,3032598,3484407,3857209,3032598,3032598,3032598,3032598,3857209,3857209,3857209,3857209,6128020,3531387,3431442,2394163,2116346]⟩]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg mn ≤ 108857076094360674 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 ![5000000000000,1490000000000,0,0] 108857076094360674 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_10_0_0 108857076094360674 ≤ 111323003787187569 := by decide +kernel
end p_27_10_10_0_0_v

namespace p_27_10_8_0_0_v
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
![0,3639145772,0,0],
![0,37693035367,8280957488,644523245],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1945051542310,294966972013,0,1732277149],
![4905576019437,164258575080,71155212550,0],
![640602671463,0,0,0],
![43435148400474,650521620730,60246883520,0],
![21978788589538,215884502506,3949794326,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1129491768949,113097445143,19640032964,497867092]
  | some i => match i.val with
    | 1 => ![440665755581,123612441670,18305164509,407709847]
    | 3 => ![440665755581,123612441670,18305164509,407709847]
    | 4 => ![440665755581,123612441670,18305164509,407709847]
    | 5 => ![1072235574714,91864579596,18275143516,524989126]
    | 7 => ![1138707114453,93272324046,19688716025,493647923]
    | 9 => ![1001984822317,91879205402,18337173319,564092817]
    | 10 => ![1173517173687,92619997209,20412245041,477714425]
    | 12 => ![996684025658,92070160812,18999700356,567043481]
    | 13 => ![1376680232037,91864579596,18275143516,509773639]
    | 15 => ![1109179288288,91864579596,18275143516,509773639]
    | 16 => ![1112391684317,91864579596,18275143516,509773639]
    | 17 => ![1198454354072,91864579596,18275143516,509773639]
    | 18 => ![1198341941057,93869357973,20910097988,469021435]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,94216138,95481128,107219764,107219764,107219764,107219764,95481128,95481128,95481128,95481128,60353501,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,4209539,4152095,3680492,3680492,3680492,3680492,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,94216138,95481128,107219764,107219764,107219764,107219764,95481128,95481128,95481128,95481128,60353500,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,4209539,4152095,3680492,3680492,3680492,3680492,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,107219764,107219764,133332273,107219764,107219764,94216138,95481128,107219764,107219764,107219764,107219764,95481128,95481128,95481128,95481128,60353500,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3680492,3680492,2920858,3680492,3680492,4209539,4152095,3680492,3680492,3680492,3680492,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,123422442,123422441,133332273,123422442,123422442,113603304,95481128,129282729,129282729,129282729,129282729,95481128,95481128,95481128,95481128,66542346,112203008,115173299,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3172972,3172972,2920858,3172972,3172972,3458533,4152095,3009787,3009787,3009787,3009787,4152095,4152095,4152095,4152095,6047674,3507222,3403943,2391303,2116346]⟩,
⟨49888,93229585679,14499448373,0,0,0,0,[109441754,109441754,109441754,109441754,109441754,132971458,132971458,143647998,132971458,132971458,116844663,100564777,132971458,132971458,132971458,132971458,100564777,100564777,100564777,100564777,67577065,113015428,116839873,160993631,179897305],[3603232,3603232,3603232,3603232,3603232,2928782,2928782,2694321,2928782,2928782,3357146,3937191,2928782,2928782,2928782,2928782,3937191,3937191,3937191,3937191,5953754,3478974,3357280,2387961,2116346]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306,96301306,96301306,96301306,96301306,123841372,123841373,133784840,123841372,123841372,110177639,95533945,125384257,125384257,125384257,125384257,95533945,95533945,95533945,95533945,65448792,111344392,115246414,160580834,179897305],[4117423,4117423,4117423,4117423,4117423,3161242,3161242,2910920,3161242,3161242,3577645,4149862,3118042,3118042,3118042,3118042,4149862,4149862,4149862,4149862,6148261,3537077,3401896,2394836,2116346]⟩,
⟨58946,92577552290,20402016277,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,133003330,133003330,148730244,133003330,133003330,118542114,98209094,134903189,134903189,134903189,134903189,98209094,98209094,98209094,98209094,68118931,113440881,116523531,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,2928082,2928082,2592187,2928082,2928082,3309618,4036774,2886360,2886360,2886360,2886360,4036774,4036774,4036774,4036774,5904569,3464180,3366138,2386211,2116346]⟩,
⟨51784,91880669446,15384881071,0,0,0,0,[95791824,95791824,95791824,95791824,95791824,125090086,125090086,138618627,125090086,125090086,109919144,95691377,125090086,125090086,125090086,125090086,95691377,95691377,95691377,95691377,65366274,111279603,115543606,160564829,179897305],[4138961,4138961,4138961,4138961,4138961,3126279,3126279,2804768,3126279,3126279,3586633,4143207,3126279,3126279,3126279,3126279,4143207,4143207,4143207,4143207,6156732,3539329,3393575,2395102,2116346]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422441,133332273,123422441,123422441,128449016,95481128,146177434,146177434,146177434,146177434,95481128,95481128,95481128,95481128,71281451,115461775,115173299,161712130,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3032231,4152095,2638774,2638774,2638774,2638774,4152095,4152095,4152095,4152095,5633385,3395866,3403943,2375996,2116346]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,123422442,123422442,133332273,123422442,123422442,115404796,95481128,131332862,131332862,131332862,131332862,95481128,95481128,95481128,95481128,67117425,112654537,115173299,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3172972,3172972,2920858,3172972,3172972,3397462,4152095,2964766,2964766,2964766,2964766,4152095,4152095,4152095,4152095,5995475,3491522,3403943,2389446,2116346]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591,106912591,106912591,106912591,106912591,123422442,123422442,133332273,123422442,123422442,115561450,95481128,131511137,131511137,131511137,131511137,95481128,95481128,95481128,95481128,67167433,112693801,115173299,160914179,179897305],[3691173,3691173,3691173,3691173,3691173,3172972,3172972,2920858,3172972,3172972,3393075,4152095,2960851,2960851,2960851,2960851,4152095,4152095,4152095,4152095,5990936,3490157,3403943,2389284,2116346]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,119758147,95481128,136287059,136287059,136287059,136287059,95481128,95481128,95481128,95481128,68507118,113745670,115173299,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3275570,4152095,2855970,2855970,2855970,2855970,4152095,4152095,4152095,4152095,5869333,3453583,3403943,2384957,2116346]⟩,
⟨50132,93826351031,14374301511,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,136280811,136280811,152559187,136280811,136280811,119752657,102720787,136280811,136280811,136280811,136280811,102720787,102720787,102720787,102720787,68505366,113744294,118279534,161173683,179897305],[3403943,3403943,3403943,3403943,3403943,2856107,2856107,2528422,2856107,2856107,3275724,3846048,2856107,2856107,2856107,2856107,3846048,3846048,3846048,3846048,5869492,3453631,3316971,2384963,2116346]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055,108556055,108556055,108556055,108556055,132460061,132460061,143095541,132460061,132460061,116395289,100292523,132460061,132460061,132460061,132460061,100292523,100292523,100292523,100292523,67433614,112902796,116750619,160965808,179897305],[3634028,3634028,3634028,3634028,3634028,2940012,2940012,2706453,2940012,2940012,3369728,3948700,2940012,2940012,2940012,2940012,3948700,3948700,3948700,3948700,5966774,3482890,3359779,2388425,2116346]⟩]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg mn ≤ 111043349358314159 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 ![5000000000000,1490000000000,0,0] 111043349358314159 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_10_8_0_0 111043349358314159 ≤ 113511827910092704 := by decide +kernel
end p_27_10_8_0_0_v

namespace p_27_11_8_0_0_v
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
![0,4051477010,0,644523245],
![0,37280704130,8280957488,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1979081242420,294920241072,71155212550,1732277149],
![4905576019436,164305306021,0,0],
![640602671463,0,0,0],
![43435148400474,650565876580,35599851724,0],
![21978788589538,215840246657,28596826122,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206202127,94581240497,18706156153,537251348]
  | some i => match i.val with
    | 1 => ![440665755582,123612441670,18305164509,407709847]
    | 3 => ![440665755582,123612441670,18305164509,407709847]
    | 4 => ![440665755582,123612441670,18305164509,407709847]
    | 5 => ![1072235574715,91864579596,18275143516,524989126]
    | 7 => ![1150461602186,93090089346,19505685320,488266471]
    | 9 => ![1008211551399,91879205402,18337173319,560626801]
    | 10 => ![1173517173688,92619997209,20412245041,477714425]
    | 12 => ![998078252850,91995365344,19002837367,566267438]
    | 13 => ![1376680232038,91864579596,18275143516,509773639]
    | 15 => ![1109179288289,91864579596,18275143516,509773639]
    | 16 => ![1112391684318,91864579596,18275143516,509773639]
    | 17 => ![1198454354073,91864579596,18275143516,509773639]
    | 18 => ![1218280910563,93089707134,22088829521,462039446]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,92556737,95481129,105331334,105331334,105331334,105331334,95481129,95481129,95481129,95481129,60353500,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,4293354,4152095,3746154,3746154,3746154,3746154,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,92556737,95481129,105331334,105331334,105331334,105331334,95481129,95481129,95481129,95481129,60353500,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,4293354,4152095,3746154,3746154,3746154,3746154,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,92556737,95481129,105331334,105331334,105331334,105331334,95481129,95481129,95481129,95481129,60353500,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,4293354,4152095,3746154,3746154,3746154,3746154,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,123422442,123422442,133332273,123422442,123422442,111943903,95481128,127394300,127394300,127394300,127394300,95481129,95481128,95481128,95481128,66542346,112203008,115173299,160792938,179897305],[3831998,3831998,3831998,3831998,3831998,3172972,3172972,2920858,3172972,3172972,3516231,4152095,3061762,3061762,3061762,3061762,4152095,4152095,4152095,4152095,6047674,3507222,3403943,2391303,2116346]⟩,
⟨49888,93047432956,14538911421,0,0,0,0,[110571478,110571478,110571478,110571478,110571478,131735323,131735323,142312611,131735323,131735323,115758446,99906691,131735323,131735323,131735323,131735323,99906691,99906691,99906691,99906691,67760039,113159092,116624132,161029121,179897305],[3563951,3563951,3563951,3563951,3563951,2955928,2955928,2723647,2955928,2955928,3387560,3965010,2955928,2955928,2955928,2955928,3965010,3965010,3965010,3965010,5937145,3473978,3363321,2387370,2116346]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764,96899764,96899764,96899764,96899764,123841372,123841372,133784840,123841372,123841372,108821875,95533945,123841372,123841372,123841372,123841372,95533945,95533945,95533945,95533945,65545720,111420497,115246414,160599634,179897305],[4092124,4092124,4092124,4092124,4092124,3161242,3161242,2910920,3161242,3161242,3624786,4149862,3161242,3161242,3161242,3161242,4149862,4149862,4149862,4149862,6138310,3534430,3401896,2394523,2116346]⟩,
⟨58946,92577552290,20402016277,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,133003330,133003330,148730244,133003330,133003330,116882713,98209094,133014760,133014760,133014760,133014760,98209094,98209094,98209094,98209094,68118931,113440881,116523531,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,2928082,2928082,2592187,2928082,2928082,3356081,4036774,2927831,2927831,2927831,2927831,4036774,4036774,4036774,4036774,5904569,3464180,3366138,2386211,2116346]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[95925816,95925816,95925816,95925816,95925816,123279022,123279022,138641513,123279022,123279022,108327727,95481129,123279022,123279022,123279022,123279022,95481129,95481129,95481129,95481129,65387976,111296642,115461775,160569038,179897305],[4133297,4133297,4133297,4133297,4133297,3176988,3176988,2804265,3176988,3176988,3641968,4152095,3176988,3176988,3176988,3176988,4152095,4152095,4152095,4152095,6154504,3538737,3395866,2395032,2116346]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422442,123422442,133332273,123422442,123422442,126789616,95481128,144289004,144289004,144289004,144289004,95481129,95481129,95481128,95481128,71281451,115461775,115173299,161712130,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3078693,4152095,2680245,2680245,2680245,2680245,4152095,4152095,4152095,4152095,5633385,3395866,3403943,2375996,2116346]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,123422442,123422442,133332273,123422442,123422442,113745396,95481128,129444432,129444432,129444432,129444432,95481128,95481129,95481129,95481129,67117425,112654537,115173299,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3172972,3172972,2920858,3172972,3172972,3453592,4152095,3006236,3006236,3006236,3006236,4152095,4152095,4152095,4152095,5995475,3491522,3403943,2389446,2116346]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591,106912591,106912591,106912591,106912591,123422441,123422441,133332273,123422441,123422441,113902049,95481128,129622707,129622707,129622707,129622707,95481128,95481128,95481128,95481128,67167433,112693801,115173299,160914179,179897305],[3691173,3691173,3691173,3691173,3691173,3172972,3172972,2920858,3172972,3172972,3448145,4152095,3002321,3002321,3002321,3002321,4152095,4152095,4152095,4152095,5990936,3490157,3403943,2389284,2116346]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,118098747,95481128,134398629,134398629,134398629,134398629,95481128,95481128,95481128,95481128,68507118,113745670,115173299,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3322033,4152095,2897441,2897441,2897441,2897441,4152095,4152095,4152095,4152095,5869333,3453583,3403943,2384957,2116346]⟩,
⟨50132,93047050916,14544273420,0,0,0,0,[117089639,117089639,117089639,117089639,117089639,135498862,135498862,161159704,135498862,135498862,119065543,99905311,135498862,135498862,135498862,135498862,99905311,99905311,99905311,99905311,68815743,113987989,117183718,161233884,179897305],[3350287,3350287,3350287,3350287,3350287,2873279,2873279,2385196,2873279,2873279,3294963,3965069,2873279,2873279,2873279,2873279,3965069,3965069,3965069,3965069,5841320,3445157,3347653,2383960,2116346]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,126171801,126171801,136302384,126171801,126171801,110869670,96944817,126171801,126171801,126171801,126171801,96944817,96944817,96944817,96944817,66199425,111933760,115653140,160726426,179897305],[3921503,3921503,3921503,3921503,3921503,3095992,3095992,2855633,3095992,3095992,3553583,4090220,3095992,3095992,3095992,3095992,4090220,4090220,4090220,4090220,6078801,3516584,3390508,2392411,2116346]⟩]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg mn ≤ 108605515141138656 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 ![5000000000000,1490000000000,0,0] 108605515141138656 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_8_0_0 108605515141138656 ≤ 111002162422811850 := by decide +kernel
end p_27_11_8_0_0_v

namespace p_27_11_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1025631537535,31842924400,163204781,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5355388565,8280957488,637435703],
![0,35976792575,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2176873314298,459401940266,71155212550,1732277149],
![4905576019437,0,0,0],
![44075751071935,0,0,0],
![0,866229730061,35600337413,0],
![21978788589539,0,28596340433,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1088011721500,91864579596,18111938735,516861182]
  | some i => match i.val with
    | 1 => ![440665755580,124335603968,18141959728,407709847]
    | 3 => ![440665755580,124335603968,18141959728,407709847]
    | 4 => ![440665755580,124335603968,18141959728,407709847]
    | 5 => ![1185909151018,91864579596,18111938735,516861182]
    | 7 => ![1301371918306,93833213926,19175420640,487097408]
    | 9 => ![1206003600664,91879205402,18173968540,516237999]
    | 10 => ![1252199368710,93269224326,20268565468,457249022]
    | 12 => ![1110078635990,91864579596,19091633449,516858496]
    | 13 => ![1376875314134,91864579596,18111938735,516861182]
    | 15 => ![1109179288287,91864579596,18111938735,516861182]
    | 16 => ![1120135350589,91864579596,18111938735,516861182]
    | 17 => ![1198454354071,91864579596,18111938735,516861182]
    | 18 => ![1232807445293,92521690790,19367773270,488971169]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124278891848,18132722892,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,94355146,94355146,127591959,94355146,94355146,82911743,95481129,94355146,94355146,94355146,94355146,95481129,95481129,95481129,95481129,60353501,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4202518,4202518,3056228,4202518,4202518,4816880,4152095,4202518,4202518,4202518,4202518,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨66736,124278891848,18132722892,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,94355146,94355146,127591959,94355146,94355146,82911743,95481129,94355146,94355146,94355146,94355146,95481129,95481129,95481129,95481129,60353500,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4202518,4202518,3056228,4202518,4202518,4816880,4152095,4202518,4202518,4202518,4202518,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨66736,124278891848,18132722892,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,94355146,94355146,127591959,94355146,94355146,82911743,95481129,94355146,94355146,94355146,94355146,95481129,95481129,95481129,95481129,60353501,107343770,115173299,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4202518,4202518,3056228,4202518,4202518,4816880,4152095,4202518,4202518,4202518,4202518,4152095,4152095,4152095,4152095,6689122,3676180,3403943,2411294,2116346]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[113978375,113978375,113978375,113978375,113978375,122726252,122726252,133332273,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481129,95481128,95481128,95481128,68311832,113592338,115173299,161136146,179897305],[3445492,3445492,3445492,3445492,3445492,3192465,3192465,2920858,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5887059,3458914,3403943,2385588,2116346]⟩,
⟨49888,93790223244,14377987288,0,0,0,0,[125075574,125075574,125075574,125075574,125075574,129133696,129133696,141091419,129133696,129133696,113472345,99304881,129133696,129133696,129133696,129133696,99304881,99304881,99304881,99304881,70109173,115003540,116426840,161484756,179897305],[3126685,3126685,3126685,3126685,3126685,3013060,3013060,2750465,3013060,3013060,3463086,3990451,3013060,3013060,3013060,3013060,3990451,3990451,3990451,3990451,5726706,3409846,3368845,2379782,2116346]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[115257608,115257608,115257608,115257608,115257608,123841372,123841372,133784840,123841372,123841372,108821875,95533945,123841372,123841372,123841372,123841372,95533945,95533945,95533945,95533945,68624632,113837937,115246414,161196816,179897305],[3401583,3401583,3401583,3401583,3401583,3161242,3161242,2910920,3161242,3161242,3624786,4149862,3161242,3161242,3161242,3161242,4149862,4149862,4149862,4149862,5858667,3450375,3401896,2384578,2116346]⟩,
⟨58946,93226487353,20258401338,0,0,0,0,[120349574,120349574,120349574,120349574,120349574,126404937,126404937,148872700,126404937,126404937,111074531,100553584,126404937,126404937,126404937,126404937,100553584,100553584,100553584,100553584,69343733,114402547,117683958,161336292,179897305],[3259011,3259011,3259011,3259011,3259011,3089464,3089464,2589814,3089464,3089464,3546460,3937664,3089464,3089464,3089464,3089464,3937664,3937664,3937664,3937664,5793394,3430743,3333646,2382255,2116346]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[106690247,106690247,106690247,106690247,106690247,118518140,118518140,140480109,118518140,118518140,104144245,95481128,118518140,118518140,118518140,118518140,95481128,95481128,95481128,95481128,67131421,112665526,115709699,160907195,179897305],[3698904,3698904,3698904,3698904,3698904,3310290,3310290,2763889,3310290,3310290,3787429,4152095,3310290,3310290,3310290,3310290,4152095,4152095,4152095,4152095,5994204,3491140,3388924,2389401,2116346]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422441,133332273,123422442,123422442,117154137,95481128,133323645,133323645,133323645,133323645,95481128,95481128,95481128,95481128,71284488,115709699,115173299,161712719,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3348481,4152095,2921048,2921048,2921048,2921048,4152095,4152095,4152095,4152095,5633144,3388924,3403943,2375986,2116346]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,118468245,118468245,133332273,118468245,118468245,104100401,95481128,118468245,118468245,118468245,118468245,95481129,95481128,95481128,95481128,67117425,112654537,115173299,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3311687,3311687,2920858,3311687,3311687,3788954,4152095,3311687,3311687,3311687,3311687,4152095,4152095,4152095,4152095,5995475,3491522,3403943,2389446,2116346]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[107656818,107656818,107656818,107656818,107656818,119076231,119076231,133332273,119076231,119076231,104634651,95481128,119076231,119076231,119076231,119076231,95481128,95481128,95481128,95481128,67287970,112788443,115173299,160937559,179897305],[3665295,3665295,3665295,3665295,3665295,3294664,3294664,2920858,3294664,3294664,3770378,4152095,3294664,3294664,3294664,3294664,4152095,4152095,4152095,4152095,5979995,3486866,3403943,2388895,2116346]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,108453752,95481128,123422442,123422442,123422442,123422442,95481128,95481128,95481128,95481128,68507118,113745670,115173299,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,3637586,4152095,3172972,3172972,3172972,3172972,4152095,4152095,4152095,4152095,5869333,3453583,3403943,2384957,2116346]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,125328803,125328803,142494823,125328803,125328803,110128910,97854089,125328803,125328803,125328803,125328803,97854089,97854089,97854089,97854089,69041869,114165535,116633283,161277743,179897305],[3311195,3311195,3311195,3311195,3311195,3119595,3119595,2719645,3119595,3119595,3579339,4051781,3119595,3119595,3119595,3119595,4051781,4051781,4051781,4051781,5820794,3438984,3363065,2383230,2116346]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[104569414,104569414,104569414,104569414,104569414,117293586,117293586,133332273,117293586,117293586,103068205,95481128,117293586,117293586,117293586,117293586,95481128,95481128,95481128,95481128,66787923,112395826,115173299,160840570,179897305],[3772646,3772646,3772646,3772646,3772646,3344577,3344577,2920858,3344577,3344577,3831362,4152095,3344577,3344577,3344577,3344577,4152095,4152095,4152095,4152095,6025383,3500518,3403943,2390510,2116346]⟩]
private theorem success : checkAll p_27_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_11_9_0_0 lg mn ≤ 107765117836888649 := by decide +kernel
theorem cert : Cert p_27_11_9_0_0 ![5000000000000,1490000000000,0,0] 107765117836888649 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_11_9_0_0 107765117836888649 ≤ 110133161581495288 := by decide +kernel
end p_27_11_9_0_0_v

namespace p_27_16_0_0_0_v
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
![691569848777,82358454863,11486065645,555349512],
![3749295659,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,390275264461,0,451318138],
![4480587730519,0,71767643884,1303456464],
![42336613645762,0,0,0],
![0,894319424880,27989487776,0],
![21288769661163,0,27101653858,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627796676,111526199318,19936599126,462262259]
  | some i => match i.val with
    | 1 => ![440665745155,123411226343,18350575204,406539173]
    | 3 => ![437124667176,123411226343,18350575204,410049830]
    | 4 => ![437124667176,123411226343,18350575204,410049830]
    | 5 => ![1398256372085,100557674335,18320554737,482365829]
    | 7 => ![1410799256676,100557674335,18320554737,477587997]
    | 9 => ![1294150098772,100561592881,18337173512,522485695]
    | 10 => ![1530204735826,100738914704,19089215217,446824840]
    | 12 => ![1383497848863,100952917018,21370853671,487987687]
    | 13 => ![1821273517940,100557674335,18320554737,468337254]
    | 15 => ![1461830944797,100557674335,18320554737,468337254]
    | 16 => ![1614898187601,102064308706,19555264869,436400658]
    | 17 => ![1578272103453,100557674335,18320554737,468337254]
    | 18 => ![1746705637141,103449243249,23702881737,386568693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,124463855,94211968,141642244,141642244,141642244,141642244,94211968,94211968,94211968,94211968,67057904,123213799,119726616,154358917,174072210],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,3143813,4209750,2738368,2738368,2738368,2738368,4209750,4209750,4209750,4209750,6000877,3178814,3276453,2498451,2186703]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,124291168,94081254,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729132,149178449,107168382,169767924,169767924,169767924,169767924,107168382,107168382,107168382,107168382,74947391,123213798,119726616,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,3178814,3276453,2472967,2186703]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729132,123729132,133663588,123729132,123729132,149790076,107168382,170463967,170463967,170463967,170456466,107168382,107168382,107168382,107168382,75142637,123213798,119726616,155927022,174072210],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,2574537,3682279,2230284,2230284,2230284,2230374,3682279,3682279,3682279,3682279,5329985,3178814,3276453,2472337,2186703]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841373,144101885,107228136,163990697,163990697,163990697,163990697,107228136,107228136,107228136,107228136,73326831,123217694,119746205,155574830,174072210],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,2684354,3680201,2338050,2338050,2338050,2338050,3680201,3680201,3680201,3680201,5470560,3178705,3275905,2478202,2186703]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920451,155612677,109932106,177090198,170456466,177090198,177090198,109932106,109932106,109932106,109932106,77001350,123393971,120632647,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2150251,2230374,2150251,2150251,3586182,3586182,3586182,3586182,5201409,3173769,3251085,2466333,2186703]⟩,
⟨51784,100906723552,13370976122,0,0,0,0,[110629983,110629983,110629983,110629983,110629983,130571224,130571224,155920956,130571224,130571224,148458759,112374728,168948903,168948903,168948903,168948903,112374728,112374728,112374728,112374728,74717649,123606713,123322440,155844592,174072210],[3561917,3561917,3561917,3561917,3561917,2981492,2981492,2472438,2981492,2981492,2596708,3501251,2255480,2255480,2255480,2255480,3501251,3501251,3501251,3501251,5359843,3167813,3175772,2473709,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729132,169806158,107168382,193242650,193242650,170456466,193242650,107168382,107168382,107168382,107168382,81532247,123213799,119726616,157166343,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2241204,3682279,1955158,1955158,2230374,1955158,3682279,3682279,3682279,3682279,4898927,3178814,3276453,2451698,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729133,123729132,152278552,107168382,173295900,173295900,173295900,170456466,107168382,107168382,107168382,107168382,75937018,123213799,119726616,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2196079,2196079,2196079,2230374,3682279,3682279,3682279,3682279,5275034,3178814,3276453,2469771,2186703]⟩,
⟨48940,102017615283,12982189035,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,132068018,132068018,142672019,132068018,132068018,159742611,111607789,170456466,181790142,170456466,181790142,111607789,111607789,111607789,111607789,78319724,124711559,121181987,156543246,174072210],[3013060,3013060,3013060,3013060,3013060,2948622,2948622,2715754,2948622,2948622,2408795,3527918,2230374,2093484,2230374,2093484,3527918,3527918,3527918,3527918,5110210,3136878,3235704,2462075,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,157956599,107168382,170456466,179757626,179757626,179757626,107168382,107168382,107168382,107168382,77749586,123213798,119726616,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2230374,2118033,2118033,2118033,3682279,3682279,3682279,3682279,5149650,3178814,3276453,2463916,2186703]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,147545180,147545180,172935400,147545180,147545180,166169974,125781098,189104604,170456466,189104604,189104604,125781098,125781098,125781098,125781098,80371491,126088337,126071236,156941204,174072210],[2781602,2781602,2781602,2781602,2781602,2611922,2611922,2200433,2611922,2611922,2301758,3106931,2005138,2230374,2005138,2005138,3106931,3106931,3106931,3106931,4968279,3098329,3098807,2455447,2186703]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,151878527,112882808,172840664,172840664,170456466,172840664,112882808,112882808,112882808,112882808,75809321,125141724,121599977,156056331,174072210],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,2539757,3483585,2201577,2201577,2230374,2201577,3483585,3483585,3483585,3483585,5283867,3124833,3224000,2470183,2186703]⟩]
private theorem success : checkAll p_27_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_0_0_0 lg mn ≤ 115128173631908059 := by decide +kernel
theorem cert : Cert p_27_16_0_0_0 ![5000000000000,1490000000000,0,0] 115128173631908059 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_0_0_0 115128173631908059 ≤ 117614297600330951 := by decide +kernel
end p_27_16_0_0_0_v

namespace p_27_16_16_0_0_v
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
![691569848777,5465641839,11486065645,0],
![3749284612,76892813024,0,555349512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,223220378367,71767643884,451318138],
![4480587730519,167054886096,0,1161721171],
![40248199498351,0,0,141735295],
![0,894319424880,22791477573,0],
![20479034528573,2636475509,26029629536,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627807724,111526199318,19936599126,462262259]
  | some i => match i.val with
    | 1 => ![440665761138,123411226343,18350575204,406539173]
    | 3 => ![437124678224,123411226343,18350575204,410049830]
    | 4 => ![437124678224,123411226343,18350575204,410049830]
    | 5 => ![1398256388070,100557674335,18320554762,482365829]
    | 7 => ![1410799272661,100557674335,18320554762,477587997]
    | 9 => ![1294150114757,100561592881,18337173537,522485695]
    | 10 => ![1530204751811,100738914704,19089215242,446825158]
    | 12 => ![1386488005021,100828038996,21334673565,486848705]
    | 13 => ![1821273533924,100557674335,18320554762,468337254]
    | 15 => ![1461830960781,100557674335,18320554762,468337254]
    | 16 => ![1581895545828,102463090410,19882072307,429226979]
    | 17 => ![1578272119436,100557674335,18320554762,468337254]
    | 18 => ![1746705648188,103449243249,23496870049,386568693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,124463855,94211968,141642244,141642244,141642244,141642244,94211968,94211968,94211968,94211968,67057904,123213798,119726616,148053490,167105505],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,3143813,4209750,2738368,2738368,2738368,2738368,4209750,4209750,4209750,4209750,6000877,3178814,3276453,2603457,2286179]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213799,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729133,123729133,133663588,123729133,123729133,149178449,107168382,169767924,169767924,169767924,169767924,107168382,107168382,107168383,107168383,74947391,123213799,119726616,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,3178814,3276453,2577973,2286179]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729133,123729133,133663588,123729133,123729133,149790076,107168382,170463967,170463967,170456466,170463967,107168382,107168382,107168382,107168382,75142637,123213798,119726616,149621595,167105505],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,2574537,3682279,2230284,2230284,2230374,2230284,3682279,3682279,3682279,3682279,5329985,3178814,3276453,2577343,2286179]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841372,123841372,144101885,107228136,163990697,163990697,163990697,163990697,107228136,107228136,107228136,107228136,73326831,123217694,119746205,149269403,167105505],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,2684354,3680201,2338050,2338050,2338050,2338050,3680201,3680201,3680201,3680201,5470560,3178705,3275905,2583208,2286179]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,155612677,109932106,177090198,177090198,177090198,177090198,109932106,109932106,109932106,109932106,77001350,123393971,120632647,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2150251,2150251,2150251,2150251,3586182,3586182,3586182,3586182,5201409,3173769,3251085,2571339,2286179]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098,110869098,110869098,110869098,110869098,129702140,129702140,155657105,129702140,129702140,148604575,112485103,169114845,169114845,169114845,169114845,112485103,112485103,112485103,112485103,74764197,123482571,123279813,149548193,167105505],[3553603,3553603,3553603,3553603,3553603,3000577,3000577,2476832,3000577,3000577,2594279,3497413,2252717,2252717,2252717,2252717,3497413,3497413,3497413,3497413,5356164,3171289,3176966,2578565,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,169806158,107168382,193242650,193242650,193242650,193242650,107168382,107168382,107168382,107168382,81532247,123213798,119726616,150860916,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2241204,3682279,1955158,1955158,1955158,1955158,3682279,3682279,3682279,3682279,4898927,3178814,3276453,2556704,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168382,170456466,173295900,173295900,173295900,107168382,107168382,107168382,107168382,75937018,123213799,119726616,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2230374,2196079,2196079,2196079,3682279,3682279,3682279,3682279,5275034,3178814,3276453,2574777,2286179]⟩,
⟨48940,102416217595,12899275363,0,0,0,0,[126494678,126494678,126494678,126494678,126494678,134275186,134275186,145056405,134275186,134275186,158133297,112782828,179958712,179958712,179958712,179958712,112782828,112782828,112782828,112782828,77805992,125107993,121567200,150138176,167105505],[3086951,3086951,3086951,3086951,3086951,2900151,2900151,2663392,2900151,2900151,2435595,3487061,2115604,2115604,2115604,2115604,3487061,3487061,3487061,3487061,5145748,3125778,3224918,2568740,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,157956599,107168382,179757626,179757626,179757626,170456466,107168382,107168382,107168382,107168382,77749586,123213799,119726616,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2118033,2118033,2230374,3682279,3682279,3682279,3682279,5149650,3178814,3276453,2568922,2286179]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,147545180,147545180,171432456,147545180,147545180,166169974,125781098,170456466,189104604,189104604,170456466,125781098,125781098,125781098,125781098,80371491,126088337,125828426,150635777,167105505],[2781602,2781602,2781602,2781602,2781602,2611922,2611922,2218586,2611922,2611922,2301758,3106931,2230374,2005138,2005138,2230374,3106931,3106931,3106931,3106931,4968279,3098329,3105606,2560453,2286179]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,151878527,112882808,170456466,170456466,172840664,172840664,112882808,112882808,112882808,112882808,75809321,125141724,121599977,149750904,167105505],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,2539757,3483585,2230374,2230374,2201577,2201577,3483585,3483585,3483585,3483585,5283867,3124833,3224000,2575189,2286179]⟩]
private theorem success : checkAll p_27_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_16_16_0_0 lg mn ≤ 113065551086163373 := by decide +kernel
theorem cert : Cert p_27_16_16_0_0 ![5000000000000,1490000000000,0,0] 113065551086163373 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_16_16_0_0 113065551086163373 ≤ 115573629498133538 := by decide +kernel
end p_27_16_16_0_0_v

namespace p_27_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23203030274,490982469,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847695929069,82315961509,4957683983,0],
![3749295659,0,6528381663,555349512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,221044829286,71767643884,451430330],
![4480587730519,169230435177,0,1162583601],
![0,0,0,140760673],
![42336613645762,894319424880,27990948914,0],
![21288769661163,0,27100192718,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345803669,100600459949,18191249668,460201695]
  | some i => match i.val with
    | 1 => ![440665989387,125586775424,17859592738,406539197]
    | 3 => ![440665989387,125586775424,17859592738,406539197]
    | 4 => ![440665989387,125586775424,17859592738,406539197]
    | 5 => ![1398256372085,100557674335,17829572269,482365829]
    | 7 => ![1468822766653,100668012530,18433048041,457601331]
    | 9 => ![1418351152941,100557674335,17846191045,474711484]
    | 10 => ![1530204735826,100696421351,18624862563,446824943]
    | 12 => ![1385739257156,100826633300,19649644011,487133930]
    | 13 => ![1821860751485,100557674335,17829572269,468337254]
    | 15 => ![1461830944797,100557674335,17829572269,468337254]
    | 16 => ![1605725354521,102456631642,19385797233,429343212]
    | 17 => ![1578272103453,100557674335,17829572269,468337254]
    | 18 => ![1746705637141,103449243249,23005903722,403915585]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999001,94404051,94404051,127658091,94404051,94404051,124291168,94081255,141445723,141445723,141445723,141445723,94081254,94081255,94081255,94081255,67002779,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,149178449,107168382,169767924,169767924,169767924,169767924,107168382,107168383,107168383,107168383,74947391,123213798,119726616,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,3178814,3276453,2472967,2186703]⟩,
⟨49888,100621947227,12897907009,0,0,0,0,[117452916,117452916,117452916,117452916,117452916,126642222,126642222,138066541,126642222,126642222,152619490,109338183,173683894,173683894,173683894,173683894,109338183,109338183,109338183,109338183,76045853,123323487,120437942,156102209,174072210],[3340115,3340115,3340115,3340115,3340115,3082820,3082820,2816892,3082820,3082820,2527418,3606833,2191393,2191393,2191393,2191393,3606833,3606833,3606833,3606833,5267505,3175743,3256536,2469419,2186703]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841373,133784840,123841372,123841372,150158328,107168383,170456466,170883044,170883044,170456466,107168382,107168383,107168383,107168383,75260192,123213798,119746205,155949823,174072210],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,2568404,3682279,2230374,2225222,2225222,2230374,3682279,3682279,3682279,3682279,5321854,3178814,3275905,2471957,2186703]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,155612677,109896842,177090198,177090198,177090198,177090198,109896842,109896842,109896842,109896842,77001350,123351728,120632647,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3587409,2150251,2150251,2150251,2150251,3587409,3587409,3587409,3587409,5201409,3174952,3251085,2466333,2186703]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213,110809213,110809213,110809213,110809213,122031613,122031613,146945236,122031613,122031613,148568056,112457460,169073285,169073285,169073285,169073285,112457460,112457460,112457460,112457460,74752539,123481173,121872353,155851359,174072210],[3555685,3555685,3555685,3555685,3555685,3211915,3211915,2621913,3211915,3211915,2594888,3498375,2253409,2253409,2253409,2253409,3498375,3498375,3498375,3498375,5357065,3171328,3216374,2473597,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,169834784,107168382,193275227,193275227,193275227,193275227,107168383,107168383,107168383,107168383,81541385,123213798,119726616,157168116,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2240727,3682279,1954765,1954765,1954765,1954765,3682279,3682279,3682279,3682279,4898383,3178814,3276453,2451669,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168382,173295900,173295900,173295900,170456466,107168382,107168383,107168383,107168383,75937018,123213798,119726616,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2196079,2196079,2196079,2230374,3682279,3682279,3682279,3682279,5275034,3178814,3276453,2469771,2186703]⟩,
⟨48940,102409761732,12900618253,0,0,0,0,[128400200,128400200,128400200,128400200,128400200,134239438,134239438,145017787,134239438,134239438,159295314,112763797,181281110,181281110,181281110,181281110,112763797,112763797,112763797,112763797,78176936,125101572,121560961,156515551,174072210],[3033598,3033598,3033598,3033598,3033598,2900936,2900936,2664240,2900936,2900936,2416244,3487723,2099632,2099632,2099632,2099632,3487723,3487723,3487723,3487723,5120088,3125957,3225092,2462536,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,157956599,107168382,179757626,170456466,179757626,179757626,107168382,107168382,107168382,107168382,77749586,123213798,119726616,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2230374,2118033,2118033,3682279,3682279,3682279,3682279,5149650,3178814,3276453,2463916,2186703]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,142062932,142062932,171432456,142062932,142062932,166169974,125781098,170456466,189104604,189104604,189104604,125781098,125781098,125781098,125781098,80371491,126088337,125828426,156941204,174072210],[2781602,2781602,2781602,2781602,2781602,2729130,2729130,2218586,2729130,2729130,2301758,3106931,2230374,2005138,2005138,2005138,3106931,3106931,3106931,3106931,4968279,3098329,3105606,2455447,2186703]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171801,136302384,126171801,126171802,152206122,108009761,173213473,173213473,173213473,170456466,108009761,108009761,108009761,108009761,75913897,123256332,120152930,156076615,174072210],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,2534302,3653023,2197075,2197075,2197075,2230374,3653023,3653023,3653023,3653023,5276633,3177623,3264517,2469846,2186703]⟩]
private theorem success : checkAll p_27_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_0_0_0 lg mn ≤ 113124166250758379 := by decide +kernel
theorem cert : Cert p_27_17_0_0_0 ![5000000000000,1490000000000,0,0] 113124166250758379 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_0_0_0 113124166250758379 ≤ 115538459440112057 := by decide +kernel
end p_27_17_0_0_0_v

namespace p_27_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23203030274,490982469,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847695929069,82315961509,11486065645,555349512],
![3749284612,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,221044829286,71767643884,451430330],
![4480587730519,169230435177,0,1162583601],
![40248199498351,0,0,140760673],
![0,706073494457,22792938712,0],
![20479034528574,190882405932,26028168395,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345819653,100600459949,18191249694,460201695]
  | some i => match i.val with
    | 1 => ![440666000434,125586775424,17859592738,406539197]
    | 3 => ![440666000434,125586775424,17859592738,406539197]
    | 4 => ![440666000434,125586775424,17859592738,406539197]
    | 5 => ![1398256388070,100557674335,17829572295,482365829]
    | 7 => ![1468822782637,100668012530,18433048067,457601331]
    | 9 => ![1418351168926,100557674335,17846191071,474711484]
    | 10 => ![1530204751811,100696421351,18624862563,446824943]
    | 12 => ![1385739268204,100826633300,20966123597,487133930]
    | 13 => ![1821860436261,100557674335,17829572295,468337254]
    | 15 => ![1461830960781,100557674335,17829572295,468337254]
    | 16 => ![1605725370506,102456631642,19385797259,429343212]
    | 17 => ![1578272119436,100557674335,17829572295,468337254]
    | 18 => ![1746705648188,103449243249,23005887581,403915585]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,149178449,107168383,169767924,169767924,169767924,169767924,107168382,107168383,107168383,107168383,74947391,123213798,119726616,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,3178814,3276453,2577973,2286179]⟩,
⟨49888,100621947227,12897907009,0,0,0,0,[117452916,117452916,117452916,117452916,117452916,126642222,126642222,138066541,126642222,126642222,152619490,109338183,173683894,173683894,170456466,173683894,109338183,109338183,109338183,109338183,76045853,123323487,120437942,149796782,167105505],[3340115,3340115,3340115,3340115,3340115,3082820,3082820,2816892,3082820,3082820,2527418,3606833,2191393,2191393,2230374,2191393,3606833,3606833,3606833,3606833,5267505,3175743,3256536,2574425,2286179]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841372,133784840,123841372,123841372,150158328,107168383,170456466,170456466,170456466,170456466,107168382,107168383,107168383,107168383,75260192,123213799,119746205,149644396,167105505],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,2568404,3682279,2230374,2230374,2230374,2230374,3682279,3682279,3682279,3682279,5321854,3178814,3275905,2576963,2286179]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,155612677,109896842,177090198,177090198,170456466,177090198,109896842,109896842,109896842,109896842,77001350,123351728,120632647,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3587409,2150251,2150251,2230374,2150251,3587409,3587409,3587409,3587409,5201409,3174952,3251085,2571339,2286179]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213,110809213,110809213,110809213,110809213,122031613,122031613,156550368,122031613,122031613,148568056,112457460,169073285,169073285,169073285,169073285,112457460,112457460,112457460,112457460,74752539,123481173,123424126,149545932,167105505],[3555685,3555685,3555685,3555685,3555685,3211915,3211915,2461956,3211915,3211915,2594888,3498375,2253409,2253409,2253409,2253409,3498375,3498375,3498375,3498375,5357065,3171328,3172925,2578603,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,169834784,107168382,193275227,193275227,170456466,170456466,107168382,107168382,107168382,107168382,81541385,123213798,119726616,150862688,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2240727,3682279,1954765,1954765,2230374,2230374,3682279,3682279,3682279,3682279,4898383,3178814,3276453,2556674,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168382,170456466,170456466,173295900,173295900,107168382,107168383,107168382,107168382,75937018,123213798,119726616,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2230374,2230374,2196079,2196079,3682279,3682279,3682279,3682279,5275034,3178814,3276453,2574777,2286179]⟩,
⟨48940,102409761732,12900618253,0,0,0,0,[128400200,128400200,128400200,128400200,128400200,134239438,134239438,145017787,134239438,134239438,159295314,112763797,181281110,170456466,170456466,170456466,112763797,112763797,112763797,112763797,78176936,125101572,121560961,150210124,167105505],[3033598,3033598,3033598,3033598,3033598,2900936,2900936,2664240,2900936,2900936,2416244,3487723,2099632,2230374,2230374,2230374,3487723,3487723,3487723,3487723,5120088,3125957,3225092,2567542,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,157956599,107168382,179757626,179757626,179757626,170456466,107168382,107168382,107168382,107168382,77749586,123213799,119726616,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2118033,2118033,2230374,3682279,3682279,3682279,3682279,5149650,3178814,3276453,2568922,2286179]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,142062932,142062932,171432456,142062932,142062932,166169974,125781098,170456466,189104604,189104604,170456466,125781098,125781098,125781098,125781098,80371491,126088337,125828426,150635777,167105505],[2781602,2781602,2781602,2781602,2781602,2729130,2729130,2218586,2729130,2729130,2301758,3106931,2230374,2005138,2005138,2230374,3106931,3106931,3106931,3106931,4968279,3098329,3105606,2560453,2286179]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171802,136302384,126171802,126171802,152206122,108009761,173213473,173213473,170456466,173213473,108009761,108009761,108009761,108009761,75913897,123256332,120152930,149771188,167105505],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,2534302,3653023,2197075,2197075,2230374,2197075,3653023,3653023,3653023,3653023,5276633,3177623,3264517,2574851,2286179]⟩]
private theorem success : checkAll p_27_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_16_0_0 lg mn ≤ 111061543676047075 := by decide +kernel
theorem cert : Cert p_27_17_16_0_0 ![5000000000000,1490000000000,0,0] 111061543676047075 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_16_0_0 111061543676047075 ≤ 113497791308944394 := by decide +kernel
end p_27_17_16_0_0_v

namespace p_27_17_17_0_0_v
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
![868023979225,82358454863,3329640224,555349512],
![3749284612,0,8156425422,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,221003159402,71767643884,1613039308],
![4480587730519,169272105061,0,0],
![0,0,0,141735295],
![40248199498351,894319424880,22792966699,0],
![20479034528574,2636475509,26028140408,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314881479298,100557674335,17820168148,514124797]
  | some i => match i.val with
    | 1 => ![440666000434,125628445307,17850188591,406539197]
    | 3 => ![440666000434,125628445307,17850188591,406539197]
    | 4 => ![440666000434,125628445307,17850188591,406539197]
    | 5 => ![1418584671266,100557674335,17820168148,474622531]
    | 7 => ![1487593721146,101175824668,18326751333,456620338]
    | 9 => ![1438679120913,100561592881,17836786924,467872341]
    | 10 => ![1530204751811,100738914704,18615458418,446825159]
    | 12 => ![1386488005021,100828038996,20949833986,486848705]
    | 13 => ![1821871697366,100557674335,17820168148,468337255]
    | 15 => ![1461830960781,100557674335,17820168148,468337255]
    | 16 => ![1615187680246,102347687408,19287111650,431303021]
    | 17 => ![1578272119436,100557674335,17820168148,468337255]
    | 18 => ![1746705648188,103449243249,22996483435,407582010]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,93275975,93275975,126132647,93275975,93275975,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,123213798,119726616,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,150169712,107168382,170896000,170896000,170456466,170456466,107168382,107168382,107168382,107168382,75263826,123213799,119726616,149645101,167105505],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,2568215,3682279,2225065,2225065,2230374,2230374,3682279,3682279,3682279,3682279,5321602,3178814,3276453,2576951,2286179]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913,118953913,118953913,118953913,118953913,126555811,126555811,137359618,126555811,126555811,153534821,108989807,170456466,174725559,170456466,174725559,108989807,108989807,108989807,108989807,76338049,123828308,120323733,149853456,167105505],[3298088,3298088,3298088,3298088,3298088,3085240,3085240,2832416,3085240,3085240,2512175,3618947,2230374,2178811,2230374,2178811,3618947,3618947,3618947,3618947,5247293,3161608,3259734,2573481,2286179]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841372,123841372,151149590,107228136,170456466,172011120,172011120,170456466,107228136,107228136,107228136,107228136,75576627,123217694,119746205,149705771,167105505],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,2551897,3680201,2230374,2211597,2211597,2230374,3680201,3680201,3680201,3680201,5299964,3178705,3275905,2575941,2286179]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920450,155612677,109932106,177090198,177090198,177090198,177090198,109932106,109932106,109932106,109932106,77001350,123393971,120632647,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2150251,2150251,2150251,2150251,3586182,3586182,3586182,3586182,5201409,3173769,3251085,2571339,2286179]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098,110869098,110869098,110869098,110869098,120945097,120945097,156500132,120945097,120945097,148604575,112485103,169114845,169114845,169114845,169114845,112485103,112485103,112485103,112485103,74764197,123482571,123416010,149548193,167105505],[3553603,3553603,3553603,3553603,3553603,3242336,3242336,2462793,3242336,3242336,2594279,3497413,2252717,2252717,2252717,2252717,3497413,3497413,3497413,3497413,5356164,3171289,3173152,2578565,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,157956599,107168383,193275851,193275851,193275851,193275851,107168383,107168382,107168382,107168382,81541560,123213799,119726616,150862722,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,1954757,1954757,1954757,1954757,3682279,3682279,3682279,3682279,4898373,3178814,3276453,2556674,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168382,170456466,173295900,173295900,170456466,107168382,107168382,107168382,107168382,75937018,123213798,119726616,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2230374,2196079,2196079,2230374,3682279,3682279,3682279,3682279,5275034,3178814,3276453,2574777,2286179]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,159756725,112442785,181806204,181806204,181806204,170456466,112442785,112442785,112442785,112442785,78324229,124993269,121455724,150238693,167105505],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,2408560,3498885,2093290,2093290,2093290,2230374,3498885,3498885,3498885,3498885,5109899,3128990,3228039,2567066,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,157956599,107168382,179757626,179757626,170456466,170456466,107168383,107168383,107168382,107168382,77749586,123213798,119726616,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2118033,2230374,2230374,3682279,3682279,3682279,3682279,5149650,3178814,3276453,2568922,2286179]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,140934856,140934856,171432456,140934856,140934856,166169974,125781098,189104604,170456466,170456466,170456466,125781098,125781098,125781098,125781098,80371491,126088337,125828426,150635777,167105505],[2781602,2781602,2781602,2781602,2781602,2753903,2753903,2218586,2753903,2753903,2301758,3106931,2005138,2230374,2230374,2230374,3106931,3106931,3106931,3106931,4968279,3098329,3105606,2560453,2286179]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163,105143163,105143163,105143163,105143163,116971401,116971401,133663588,116971401,116971401,145112810,107168382,165141149,165141149,165141149,165141149,107168382,107168382,107168382,107168382,73649543,123213798,119726616,149331996,167105505],[3752697,3752697,3752697,3752697,3752697,3353598,3353598,2913582,3353598,3353598,2662153,3682279,2318892,2318892,2318892,2318892,3682279,3682279,3682279,3682279,5444870,3178814,3276453,2582165,2286179]⟩]
private theorem success : checkAll p_27_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_17_0_0 lg mn ≤ 110610978555872624 := by decide +kernel
theorem cert : Cert p_27_17_17_0_0 ![5000000000000,1490000000000,0,0] 110610978555872624 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_17_0_0 110610978555872624 ≤ 113018624974535821 := by decide +kernel
end p_27_17_17_0_0_v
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

namespace p_27_17_1_0_0_v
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
![868023979226,3171575505,2551397744,0],
![3749295658,79186879359,8934667903,555349512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708962,221003159402,0,450185825],
![4480587730519,169272105061,71767643884,1304588778],
![0,0,0,0],
![42336613645762,894319424880,51245516602,0],
![21288769661164,0,3845625028,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314881463314,100557674335,17820168124,514124797]
  | some i => match i.val with
    | 1 => ![440665989387,125628445307,17850188591,406539197]
    | 3 => ![440665989387,125628445307,17850188591,406539197]
    | 4 => ![440665989387,125628445307,17850188591,406539197]
    | 5 => ![1418584655282,100557674335,17820168124,474622531]
    | 7 => ![1487593705161,101175824668,18326751309,456620338]
    | 9 => ![1438679104929,100561592881,17836786900,467872340]
    | 10 => ![1530204735826,100738914704,18615458418,446824840]
    | 12 => ![1386487993974,100828038996,19298549069,486848705]
    | 13 => ![1821871681382,100557674335,17820168124,468337254]
    | 15 => ![1461830944797,100557674335,17820168124,468337254]
    | 16 => ![1615187664262,102347687408,19287111626,431303021]
    | 17 => ![1578272103453,100557674335,17820168124,468337254]
    | 18 => ![1746705637141,103449243249,22996499576,407582010]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,93275975,93275975,126132647,93275975,93275975,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,123213799,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,124291168,94081254,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002778,123213799,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,123213798,119726616,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3178814,3276453,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,150169712,107168382,170896000,170896000,170896000,170896000,107168382,107168383,107168383,107168383,75263826,123213798,119726616,155950528,174072210],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,2568215,3682279,2225065,2225065,2225065,2225065,3682279,3682279,3682279,3682279,5321602,3178814,3276453,2471945,2186703]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913,118953913,118953913,118953913,118953913,126555811,126555811,137359618,126555811,126555811,153534821,108989807,170456466,174725559,174725559,174725559,108989807,108989807,108989807,108989807,76338049,123828308,120323733,156158883,174072210],[3298088,3298088,3298088,3298088,3298088,3085240,3085240,2832416,3085240,3085240,2512175,3618947,2230374,2178811,2178811,2178811,3618947,3618947,3618947,3618947,5247293,3161608,3259734,2468476,2186703]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841372,123841372,151149590,107228136,172011120,170456466,172011120,170456466,107228136,107228136,107228136,107228136,75576627,123217694,119746205,156011198,174072210],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,2551897,3680201,2211597,2230374,2211597,2230374,3680201,3680201,3680201,3680201,5299964,3178705,3275905,2470935,2186703]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,155612677,109932106,170456466,177090198,177090198,177090198,109932106,109932106,109932106,109932106,77001350,123393971,120632647,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2230374,2150251,2150251,2150251,3586182,3586182,3586182,3586182,5201409,3173769,3251085,2466333,2186703]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098,110869098,110869098,110869098,110869098,120945097,120945097,144452262,120945097,120945097,148604575,112485103,169114845,169114845,169114845,169114845,112485103,112485103,112485103,112485103,74764197,123482571,121469597,155853620,174072210],[3553603,3553603,3553603,3553603,3553603,3242336,3242336,2676659,3242336,3242336,2594279,3497413,2252717,2252717,2252717,2252717,3497413,3497413,3497413,3497413,5356164,3171289,3227651,2473559,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,152278552,107168382,193275851,193275851,193275851,193275851,107168382,107168382,107168382,107168382,81541560,123213798,119726616,157168149,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2533096,3682279,1954757,1954757,1954757,1954757,3682279,3682279,3682279,3682279,4898373,3178814,3276453,2451668,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168383,173295900,170456466,170456466,173295900,107168382,107168382,107168382,107168382,75937018,123213798,119726616,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2196079,2230374,2230374,2196079,3682279,3682279,3682279,3682279,5275034,3178814,3276453,2469771,2186703]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,159756725,112442785,181806204,181806204,181806204,181806204,112442785,112442785,112442785,112442785,78324229,124993269,121455724,156544120,174072210],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,2408560,3498885,2093290,2093290,2093290,2093290,3498885,3498885,3498885,3498885,5109899,3128990,3228039,2462060,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,152278552,107168383,179757626,179757626,170456466,170456466,107168382,107168383,107168383,107168382,77749586,123213798,119726616,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2118033,2118033,2230374,2230374,3682279,3682279,3682279,3682279,5149650,3178814,3276453,2463916,2186703]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,140934856,140934856,170456466,140934856,140934856,166169974,125781098,189104604,189104604,189104604,189104604,125781098,125781098,125781098,125781098,80371491,126088337,125828426,156941204,174072210],[2781602,2781602,2781602,2781602,2781602,2753903,2753903,2230374,2753903,2753903,2301758,3106931,2005138,2005138,2005138,2005138,3106931,3106931,3106931,3106931,4968279,3098329,3105606,2455447,2186703]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163,105143163,105143163,105143163,105143163,116971401,116971401,133663588,116971401,116971401,145112810,107168382,165141149,165141149,165141149,165141149,107168382,107168382,107168382,107168382,73649543,123213798,119726616,155637423,174072210],[3752697,3752697,3752697,3752697,3752697,3353598,3353598,2913582,3353598,3353598,2662153,3682279,2318892,2318892,2318892,2318892,3682279,3682279,3682279,3682279,5444870,3178814,3276453,2477160,2186703]⟩]
private theorem success : checkAll p_27_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_17_1_0_0 lg mn ≤ 112673601059393371 := by decide +kernel
theorem cert : Cert p_27_17_1_0_0 ![5000000000000,1490000000000,0,0] 112673601059393371 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_17_1_0_0 112673601059393371 ≤ 115059293034471752 := by decide +kernel
end p_27_17_1_0_0_v

namespace p_27_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23203030274,490982469,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847695929069,82315961509,11486065645,0],
![3749129285,0,0,555349512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,426539621505,75053226633,451450735],
![6102981255730,0,0,1211369961],
![0,0,0,0],
![42451190241639,640796971593,29028641039,0],
![21975039460255,217258096244,28019503872,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345606854,100600459949,18191249142,460201695]
  | some i => match i.val with
    | 1 => ![440665755581,125586775424,17859592738,406539197]
    | 3 => ![440665755581,125586775424,17859592738,406539197]
    | 4 => ![440665755581,125586775424,17859592738,406539197]
    | 5 => ![1398256506480,100557674335,17829571742,482365829]
    | 7 => ![1471586508891,101016884699,18361645394,456753504]
    | 9 => ![1418350956127,100557674335,17846190518,474711484]
    | 10 => ![1530204539012,100696421351,18624862563,446825206]
    | 12 => ![1385739124981,100826633300,20966153426,487133930]
    | 13 => ![1821860554671,100557674335,17829571742,468337620]
    | 15 => ![1461831079191,100557674335,17829571742,468337620]
    | 16 => ![1605725488916,101900786765,19385797607,429343212]
    | 17 => ![1578271906638,100557674335,17829571742,468337620]
    | 18 => ![1746705803515,103449243249,23005917410,403915585]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,124291168,94081255,141445723,141445723,141445723,141445723,94081254,94081255,94081255,94081255,67002779,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,125529500467,17850482923,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,149178449,107168383,169767924,169767924,169767924,169767924,107168383,107168382,107168383,107168383,74947391,127199362,123599381,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,3067220,3168018,2385632,2116346]⟩,
⟨49888,100970662457,12822358504,0,0,0,0,[117673911,117673911,117673911,117673911,117673911,126795589,126795589,137545591,126795589,126795589,152754256,109081456,170456466,170456466,173837261,173837261,109081456,109081456,109081456,109081456,76088874,127844793,124226544,161354886,179897305],[3333928,3333928,3333928,3333928,3333928,3078526,3078526,2828332,3078526,3078526,2525174,3615760,2230374,2230374,2189540,2189540,3615760,3615760,3615760,3615760,5264529,3049149,3150458,2381945,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841372,133784840,123841373,123841372,150158328,107168382,170883044,170883044,170883044,170883044,107168383,107168383,107168383,107168383,75260192,127199363,123618970,161194155,179897305],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,2568404,3682279,2225222,2225222,2225222,2225222,3682279,3682279,3682279,3682279,5321854,3067220,3167469,2384622,2116346]⟩,
⟨58946,100650343269,18615437850,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920451,155612677,109896842,170456466,177090198,177090198,177090198,109896842,109896842,109896842,109896842,77001350,127394374,124505412,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3587409,2230374,2150251,2150251,2150251,3587409,3587409,3587409,3587409,5201409,3061760,3142650,2378998,2116346]⟩,
⟨51784,100780496642,13399140034,0,0,0,0,[110809213,110809213,110809213,110809213,110809213,122031613,122031613,156550368,122031613,122031613,148568056,112457460,169073285,169073285,169073285,169073285,112457460,112457460,112457460,112457460,74752539,127577390,127296891,161095692,179897305],[3555685,3555685,3555685,3555685,3555685,3211915,3211915,2461956,3211915,3211915,2594888,3498375,2253409,2253409,2253409,2253409,3498375,3498375,3498375,3498375,5357065,3056636,3064490,2386262,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,169834784,107168382,170456466,193275227,193275227,170456466,107168382,107168382,107168382,107168382,81541385,127199363,123599381,162412448,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2240727,3682279,2230374,1954765,1954765,2230374,3682279,3682279,3682279,3682279,4898383,3067220,3168018,2364333,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168383,173295900,173295900,173295900,173295900,107168383,107168382,107168383,107168383,75937018,127199363,123599381,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2196079,2196079,2196079,2196079,3682279,3682279,3682279,3682279,5275034,3067220,3168018,2382436,2116346]⟩,
⟨48940,101854166901,13016188099,0,0,0,0,[128400200,128400200,128400200,128400200,128400200,134239438,134239438,145017787,134239438,134239438,159295314,112763797,181281110,181281110,170456466,170456466,112763797,112763797,112763797,112763797,78176936,129087136,125433726,161759884,179897305],[3033598,3033598,3033598,3033598,3033598,2900936,2900936,2664240,2900936,2900936,2416244,3487723,2099632,2099632,2230374,2230374,3487723,3487723,3487723,3487723,5120088,3014364,3116657,2375201,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,157956599,107168382,179757626,179757626,179757626,170456466,107168382,107168382,107168382,107168382,77749586,127199363,123599381,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2118033,2118033,2230374,3682279,3682279,3682279,3682279,5149650,3067220,3168018,2376581,2116346]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,142062932,142062932,171432456,142062932,142062932,166169974,125781098,170456466,189104604,189104604,170456466,125781098,125781098,125781098,125781098,80371491,130390842,129701191,162185537,179897305],[2781602,2781602,2781602,2781602,2781602,2729130,2729130,2218586,2729130,2729130,2301758,3106931,2230374,2005138,2005138,2230374,3106931,3106931,3106931,3106931,4968279,2985453,3000598,2368112,2116346]⟩,
⟨51867,100554425034,17555960682,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171802,136302384,126171802,126171802,152206122,108009761,170456466,170456466,173213473,170456466,108009761,108009761,108009761,108009761,75913897,127259499,124025695,161320947,179897305],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,2534302,3653023,2230374,2230374,2197075,2230374,3653023,3653023,3653023,3653023,5276633,3065537,3156081,2382510,2116346]⟩]
private theorem success : checkAll p_27_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_0_0_0 lg mn ≤ 115217776461260343 := by decide +kernel
theorem cert : Cert p_27_1_0_0_0 ![5000000000000,1490000000000,0,0] 115217776461260343 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_0_0_0 115217776461260343 ≤ 117607969719783096 := by decide +kernel
end p_27_1_0_0_0_v

namespace p_27_1_1_0_0_v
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
![868023979226,82358454863,11486065645,555349512],
![3749129285,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,221003159402,75053226633,1519365073],
![6102981255730,205536462104,0,0],
![42451190241639,0,0,143455622],
![0,858055067835,53098350585,0],
![21975039460255,0,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314881597708,100557674335,17820167598,514124797]
  | some i => match i.val with
    | 1 => ![440665755580,125628445307,17850188591,406539197]
    | 3 => ![440665755580,125628445307,17850188591,406539197]
    | 4 => ![440665755580,125628445307,17850188591,406539197]
    | 5 => ![1418584458466,100557674335,17820167598,474622531]
    | 7 => ![1486350480992,101022602901,18358867331,456906255]
    | 9 => ![1438679239322,100561592881,17836786374,467872706]
    | 10 => ![1530204539011,100738914704,18615458418,446825206]
    | 12 => ![1386488160347,100828038996,20949863815,486848705]
    | 13 => ![1821871815776,100557674335,17820167598,468337620]
    | 15 => ![1461831079190,100557674335,17820167598,468337620]
    | 16 => ![1615187467446,101823731660,19287111099,431303021]
    | 17 => ![1578271906637,100557674335,17820167598,468337620]
    | 18 => ![1746705803514,103449243249,23370197382,407582010]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,93275975,93275975,126132647,93275975,93275975,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,124291168,94081254,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002778,127199362,123599381,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,3067220,3168018,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,150169712,107168382,170896000,170896000,170456466,170896000,107168383,107168383,107168383,107168383,75263826,127199362,123599381,161194860,179897305],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,2568215,3682279,2225065,2225065,2230374,2225065,3682279,3682279,3682279,3682279,5321602,3067220,3168018,2384610,2116346]⟩,
⟨49888,100976378087,12821120223,0,0,0,0,[118854514,118854514,118854514,118854514,118854514,126486829,126486829,137593930,126486829,126486829,153474206,109105278,174656577,174656577,170456466,174656577,109105278,109105278,109105278,109105278,76318699,127852830,124234353,161399462,179897305],[3300871,3300871,3300871,3300871,3300871,3087171,3087171,2827271,3087171,3087171,2513184,3614932,2179644,2179644,2230374,2179644,3614932,3614932,3614932,3614932,5248631,3048924,3150239,2381203,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841372,123841372,151149590,107228136,172011120,172011120,172011120,170456466,107228136,107228136,107228136,107228136,75576627,127204870,123618970,161255531,179897305],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,2551897,3680201,2211597,2211597,2211597,2230374,3680201,3680201,3680201,3680201,5299964,3067066,3167469,2383600,2116346]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920451,155612677,109932106,170456466,177090198,170456466,170456466,109932106,109932106,109932106,109932106,77001350,127454100,124505412,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2230374,2150251,2230374,2230374,3586182,3586182,3586182,3586182,5201409,3060088,3142650,2378998,2116346]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098,110869098,110869098,110869098,110869098,120945097,120945097,156500132,120945097,120945097,148604575,112485103,169114845,169114845,169114845,169114845,112485103,112485103,112485103,112485103,74764197,127579366,127288775,161097953,179897305],[3553603,3553603,3553603,3553603,3553603,3242336,3242336,2462793,3242336,3242336,2594279,3497413,2252717,2252717,2252717,2252717,3497413,3497413,3497413,3497413,5356164,3056581,3064717,2386224,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729132,123729133,133663588,123729133,123729133,169835332,107168382,193275851,193275851,193275851,170456466,107168382,107168382,107168382,107168383,81541560,127199363,123599381,162412482,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2240718,3682279,1954757,1954757,1954757,2230374,3682279,3682279,3682279,3682279,4898373,3067220,3168018,2364333,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729132,133663588,123729133,123729133,152278552,107168382,170456466,173295900,173295900,173295900,107168382,107168382,107168382,107168382,75937018,127199362,123599381,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2230374,2196079,2196079,2196079,3682279,3682279,3682279,3682279,5275034,3067220,3168018,2382436,2116346]⟩,
⟨48940,101777146459,13032209199,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,159756725,112442785,170456466,170456466,170456466,181806204,112442785,112442785,112442785,112442785,78324229,128978833,125328489,161788452,179897305],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,2408560,3498885,2230374,2230374,2230374,2093290,3498885,3498885,3498885,3498885,5109899,3017396,3119604,2374725,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,157956599,107168382,179757626,179757626,179757626,179757626,107168382,107168382,107168382,107168382,77749586,127199362,123599381,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2118033,2118033,2118033,3682279,3682279,3682279,3682279,5149650,3067220,3168018,2376581,2116346]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,140934856,140934856,174158851,140934856,140934856,166169974,125781098,189104604,189104604,189104604,170456466,125781098,125781098,125781098,125781098,80371491,130390842,130141658,162185537,179897305],[2781602,2781602,2781602,2781602,2781602,2753903,2753903,2185656,2753903,2753903,2301758,3106931,2005138,2005138,2005138,2230374,3106931,3106931,3106931,3106931,4968279,2985453,2990925,2368112,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163,105143163,105143163,105143163,105143163,116971401,116971401,133663588,116971401,116971401,145112810,107168382,165141149,165141149,165141149,165141149,107168382,107168382,107168382,107168382,73649543,127199362,123599381,160881756,179897305],[3752697,3752697,3752697,3752697,3752697,3353598,3353598,2913582,3353598,3353598,2662153,3682279,2318892,2318892,2318892,2318892,3682279,3682279,3682279,3682279,5444870,3067220,3168018,2389824,2116346]⟩]
private theorem success : checkAll p_27_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_1_1_0_0 lg mn ≤ 114767211725392443 := by decide +kernel
theorem cert : Cert p_27_1_1_0_0 ![5000000000000,1490000000000,0,0] 114767211725392443 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_1_1_0_0 114767211725392443 ≤ 117128803769643149 := by decide +kernel
end p_27_1_1_0_0_v

namespace p_27_24_0_0_0_v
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
![128981310815,2388476983,0,606874149],
![1747748833,61901233409,9984053191,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,400548207292,66880874645,1893946124],
![4094530840596,0,0,0],
![42889165728390,0,0,0],
![0,698816152294,34378269468,0],
![21290771207988,203299074227,27101653859,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627796677,111526199318,19936599126,462261488]
  | some i => match i.val with
    | 1 => ![440665745156,123411226343,18350575204,406539173]
    | 3 => ![437124667177,123411226343,18350575204,410049830]
    | 4 => ![437124667177,123411226343,18350575204,410049830]
    | 5 => ![1398256372086,100557674335,18320554737,482365829]
    | 7 => ![1410799256677,100557674335,18320554737,477587997]
    | 9 => ![1294150098773,100561592881,18337173512,522485695]
    | 10 => ![1530204735827,100738914704,19089215217,446824514]
    | 12 => ![1360600348471,101909136178,21647767600,496709743]
    | 13 => ![1821273517941,100557674335,18320554737,473540052]
    | 15 => ![1461830944798,100557674335,18320554737,473540052]
    | 16 => ![1614898187602,102064308706,19555264869,436400658]
    | 17 => ![1578272103454,100557674335,18320554737,473540052]
    | 18 => ![1732171098810,104017576266,23862792808,384580286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,97030180,88838871,110422198,110422198,110422198,110422198,88838871,88838871,88838871,88838871,64466172,115463910,112196064,154358917,174072210],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,4086611,4481139,3569142,3569142,3569142,3569142,4481139,4481139,4481139,4481139,6249141,3395806,3507463,2498451,2186703]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463911,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729132,121744775,101767890,138547879,138547879,138547879,138547879,101767890,101767890,101767890,101767890,72355659,115463910,112196064,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,3219946,3886331,2806322,2806322,2806322,2806322,3886331,3886331,3886331,3886331,5547872,3395806,3507463,2472967,2186703]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729132,123729132,133663588,123729132,123729132,122356402,101767890,139243922,139243922,139243922,139243922,101767890,101767890,101767890,101767890,72550905,115463910,112196064,155927022,174072210],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,3202821,3886331,2791036,2791036,2791036,2791036,3886331,3886331,3886331,3886331,5532329,3395806,3507463,2472337,2186703]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841373,116668210,101827644,132770651,132770651,132770651,132770651,101827644,101827644,101827644,101827644,70735099,115467806,112215653,155574830,174072210],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,3362087,3883805,2933191,2933191,2933191,2933191,3883805,3883805,3883805,3883805,5676878,3395697,3506782,2478202,2186703]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,128179003,104317418,145870153,145870153,145870153,145870153,104317418,104317418,104317418,104317418,74409618,115644083,113102096,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3781408,2645522,2645522,2645522,2645522,3781408,3781408,3781408,3781408,5384364,3390762,3475960,2466333,2186703]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020,108799020,108799020,108799020,108799020,129300569,129300569,157941318,129300569,129300569,119908534,109785829,136458202,136458202,136458202,136458202,109785829,109785829,109785829,109785829,71769488,116807413,116118291,155775459,174072210],[3625580,3625580,3625580,3625580,3625580,3009396,3009396,2438792,3009396,3009396,3271360,3591269,2852212,2852212,2852212,2852212,3591269,3591269,3591269,3591269,5594535,3358189,3377484,2474861,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,133663588,101767890,162022605,162022605,162022605,162022605,101767890,101767890,101767890,101767890,78940515,115463910,112196064,157166343,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2913582,3886331,2370825,2370825,2370825,2370825,3886331,3886331,3886331,3886331,5067267,3395806,3507463,2451698,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,124844877,101767890,142075855,142075855,142075855,142075855,101767890,101767890,101767890,101767890,73345286,115463910,112196064,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3395806,3507463,2469771,2186703]⟩,
⟨48940,102017615283,12982189035,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,132068018,132068018,142672019,132068018,132068018,132308937,106207297,150570097,150570097,150570097,150570097,106207297,106207297,106207297,106207297,75727992,116961671,113651436,156543246,174072210],[3013060,3013060,3013060,3013060,3013060,2948622,2948622,2715754,2948622,2948622,2943331,3715696,2561547,2561547,2561547,2561547,3715696,3715696,3715696,3715696,5289493,3353870,3456859,2462075,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767890,101767890,101767890,75157854,115463910,112196064,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3395806,3507463,2463916,2186703]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295,138511295,138511295,138511295,138511295,149920347,149920347,174102110,149920347,149920347,138027543,117786995,157077980,157077980,157077980,157077980,117786995,117786995,117786995,117786995,77553507,118903435,118729174,156897321,174072210],[2807125,2807125,2807125,2807125,2807125,2572367,2572367,2186341,2572367,2572367,2817748,3330761,2453170,2453170,2453170,2453170,3330761,3330761,3330761,3330761,5163213,3299502,3304381,2456178,2186703]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,124444852,107482316,141620619,141620619,141620619,141620619,107482316,107482316,107482316,107482316,73217589,117391836,114069425,156056331,174072210],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,3144345,3671363,2738843,2738843,2738843,2738843,3671363,3671363,3671363,3671363,5479257,3341826,3442326,2470183,2186703]⟩]
private theorem success : checkAll p_27_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_0_0_0 lg mn ≤ 113268780589460579 := by decide +kernel
theorem cert : Cert p_27_24_0_0_0 ![5000000000000,1490000000000,0,0] 113268780589460579 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_0_0_0 113268780589460579 ≤ 115758312805603606 := by decide +kernel
end p_27_24_0_0_0_v

namespace p_27_24_16_0_0_v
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
![1747737787,61901233409,8790397640,605418737],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,253822972971,0,454112208],
![4094530840597,146725234321,66880874645,1286205884],
![0,0,0,153628035],
![40800751580979,714654931693,29180259265,0],
![20481036075397,190096770338,26029629535,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627807724,111526199318,19936599126,462262221]
  | some i => match i.val with
    | 1 => ![440665761138,123979518370,18350575204,406539173]
    | 3 => ![437124678224,124288219531,18350575204,410049830]
    | 4 => ![437124678224,124288219531,18350575204,410049830]
    | 5 => ![1398256388070,100557674335,18320554762,482365829]
    | 7 => ![1410799272661,100557674335,18320554762,477587997]
    | 9 => ![1294150114757,100561592881,18337173537,522485695]
    | 10 => ![1530204751811,100738914704,19089215242,446824512]
    | 12 => ![1360600359517,101909136178,21647751459,496709743]
    | 13 => ![1821273533924,100557674335,18320554762,473540050]
    | 15 => ![1461830960781,100557674335,18320554762,473540050]
    | 16 => ![1581895545828,102463090410,19882072307,429226979]
    | 17 => ![1578272119436,100557674335,18320554762,473540050]
    | 18 => ![1732171109856,104017576266,22775521296,384580330]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,97030180,88838871,110422198,110422198,110422198,110422198,88838871,88838871,88838871,88838871,64466172,115463910,112196064,148053490,167105505],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,4086611,4481139,3569142,3569142,3569142,3569142,4481139,4481139,4481139,4481139,6249141,3395806,3507463,2603457,2286179]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463911,112196064,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729133,123729133,133663588,123729133,123729133,121744775,101767890,138547879,138547879,138547879,138547879,101767890,101767890,101767890,101767890,72355659,115463910,112196064,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,3219946,3886331,2806322,2806322,2806322,2806322,3886331,3886331,3886331,3886331,5547872,3395806,3507463,2577973,2286179]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729132,123729132,133663588,123729132,123729132,122356402,101767890,139243922,139243922,139243922,139243922,101767890,101767890,101767890,101767890,72550905,115463910,112196064,149621595,167105505],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,3202821,3886331,2791036,2791036,2791036,2791036,3886331,3886331,3886331,3886331,5532329,3395806,3507463,2577343,2286179]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841373,116668210,101827644,132770651,132770651,132770651,132770651,101827644,101827644,101827644,101827644,70735099,115467806,112215653,149269403,167105505],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,3362087,3883805,2933191,2933191,2933191,2933191,3883805,3883805,3883805,3883805,5676878,3395697,3506782,2583208,2286179]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920451,128179003,104317418,145870153,145870153,145870153,145870153,104317418,104317418,104317418,104317418,74409618,115644083,113102096,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3781408,2645522,2645522,2645522,2645522,3781408,3781408,3781408,3781408,5384364,3390762,3475960,2571339,2286179]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020,108799020,108799020,108799020,108799020,129300569,129300569,157941318,129300569,129300569,119908534,109785829,136458202,136458202,136458202,136458202,109785829,109785829,109785829,109785829,71769488,116807413,116118291,149470032,167105505],[3625580,3625580,3625580,3625580,3625580,3009396,3009396,2438792,3009396,3009396,3271360,3591269,2852212,2852212,2852212,2852212,3591269,3591269,3591269,3591269,5594535,3358189,3377484,2579867,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729133,123729133,133663588,123729133,123729133,142372483,101767890,162022605,162022605,162022605,162022605,101767890,101767890,101767890,101767890,78940515,115463910,112196064,150860916,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2722332,3886331,2370825,2370825,2370825,2370825,3886331,3886331,3886331,3886331,5067267,3395806,3507463,2556704,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729133,123729133,124844877,101767890,142075855,142075855,142075855,142075855,101767890,101767890,101767890,101767890,73345286,115463910,112196064,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3395806,3507463,2574777,2286179]⟩,
⟨48940,102416217595,12899275363,0,0,0,0,[126494678,126494678,126494678,126494678,126494678,134275186,134275186,145056405,134275186,134275186,130699623,107382336,148738667,148738667,148738667,148738667,107382336,107382336,107382336,107382336,75214260,117358105,114036649,150138176,167105505],[3086951,3086951,3086951,3086951,3086951,2900151,2900151,2663392,2900151,2900151,2978672,3674839,2592046,2592046,2592046,2592046,3674839,3674839,3674839,3674839,5325031,3342770,3443465,2568740,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767890,101767890,101767890,75157854,115463910,112196064,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3395806,3507463,2568922,2286179]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295,138511295,138511295,138511295,138511295,149920347,149920347,166169509,149920347,149920347,138027543,117786995,157077980,157077980,157077980,157077980,117786995,117786995,117786995,117786995,77553507,118903435,117447610,150591894,167105505],[2807125,2807125,2807125,2807125,2807125,2572367,2572367,2301766,2572367,2572367,2817748,3330761,2453170,2453170,2453170,2453170,3330761,3330761,3330761,3330761,5163213,3299502,3340264,2561184,2286179]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,124444852,107482316,141620619,141620619,141620619,141620619,107482316,107482316,107482316,107482316,73217589,117391836,114069425,149750904,167105505],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,3144345,3671363,2738843,2738843,2738843,2738843,3671363,3671363,3671363,3671363,5479257,3341826,3442326,2575189,2286179]⟩]
private theorem success : checkAll p_27_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_16_0_0 lg mn ≤ 111266038515330039 := by decide +kernel
theorem cert : Cert p_27_24_16_0_0 ![5000000000000,1490000000000,0,0] 111266038515330039 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_16_0_0 111266038515330039 ≤ 113778285440146325 := by decide +kernel
end p_27_24_16_0_0_v

namespace p_27_24_24_0_0_v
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
![2019865963735,301530945163,0,1992675867],
![3492077870855,115818923512,58649791649,0],
![41663864952020,0,0,196524127],
![0,908281801652,61435337955,0],
![20482783813185,2636475511,3754140239,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627807724,111526199318,19936599126,462261488]
  | some i => match i.val with
    | 1 => ![440665761138,123411226343,18350575204,406539173]
    | 3 => ![437124678224,123411226343,18350575204,410049830]
    | 4 => ![437124678224,123411226343,18350575204,410049830]
    | 5 => ![1398256388070,100557674335,18320554763,482365829]
    | 7 => ![1410799272661,100557674335,18320554763,477587997]
    | 9 => ![1294150114757,100561592881,18337173538,522485695]
    | 10 => ![1530204751811,100738914704,19089215243,460642943]
    | 12 => ![1357593406846,102034714970,21684118810,497855167]
    | 13 => ![1821273533924,100557674335,18320554763,468337419]
    | 15 => ![1461830960781,100557674335,18320554763,468337419]
    | 16 => ![1658773458979,101725180179,19120789747,445937628]
    | 17 => ![1578272119436,100557674335,18320554763,468337419]
    | 18 => ![1732171109856,104017576266,23862795735,384580286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,90740626,95481128,103264565,103264565,103264565,103264565,95481128,95481128,95481128,95481128,60408626,103358206,100432974,148053490,167105505],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,4385083,4152095,3823061,3823061,3823061,3823061,4152095,4152095,4152095,4152095,6682766,3819102,3942763,2603457,2286179]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,90567939,95481128,103068045,103068045,103068045,103068045,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4393806,4152095,3831369,3831369,3831369,3831369,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,90567939,95481128,103068045,103068045,103068045,103068045,95481128,95481128,95481128,95481128,60353500,103358207,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4393806,4152095,3831369,3831369,3831369,3831369,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729133,115455220,95481128,131390246,131390246,131390246,131390246,95481128,95481128,95481128,95481128,68298113,103358207,100432974,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,3396050,4152095,2963506,2963506,2963506,2963506,4152095,4152095,4152095,4152095,5888304,3819102,3942763,2577973,2286179]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729133,123729133,133663588,123729133,123729133,116066847,95481128,132086289,132086289,132086289,132086289,95481128,95481128,95481128,95481128,68493359,103358207,100432974,149621595,167105505],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,3378925,4152095,2948220,2948220,2948220,2948220,4152095,4152095,4152095,4152095,5870582,3819102,3942763,2577343,2286179]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841373,110378656,95495279,125613018,125613018,125613018,125613018,95495279,95495279,95495279,95495279,66677553,103378366,100452563,149269403,167105505],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,3570656,4151497,3111637,3111637,3111637,3111637,4151497,4151497,4151497,4151497,6035402,3818250,3941934,2583208,2286179]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920451,121889448,96135624,138712520,138712520,138712520,138712520,96135624,96135624,96135624,96135624,70352072,104290628,101339006,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3215895,4124427,2802706,2802706,2802706,2802706,4124427,4124427,4124427,4124427,5707370,3782340,3904461,2571339,2286179]⟩,
⟨51784,101988034859,13129712534,0,0,0,0,[108558562,108558562,108558562,108558562,108558562,129133696,129133696,158206649,129133696,129133696,113472345,100815020,129133696,129133696,129133696,129133696,100815020,100815020,100815020,100815020,67665132,106771602,104398068,149460953,167105505],[3633941,3633941,3633941,3633941,3633941,3013060,3013060,2434374,3013060,3013060,3463086,3926612,3013060,3013060,3013060,3013060,3926612,3926612,3926612,3926612,5945760,3696075,3778604,2580018,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,133663588,95481128,154864972,154864972,154864972,154864972,95481128,95481128,95481128,95481128,74882969,103358207,100432974,150860916,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2913582,4152095,2490023,2490023,2490023,2490023,4152095,4152095,4152095,4152095,5347948,3819102,3942763,2556704,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729133,133663588,123729133,123729133,118555323,95481128,134918222,134918222,134918222,134918222,95481128,95481128,95481128,95481128,69287740,103358207,100432974,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3309249,4152095,2886030,2886030,2886030,2886030,4152095,4152095,4152095,4152095,5798477,3819102,3942763,2574777,2286179]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141,132642141,132642141,132642141,132642141,129133696,129133696,139502095,129133696,129133696,128158887,98358378,145847261,145847261,145847261,145847261,98358378,98358378,98358378,98358378,72353426,104328929,101376224,150370289,167105505],[2936014,2936014,2936014,2936014,2936014,3013060,3013060,2785367,3013060,3013060,3040354,4030463,2646025,2646025,2646025,2646025,4030463,4030463,4030463,4030463,5548049,3781008,3902888,2564874,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729133,124233370,95481128,141379947,141379947,141379947,141379947,95481128,95481128,95481128,95481128,71100308,103358207,100432974,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3150267,4152095,2744128,2744128,2744128,2744128,4152095,4152095,4152095,4152095,5647805,3819102,3942763,2568922,2286179]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295,138511295,138511295,138511295,138511295,149920347,149920347,174102110,149920347,149920347,131737988,106705700,149920347,149920347,149920347,149920347,106705700,106705700,106705700,106705700,73495961,110081601,106966084,150591894,167105505],[2807125,2807125,2807125,2807125,2807125,2572367,2572367,2186341,2572367,2572367,2955869,3698366,2572367,2572367,2572367,2572367,3698366,3698366,3698366,3698366,5457097,3580984,3689313,2561184,2286179]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,118155298,101195554,134462985,134462985,134462985,134462985,101195554,101195554,101195554,101195554,69160043,105286132,102306335,149750904,167105505],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,3320449,3910526,2896027,2896027,2896027,2896027,3910526,3910526,3910526,3910526,5810068,3747725,3863569,2575189,2286179]⟩]
private theorem success : checkAll p_27_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_24_0_0 lg mn ≤ 109064962527509710 := by decide +kernel
theorem cert : Cert p_27_24_24_0_0 ![5000000000000,1490000000000,0,0] 109064962527509710 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_24_0_0 109064962527509710 ≤ 111573164905007660 := by decide +kernel
end p_27_24_24_0_0_v

namespace p_27_24_8_0_0_v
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
![0,3580494171,331598787,685959706],
![0,37740979707,7903948008,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2019865963735,301530945163,61622442296,2063590586],
![3492077870855,115812354860,0,0],
![0,0,0,0],
![43752279099431,704989296077,41385208215,0],
![21292518956822,203299074227,27101653857,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627796676,111526199318,19936599126,462261488]
  | some i => match i.val with
    | 1 => ![440665745155,123411226343,18350575204,406539173]
    | 3 => ![437124667176,123411226343,18350575204,410049830]
    | 4 => ![437124667176,123411226343,18350575204,410049830]
    | 5 => ![1398256372085,100557674335,18320554737,482365829]
    | 7 => ![1410799256676,100557674335,18320554737,477587997]
    | 9 => ![1294150098772,100561592881,18337173512,522485695]
    | 10 => ![1530204735826,100738914704,19089215217,460642943]
    | 12 => ![1336892483535,102899208853,21934486165,505740462]
    | 13 => ![1821273517940,100557674335,18320554737,468337136]
    | 15 => ![1461830944797,100557674335,18320554737,468337136]
    | 16 => ![1658773442995,102650115410,19120789721,445937628]
    | 17 => ![1578272103453,100557674335,18320554737,468337136]
    | 18 => ![1681004521860,106018289186,24425733959,396889931]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,90740626,95481128,103264565,103264565,103264565,103264565,95481128,95481128,95481128,95481128,60408626,103407876,103936882,154358917,174072210],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,4385083,4152095,3823061,3823061,3823061,3823061,4152095,4152095,4152095,4152095,6682766,3817003,3794640,2498451,2186703]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,90567939,95481128,103068045,103068045,103068045,103068045,95481128,95481128,95481128,95481128,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4393806,4152095,3831369,3831369,3831369,3831369,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,90567939,95481128,103068045,103068045,103068045,103068045,95481128,95481128,95481128,95481128,60353500,103358206,103936882,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4393806,4152095,3831369,3831369,3831369,3831369,4152095,4152095,4152095,4152095,6689122,3819102,3794640,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729132,115455220,95481128,131390246,131390246,131390246,131390246,95481128,95481128,95481128,95481128,68298113,103936882,103936882,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,3396050,4152095,2963506,2963506,2963506,2963506,4152095,4152095,4152095,4152095,5888304,3794640,3794640,2472967,2186703]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729133,123729133,133663588,123729133,123729133,116066847,95481128,132086289,132086289,132086289,132086289,95481128,95481128,95481128,95481128,68493359,103936882,103936882,155927022,174072210],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,3378925,4152095,2948220,2948220,2948220,2948220,4152095,4152095,4152095,4152095,5870582,3794640,3794640,2472337,2186703]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841373,110378656,95495279,125613018,125613018,125613018,125613018,95495279,95495279,95495279,95495279,66677553,103944369,103956471,155574830,174072210],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,3570656,4151497,3111637,3111637,3111637,3111637,4151497,4151497,4151497,4151497,6035402,3794379,3793958,2478202,2186703]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,121889448,96135624,138712520,138712520,138712520,138712520,96135624,96135624,96135624,96135624,70352072,104283176,104842913,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3215895,4124427,2802706,2802706,2802706,2802706,4124427,4124427,4124427,4124427,5707370,3782599,3763136,2466333,2186703]⟩,
⟨51784,102852139852,12936912303,0,0,0,0,[106903234,106903234,106903234,106903234,106903234,127984928,127984928,160033207,127984928,127984928,112462900,103936882,127984928,127984928,127984928,127984928,103936882,103936882,103936882,103936882,67342894,108410833,108197068,155703879,174072210],[3691498,3691498,3691498,3691498,3691498,3045225,3045225,2403955,3045225,3045225,3498185,3794640,3045225,3045225,3045225,3045225,3794640,3794640,3794640,3794640,5975009,3639078,3646511,2476053,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,136082929,95481128,154864972,154864972,154864972,154864972,95481128,95481128,95481128,95481128,74882969,103936882,103936882,157166343,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2860453,4152095,2490023,2490023,2490023,2490023,4152095,4152095,4152095,4152095,5347948,3794640,3794640,2451698,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729132,123729133,118555323,95481128,134918222,134918222,134918222,134918222,95481128,95481128,95481128,95481128,69287740,103936882,103936882,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3309249,4152095,2886030,2886030,2886030,2886030,4152095,4152095,4152095,4152095,5798477,3794640,3794640,2469771,2186703]⟩,
⟨48940,102603158462,12860389603,0,0,0,0,[132642141,132642141,132642141,132642141,132642141,129133696,129133696,139502095,129133696,129133696,128158887,98358378,145847261,145847261,145847261,145847261,98358378,98358378,98358378,98358378,72353426,107934892,104880131,156675716,174072210],[2936014,2936014,2936014,2936014,2936014,3013060,3013060,2785367,3013060,3013060,3040354,4030463,2646025,2646025,2646025,2646025,4030463,4030463,4030463,4030463,5548049,3655627,3761842,2459869,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,124233370,95481128,141379947,141379947,141379947,141379947,95481128,95481128,95481128,95481128,71100308,103936882,103936882,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3150267,4152095,2744128,2744128,2744128,2744128,4152095,4152095,4152095,4152095,5647805,3794640,3794640,2463916,2186703]⟩,
⟨50132,105969817072,11725709437,0,0,0,0,[134419814,134419814,134419814,134419814,134419814,147080934,147080934,178209299,147080934,147080934,129242940,111659002,147080934,147080934,147080934,147080934,111659002,111659002,111659002,111659002,72699482,114370434,111133535,156742837,174072210],[2896975,2896975,2896975,2896975,2896975,2619653,2619653,2136734,2619653,2619653,3010661,3526137,2619653,2619653,2619653,2619653,3526137,3526137,3526137,3526137,5520501,3431859,3544408,2458751,2186703]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,118155298,101195554,134462985,134462985,134462985,134462985,101195554,101195554,101195554,101195554,69160043,108892094,105810243,156056331,174072210],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,3320449,3910526,2896027,2896027,2896027,2896027,3910526,3910526,3910526,3910526,5810068,3622344,3729502,2470183,2186703]⟩]
private theorem success : checkAll p_27_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_24_8_0_0 lg mn ≤ 111208147213828245 := by decide +kernel
theorem cert : Cert p_27_24_8_0_0 ![5000000000000,1490000000000,0,0] 111208147213828245 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_24_8_0_0 111208147213828245 ≤ 113695213695799118 := by decide +kernel
end p_27_24_8_0_0_v

namespace p_27_25_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23196597649,492406064,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![285107391107,1931339680,9984053191,606874149],
![1747142040,62322309984,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,251641115922,0,453814932],
![4094530840596,148907091370,66880874645,1440131194],
![0,0,0,0],
![42889165728390,902115226520,57634298294,0],
![21290771814781,0,3845625031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345803670,100606892572,18189826075,460969581]
  | some i => match i.val with
    | 1 => ![440665989388,126470076580,17858169142,406539197]
    | 3 => ![440665989388,126470076580,17858169142,406539197]
    | 4 => ![440665989388,126470076580,17858169142,406539197]
    | 5 => ![1398256372086,100557674335,17828148675,482365829]
    | 7 => ![1472720102883,101170109665,18330048854,456405117]
    | 9 => ![1418351152942,100557674335,17844767451,474712175]
    | 10 => ![1530204735827,100702853975,18623438969,446824514]
    | 12 => ![1360060105444,101903972518,20051095265,496915610]
    | 13 => ![1821862407532,100557674335,17828148675,473540052]
    | 15 => ![1461830944798,100557674335,17828148675,473540052]
    | 16 => ![1605762118720,102457001754,19384677076,429336548]
    | 17 => ![1578272103454,100557674335,17828148675,473540052]
    | 18 => ![1750384194605,103305403314,23335017714,403252098]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125535805597,17849059968,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,125535805597,17849059968,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,125535805597,17849059968,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,121744775,101767890,138547879,138547879,138547879,138547879,101767890,101767890,101767890,101767890,72355659,115463910,112196064,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,3219946,3886331,2806322,2806322,2806322,2806322,3886331,3886331,3886331,3886331,5547872,3395806,3507463,2472967,2186703]⟩,
⟨49888,101123818495,12789177533,0,0,0,0,[117764572,117764572,117764572,117764572,117764572,126858505,126858505,137325447,126858505,126858505,125375868,103572475,142680132,142680132,142680132,142680132,103572475,103572475,103572475,103572475,73514791,116072739,112787661,156113976,174072210],[3331389,3331389,3331389,3331389,3331389,3076764,3076764,2833167,3076764,3076764,3118277,3810044,2715576,2715576,2715576,2715576,3810044,3810044,3810044,3810044,5455598,3378760,3486893,2469223,2186703]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841373,133784840,123841373,123841373,122724653,101767890,139662999,139662999,139662999,139662999,101767891,101767891,101767891,101767891,72668460,115463910,112215653,155949823,174072210],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,3192510,3886331,2781833,2781833,2781833,2781833,3886331,3886331,3886331,3886331,5522971,3395806,3506782,2471957,2186703]⟩,
⟨58946,100656772999,18614014896,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,128179003,104148907,145870153,145870153,145870153,145870153,104148907,104148907,104148907,104148907,74409618,115608235,113102096,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3787267,2645522,2645522,2645522,2645522,3787267,3787267,3787267,3787267,5384364,3391765,3475960,2466333,2186703]⟩,
⟨51784,101857351221,13158870838,0,0,0,0,[108755803,108755803,108755803,108755803,108755803,120606584,120606584,149884602,120606584,120606584,119882180,109761699,136428210,136428210,136428210,136428210,109761699,109761699,109761699,109761699,71761075,116802280,114816676,155773827,174072210],[3627083,3627083,3627083,3627083,3627083,3251815,3251815,2572963,3251815,3251815,3272097,3592108,2852870,2852870,2852870,2852870,3592108,3592108,3592108,3592108,5595204,3358333,3416343,2474888,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,142401192,101767890,162055276,162055276,162055276,162055276,101767890,101767890,101767890,101767890,78949680,115463910,112196064,157168121,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2721702,3886331,2370281,2370281,2370281,2370281,3886331,3886331,3886331,3886331,5066633,3395806,3507463,2451668,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,124844877,101767890,142075855,142075855,142075855,142075855,101767890,101767890,101767890,101767890,73345286,115463910,112196064,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3395806,3507463,2469771,2186703]⟩,
⟨48940,102410131679,12900541300,0,0,0,0,[128403152,128403152,128403152,128403152,128403152,134241487,134241487,145020000,134241487,134241487,131863440,107364396,150063113,150063113,150063113,150063113,107364396,107364396,107364396,107364396,75585778,117352052,114030767,156515662,174072210],[3033515,3033515,3033515,3033515,3033515,2900891,2900891,2664192,2900891,2900891,2953114,3675463,2569990,2569990,2569990,2569990,3675463,3675463,3675463,3675463,5299331,3342940,3443670,2462534,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767890,101767890,101767890,75157854,115463911,112196064,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3395806,3507463,2463916,2186703]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,142267070,142267070,173844055,142267070,142267070,138915679,115838982,158088696,158088696,158088696,158088696,115838982,115838982,115838982,115838982,77837021,118195457,118687484,156952311,174072210],[2775142,2775142,2775142,2775142,2775142,2724647,2724647,2189458,2724647,2724647,2798245,3385305,2436338,2436338,2436338,2436338,3385305,3385305,3385305,3385305,5143601,3319325,3305548,2455262,2186703]⟩,
⟨51867,100560854764,17554741609,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171802,136302384,126171802,126171802,124772447,102837495,141993428,141993428,141993428,141993428,102837495,102837495,102837495,102837495,73322165,115512839,112622379,156076615,174072210],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,3135173,3841115,2730656,2730656,2730656,2730656,3841115,3841115,3841115,3841115,5470932,3394436,3492640,2469846,2186703]⟩]
private theorem success : checkAll p_27_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_0_0_0 lg mn ≤ 111384435768159527 := by decide +kernel
theorem cert : Cert p_27_25_0_0_0 ![5000000000000,1490000000000,0,0] 111384435768159527 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_0_0_0 111384435768159527 ≤ 113802137749078033 := by decide +kernel
end p_27_25_0_0_0_v

namespace p_27_25_17_0_0_v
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
![305435441264,64289710391,1197654260,0],
![1747737786,0,8786398933,606874149],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,400548207292,0,453823435],
![4094530840596,0,66880874645,1440122690],
![40800751580979,0,0,0],
![0,714501621764,51455748561,0],
![20481036075399,190250080268,3754140237,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314881479298,100557674335,17820168149,514124797]
  | some i => match i.val with
    | 1 => ![440666000434,125628445307,17850188591,406539197]
    | 3 => ![440666000434,125628445307,17850188591,406539197]
    | 4 => ![440666000434,125628445307,17850188591,406539197]
    | 5 => ![1418584671266,100557674335,17820168149,474623293]
    | 7 => ![1487593721146,101175824668,18326751334,456620338]
    | 9 => ![1438679120913,100561592881,17836786925,472962303]
    | 10 => ![1530204751811,100738914704,18615458418,446824513]
    | 12 => ![1360600359517,101909136178,21262911879,496709743]
    | 13 => ![1821871697366,100557674335,17820168149,473540051]
    | 15 => ![1461830960781,100557674335,17820168149,473540051]
    | 16 => ![1615187680246,102347687408,19287111651,431303021]
    | 17 => ![1578272119436,100557674335,17820168149,473540051]
    | 18 => ![1750384210587,103305403314,21733343742,406918523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,115463910,112196064,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,125571151605,17841083007,135946601,2863447,100334165,3946940,[70999002,70999001,70999002,70999002,70999002,93275975,93275975,126132647,93275975,93275975,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411047,115463911,112196064,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2603635,2286179]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,122736038,101767890,139675955,139675955,139675955,139675955,101767890,101767891,101767891,101767891,72672094,115463910,112196064,149645101,167105505],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,3192191,3886331,2781549,2781549,2781549,2781549,3886331,3886331,3886331,3886331,5522682,3395806,3507463,2576951,2286179]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913,118953913,118953913,118953913,118953913,126555811,126555811,137359618,126555811,126555811,126101147,103589315,143505513,143505513,143505513,143505513,103589315,103589315,103589315,103589315,73746317,116078420,112793182,149853456,167105505],[3298088,3298088,3298088,3298088,3298088,3085240,3085240,2832416,3085240,3085240,3097970,3809333,2697450,2697450,2697450,2697450,3809333,3809333,3809333,3809333,5437167,3378601,3486701,2573481,2286179]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841372,123841372,123715916,101827644,140791075,140791075,140791075,140791075,101827644,101827644,101827644,101827644,72984895,115467806,112215653,149705771,167105505],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,3164755,3883805,2757060,2757060,2757060,2757060,3883805,3883805,3883805,3883805,5497781,3395697,3506782,2575941,2286179]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920451,128179003,104317418,145870153,145870153,145870153,145870153,104317418,104317418,104317418,104317418,74409618,115644083,113102096,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3781408,2645522,2645522,2645522,2645522,3781408,3781408,3781408,3781408,5384364,3390762,3475960,2571339,2286179]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020,108799020,108799020,108799020,108799020,119508500,119508500,158784344,119508500,119508500,119908534,109785829,136458202,136458202,136458202,136458202,109785829,109785829,109785829,109785829,71769488,116807413,116254488,149470032,167105505],[3625580,3625580,3625580,3625580,3625580,3282560,3282560,2424753,3282560,3282560,3271360,3591269,2852212,2852212,2852212,2852212,3591269,3591269,3591269,3591269,5594535,3358189,3373671,2579867,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729133,123729133,133663588,123729133,123729133,142401658,101767891,162055806,162055806,162055806,162055806,101767891,101767891,101767891,101767891,78949828,115463910,112196064,150862722,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2721691,3886331,2370273,2370273,2370273,2370273,3886331,3886331,3886331,3886331,5066623,3395806,3507463,2556674,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,124844877,101767890,142075855,142075855,142075855,142075855,101767890,101767891,101767891,101767891,73345286,115463910,112196064,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3395806,3507463,2574777,2286179]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,132323050,107042293,150586159,150586159,150586159,150586159,107042293,107042293,107042293,107042293,75732497,117243381,113925172,150238693,167105505],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,2943021,3686663,2561280,2561280,2561280,2561280,3686663,3686663,3686663,3686663,5289182,3345982,3447341,2567066,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767890,101767891,101767891,75157854,115463910,112196064,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3395806,3507463,2568922,2286179]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,141138994,141138994,162216607,141138994,141138994,138915679,115838982,158088696,158088696,158088696,158088696,115838982,115838982,115838982,115838982,77837021,118195457,116808993,150646884,167105505],[2775142,2775142,2775142,2775142,2775142,2749420,2749420,2367595,2749420,2749420,2798245,3385305,2436338,2436338,2436338,2436338,3385305,3385305,3385305,3385305,5143601,3319325,3358145,2560268,2286179]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163,105143163,105143163,105143163,105143163,116971401,116971401,133663588,116971401,116971401,117679136,101767891,133921104,133921104,133921104,133921104,101767891,101767891,101767891,101767891,71057811,115463910,112196064,149331996,167105505],[3752697,3752697,3752697,3752697,3752697,3353598,3353598,2913582,3353598,3353598,3333781,3886331,2907927,2907927,2907927,2907927,3886331,3886331,3886331,3886331,5651188,3395806,3507463,2582165,2286179]⟩]
private theorem success : checkAll p_27_25_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_17_0_0 lg mn ≤ 108714155085354816 := by decide +kernel
theorem cert : Cert p_27_25_17_0_0 ![5000000000000,1490000000000,0,0] 108714155085354816 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_17_0_0 108714155085354816 ≤ 111125970016766847 := by decide +kernel
end p_27_25_17_0_0_v

namespace p_27_25_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710268,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792956055053,23160536920,500386615,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305435441264,64289710391,9984053191,0],
![1747748834,0,0,606874149],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054220,251605754006,66880874645,453823435],
![4094530840597,148942453286,0,1286494657],
![0,0,0,153628035],
![42889165728390,698662842364,57634298294,0],
![21290771207987,203452384158,3845625031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314881463313,100557674335,17820168124,514124797]
  | some i => match i.val with
    | 1 => ![440665989387,126505438496,17850188591,406539197]
    | 3 => ![440665989387,126505438496,17850188591,406539197]
    | 4 => ![440665989387,126505438496,17850188591,406539197]
    | 5 => ![1418584655281,100557674335,17820168124,474623293]
    | 7 => ![1487593705160,101175824668,18326751309,456620338]
    | 9 => ![1438679104928,100561592881,17836786900,472962303]
    | 10 => ![1530204735825,100738914704,18615458418,446824513]
    | 12 => ![1360600348469,101909136178,20049825413,496709743]
    | 13 => ![1821871681381,100557674335,17820168124,473540051]
    | 15 => ![1461830944796,100557674335,17820168124,473540051]
    | 16 => ![1615187664261,102347687408,19287111626,431303021]
    | 17 => ![1578272103452,100557674335,17820168124,473540051]
    | 18 => ![1750384194603,103305403314,23329711262,406918523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463911,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,125571151605,17841083007,135946601,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411046,115463911,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3395806,3507463,2498629,2186703]⟩,
⟨66736,125571151605,17841083007,135946601,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,115463910,112196064,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3395806,3507463,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,122736038,101767891,139675955,139675955,139675955,139675955,101767891,101767891,101767891,101767891,72672094,115463910,112196064,155950528,174072210],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,3192191,3886331,2781549,2781549,2781549,2781549,3886331,3886331,3886331,3886331,5522682,3395806,3507463,2471945,2186703]⟩,
⟨49888,101129530927,12787939946,0,0,0,0,[118953913,118953913,118953913,118953913,118953913,126555811,126555811,137359618,126555811,126555811,126101147,103589315,143505513,143505513,143505513,143505513,103589315,103589315,103589315,103589315,73746317,116078420,112793182,156158883,174072210],[3298088,3298088,3298088,3298088,3298088,3085240,3085240,2832416,3085240,3085240,3097970,3809333,2697450,2697450,2697450,2697450,3809333,3809333,3809333,3809333,5437167,3378601,3486701,2468476,2186703]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841372,123841372,123715916,101827644,140791075,140791075,140791075,140791075,101827644,101827644,101827644,101827644,72984895,115467806,112215653,156011198,174072210],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,3164755,3883805,2757060,2757060,2757060,2757060,3883805,3883805,3883805,3883805,5497781,3395697,3506782,2470935,2186703]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920450,128179003,104317418,145870153,145870153,145870153,145870153,104317418,104317418,104317418,104317418,74409618,115644083,113102096,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3781408,2645522,2645522,2645522,2645522,3781408,3781408,3781408,3781408,5384364,3390762,3475960,2466333,2186703]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020,108799020,108799020,108799020,108799020,119508500,119508500,149933566,119508500,119508500,119908534,109785829,136458202,136458202,136458202,136458202,109785829,109785829,109785829,109785829,71769488,116807413,114824586,155775459,174072210],[3625580,3625580,3625580,3625580,3625580,3282560,3282560,2572147,3282560,3282560,3271360,3591269,2852212,2852212,2852212,2852212,3591269,3591269,3591269,3591269,5594535,3358189,3416068,2474861,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729133,123729133,133663588,123729133,123729133,142401658,101767890,162055806,162055806,162055806,162055806,101767890,101767890,101767890,101767890,78949828,115463910,112196064,157168149,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2721691,3886331,2370273,2370273,2370273,2370273,3886331,3886331,3886331,3886331,5066623,3395806,3507463,2451668,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729133,123729133,124844877,101767890,142075855,142075855,142075855,142075855,101767890,101767890,101767890,101767890,73345286,115463910,112196064,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3395806,3507463,2469771,2186703]⟩,
⟨48940,102300866507,12923269660,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,132323050,107042293,150586159,150586159,150586159,150586159,107042293,107042293,107042293,107042293,75732497,117243381,113925172,156544120,174072210],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,2943021,3686663,2561280,2561280,2561280,2561280,3686663,3686663,3686663,3686663,5289182,3345982,3447341,2462060,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767891,101767890,101767890,75157854,115463910,112196064,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3395806,3507463,2463916,2186703]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,141138994,141138994,173863568,141138994,141138994,138915679,115838982,158088696,158088696,158088696,158088696,115838982,115838982,115838982,115838982,77837021,118195457,118690636,156952311,174072210],[2775142,2775142,2775142,2775142,2775142,2749420,2749420,2189223,2749420,2749420,2798245,3385305,2436338,2436338,2436338,2436338,3385305,3385305,3385305,3385305,5143601,3319325,3305460,2455262,2186703]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163,105143163,105143163,105143163,105143163,116971401,116971401,133663588,116971401,116971401,117679136,101767890,133921104,133921104,133921104,133921104,101767890,101767890,101767890,101767890,71057811,115463910,112196064,155637423,174072210],[3752697,3752697,3752697,3752697,3752697,3353598,3353598,2913582,3353598,3353598,3333781,3886331,2907927,2907927,2907927,2907927,3886331,3886331,3886331,3886331,5651188,3395806,3507463,2477160,2186703]⟩]
private theorem success : checkAll p_27_25_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_1_0_0 lg mn ≤ 110933807097498684 := by decide +kernel
theorem cert : Cert p_27_25_1_0_0 ![5000000000000,1490000000000,0,0] 110933807097498684 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_1_0_0 110933807097498684 ≤ 113322907320187465 := by decide +kernel
end p_27_25_1_0_0_v

namespace p_27_25_24_0_0_v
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
![2175992044028,298994377438,0,468638681],
![3492077870854,118355491236,58649791650,1720561313],
![41663864952020,0,0,0],
![0,720035871231,61435337955,0],
![20482783813185,190882405933,3754140238,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345819654,100642953301,18109774251,464715529]
  | some i => match i.val with
    | 1 => ![440666000435,125947794068,17778117294,406539197]
    | 3 => ![440666000435,125947794068,17778117294,406539197]
    | 4 => ![440666000435,125947794068,17778117294,406539197]
    | 5 => ![1398256388071,100557674335,17748096851,482366651]
    | 7 => ![1467913945160,101131663112,18324591086,457879353]
    | 9 => ![1418351168927,100561592881,17764715627,474711484]
    | 10 => ![1530204751812,101064574357,18543387120,446822072]
    | 12 => ![1398959615351,100557674335,20743577797,482098011]
    | 13 => ![1821958142915,100557674335,17748096851,468337418]
    | 15 => ![1461830960782,100557674335,17748096851,468337418]
    | 16 => ![1614898203586,102054809603,19251767874,430496798]
    | 17 => ![1578272119437,100557674335,17748096851,468337418]
    | 18 => ![1750384210588,103305403314,22790641256,403252098]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,82954716,95481128,94404051,94404051,94404051,94404051,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,82954716,95481128,94404051,94404051,94404051,94404051,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨66736,125890356708,17769044132,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,82954716,95481128,94404051,94404051,94404051,94404051,95481128,95481128,95481128,95481128,60353500,103358206,100432974,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,4814324,4152095,4200048,4200048,4200048,4200048,4152095,4152095,4152095,4152095,6689122,3819102,3942763,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,68298113,103358207,100432974,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5888304,3819102,3942763,2577973,2286179]⟩,
⟨49888,101085389237,12797503161,0,0,0,0,[117380254,117380254,117380254,117380254,117380254,126591796,126591796,137869686,126591796,126591796,111238727,97553918,126591796,126591796,126591796,126591796,97553918,97553918,97553918,97553918,69382431,104057521,101112497,149794038,167105505],[3342150,3342150,3342150,3342150,3342150,3084232,3084232,2821215,3084232,3084232,3540751,4064471,3084232,3084232,3084232,3084232,4064471,4064471,4064471,4064471,5789882,3790445,3914037,2574471,2286179]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841373,133784840,123841373,123841373,108821875,95495279,123841372,123841372,123841372,123841372,95495279,95495279,95495279,95495279,68610914,103378366,100452563,149644396,167105505],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,3624786,4151497,3161242,3161242,3161242,3161242,4151497,4151497,4151497,4151497,5859912,3818250,3941934,2576963,2286179]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,114276225,97311647,130048527,130048527,130048527,130048527,97311647,97311647,97311647,97311647,70352072,104290628,101339006,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3435135,4074712,2992970,2992970,2992970,2992970,4074712,4074712,4074712,4074712,5707370,3782340,3904461,2571339,2286179]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111866371,111866371,111866371,111866371,111866371,122765261,122765261,155521121,122765261,122765261,107876275,95481128,122765261,122765261,122765261,122765261,95481128,95481128,95481128,95481128,68309056,103949432,103964203,149585848,167105505],[3518927,3518927,3518927,3518927,3518927,3191373,3191373,2479096,3191373,3191373,3657665,4152095,3191373,3191373,3191373,3191373,4152095,4152095,4152095,4152095,5887311,3794203,3793690,2577938,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,128503082,95481128,146238962,146238962,146238962,146238962,95481128,95481128,95481128,95481128,74893624,103358207,100432974,150862983,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3030717,4152095,2637423,2637423,2637423,2637423,4152095,4152095,4152095,4152095,5347211,3819102,3942763,2556670,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,110942100,95481128,126254228,126254228,126254228,126254228,95481128,95481128,95481128,95481128,69287740,103358207,100432974,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3551064,4152095,3093684,3093684,3093684,3093684,4152095,4152095,4152095,4152095,5798477,3819102,3942763,2574777,2286179]⟩,
⟨48940,102008120452,12984164064,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,133884505,133884505,144634356,133884505,133884505,118406159,100887586,134748471,134748471,134748471,134748471,100887586,100887586,100887586,100887586,71670446,105182230,102205374,150237819,167105505],[3013060,3013060,3013060,3013060,3013060,2908731,2908731,2672660,2908731,2908731,3313425,3923544,2889758,2889758,2889758,2889758,3923544,3923544,3923544,3923544,5602419,3751338,3867837,2567081,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,116620146,95481128,132715954,132715954,132715954,132715954,95481128,95481128,95481128,95481128,71100308,103358207,100432974,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3363432,4152095,2934393,2934393,2934393,2934393,4152095,4152095,4152095,4152095,5647805,3819102,3942763,2568922,2286179]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,142267070,142267070,170456466,142267070,142267070,125012902,104942525,142267070,142267070,142267070,142267070,104942525,104942525,104942525,104942525,73779475,109199496,106377107,150646884,167105505],[2775142,2775142,2775142,2775142,2775142,2724647,2724647,2230374,2724647,2724647,3128440,3759673,2724647,2724647,2724647,2724647,3759673,3759673,3759673,3759673,5434527,3611656,3709792,2560268,2286179]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171802,136302384,126171801,126171801,110869670,95789088,126171801,126171801,126171801,126171801,95789088,95789088,95789088,95789088,69264619,103796938,100859289,149771188,167105505],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,3553583,4139077,3095992,3095992,3095992,3095992,4139077,4139077,4139077,4139077,5800575,3800556,3924741,2574851,2286179]⟩]
private theorem success : checkAll p_27_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_24_0_0 lg mn ≤ 106965973305641111 := by decide +kernel
theorem cert : Cert p_27_25_24_0_0 ![5000000000000,1490000000000,0,0] 106965973305641111 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_24_0_0 106965973305641111 ≤ 109402344985541137 := by decide +kernel
end p_27_25_24_0_0_v
end
end Band78A1.Early80
