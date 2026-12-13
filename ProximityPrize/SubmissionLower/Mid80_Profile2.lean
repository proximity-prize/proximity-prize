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
private def p_27_25_25_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 0) i k = p_27_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_seedLimit_eq : p_27_25_25_0_0.seedLimit = (62822823183542 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0.history p_27_25_25_0_0_seedTab p_27_25_25_0_0_seedRun]; decide +kernel
private def p_27_25_25_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 2) i k = p_27_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 2) p_27_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_pointLimit_eq : p_27_25_25_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 2) (fun _ => p_27_25_25_0_0.initialMass) p_27_25_25_0_0_pointTab p_27_25_25_0_0_pointRun]; decide +kernel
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
private def p_27_25_8_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 0) i k = p_27_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_seedLimit_eq : p_27_25_8_0_0.seedLimit = (62979169383602 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0.history p_27_25_8_0_0_seedTab p_27_25_8_0_0_seedRun]; decide +kernel
private def p_27_25_8_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 2) i k = p_27_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 2) p_27_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_pointLimit_eq : p_27_25_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 2) (fun _ => p_27_25_8_0_0.initialMass) p_27_25_8_0_0_pointTab p_27_25_8_0_0_pointRun]; decide +kernel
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
private def p_27_25_9_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 0) i k = p_27_25_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_seedLimit_eq : p_27_25_9_0_0.seedLimit = (62822823183542 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0.history p_27_25_9_0_0_seedTab p_27_25_9_0_0_seedRun]; decide +kernel
private def p_27_25_9_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 2) i k = p_27_25_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 2) p_27_25_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_pointLimit_eq : p_27_25_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 2) (fun _ => p_27_25_9_0_0.initialMass) p_27_25_9_0_0_pointTab p_27_25_9_0_0_pointRun]; decide +kernel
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
def p_27_26_24_0_0 : Profile := ⟨HS91, ML173, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_26_24_0_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 0) i k = p_27_26_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_seedLimit_eq : p_27_26_24_0_0.seedLimit = (59318302811924 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0.history p_27_26_24_0_0_seedTab p_27_26_24_0_0_seedRun]; decide +kernel
private def p_27_26_24_0_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 2) i k = p_27_26_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 2) p_27_26_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_pointLimit_eq : p_27_26_24_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 2) (fun _ => p_27_26_24_0_0.initialMass) p_27_26_24_0_0_pointTab p_27_26_24_0_0_pointRun]; decide +kernel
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
def p_27_27_0_0_0 : Profile := ⟨HS92, ML176, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = (60573774433654 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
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
def p_27_27_11_0_0 : Profile := ⟨HS93, ML179, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_27_27_11_0_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 0) i k = p_27_27_11_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_seedLimit_eq : p_27_27_11_0_0.seedLimit = (55128697789594 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0.history p_27_27_11_0_0_seedTab p_27_27_11_0_0_seedRun]; decide +kernel
private def p_27_27_11_0_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 2) i k = p_27_27_11_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 2) p_27_27_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_pointLimit_eq : p_27_27_11_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 2) (fun _ => p_27_27_11_0_0.initialMass) p_27_27_11_0_0_pointTab p_27_27_11_0_0_pointRun]; decide +kernel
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
def p_27_27_19_0_0 : Profile := ⟨HS94, ML182, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_27_27_19_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 0) i k = p_27_27_19_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_seedLimit_eq : p_27_27_19_0_0.seedLimit = (56776829048196 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0.history p_27_27_19_0_0_seedTab p_27_27_19_0_0_seedRun]; decide +kernel
private def p_27_27_19_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 2) i k = p_27_27_19_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 2) p_27_27_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_pointLimit_eq : p_27_27_19_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 2) (fun _ => p_27_27_19_0_0.initialMass) p_27_27_19_0_0_pointTab p_27_27_19_0_0_pointRun]; decide +kernel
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
private def p_27_27_3_0_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 0) i k = p_27_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_seedLimit_eq : p_27_27_3_0_0.seedLimit = (56776829048196 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0.history p_27_27_3_0_0_seedTab p_27_27_3_0_0_seedRun]; decide +kernel
private def p_27_27_3_0_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 2) i k = p_27_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 2) p_27_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_pointLimit_eq : p_27_27_3_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 2) (fun _ => p_27_27_3_0_0.initialMass) p_27_27_3_0_0_pointTab p_27_27_3_0_0_pointRun]; decide +kernel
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
private def p_27_2_0_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 0) i k = p_27_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_seedLimit_eq : p_27_2_0_0_0.seedLimit = (62010885986500 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0.history p_27_2_0_0_0_seedTab p_27_2_0_0_0_seedRun]; decide +kernel
private def p_27_2_0_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 2) i k = p_27_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 2) p_27_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_pointLimit_eq : p_27_2_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 2) (fun _ => p_27_2_0_0_0.initialMass) p_27_2_0_0_0_pointTab p_27_2_0_0_0_pointRun]; decide +kernel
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
private def p_27_3_0_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 0) i k = p_27_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_seedLimit_eq : p_27_3_0_0_0.seedLimit = (61618226349628 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0.history p_27_3_0_0_0_seedTab p_27_3_0_0_0_seedRun]; decide +kernel
private def p_27_3_0_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 2) i k = p_27_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 2) p_27_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_pointLimit_eq : p_27_3_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 2) (fun _ => p_27_3_0_0_0.initialMass) p_27_3_0_0_0_pointTab p_27_3_0_0_0_pointRun]; decide +kernel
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
private def p_27_3_1_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 0) i k = p_27_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_seedLimit_eq : p_27_3_1_0_0.seedLimit = (61461880149568 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0.history p_27_3_1_0_0_seedTab p_27_3_1_0_0_seedRun]; decide +kernel
private def p_27_3_1_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 2) i k = p_27_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 2) p_27_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_pointLimit_eq : p_27_3_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 2) (fun _ => p_27_3_1_0_0.initialMass) p_27_3_1_0_0_pointTab p_27_3_1_0_0_pointRun]; decide +kernel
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
def p_27_8_0_0_0 : Profile := ⟨HS99, ML189, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = (65073064417548 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]; decide +kernel
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]; decide +kernel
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
private def p_27_8_8_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 0) i k = p_27_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_seedLimit_eq : p_27_8_8_0_0.seedLimit = (63424933158946 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0.history p_27_8_8_0_0_seedTab p_27_8_8_0_0_seedRun]; decide +kernel
private def p_27_8_8_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 2) i k = p_27_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 2) p_27_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_pointLimit_eq : p_27_8_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 2) (fun _ => p_27_8_8_0_0.initialMass) p_27_8_8_0_0_pointTab p_27_8_8_0_0_pointRun]; decide +kernel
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
private def p_27_9_0_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 0) i k = p_27_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_seedLimit_eq : p_27_9_0_0_0.seedLimit = (64680404780676 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0.history p_27_9_0_0_0_seedTab p_27_9_0_0_0_seedRun]; decide +kernel
private def p_27_9_0_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 2) i k = p_27_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 2) p_27_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_pointLimit_eq : p_27_9_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 2) (fun _ => p_27_9_0_0_0.initialMass) p_27_9_0_0_0_pointTab p_27_9_0_0_0_pointRun]; decide +kernel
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
private def p_27_9_1_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 0) i k = p_27_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_seedLimit_eq : p_27_9_1_0_0.seedLimit = (64524058580616 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0.history p_27_9_1_0_0_seedTab p_27_9_1_0_0_seedRun]; decide +kernel
private def p_27_9_1_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 2) i k = p_27_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 2) p_27_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_pointLimit_eq : p_27_9_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 2) (fun _ => p_27_9_1_0_0.initialMass) p_27_9_1_0_0_pointTab p_27_9_1_0_0_pointRun]; decide +kernel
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
private def p_27_9_8_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 0) i k = p_27_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_seedLimit_eq : p_27_9_8_0_0.seedLimit = (63032273522074 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0.history p_27_9_8_0_0_seedTab p_27_9_8_0_0_seedRun]; decide +kernel
private def p_27_9_8_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 2) i k = p_27_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 2) p_27_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_pointLimit_eq : p_27_9_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 2) (fun _ => p_27_9_8_0_0.initialMass) p_27_9_8_0_0_pointTab p_27_9_8_0_0_pointRun]; decide +kernel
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
private def p_27_9_9_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 0) i k = p_27_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_seedLimit_eq : p_27_9_9_0_0.seedLimit = (62875927322014 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0.history p_27_9_9_0_0_seedTab p_27_9_9_0_0_seedRun]; decide +kernel
private def p_27_9_9_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 2) i k = p_27_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 2) p_27_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_pointLimit_eq : p_27_9_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 2) (fun _ => p_27_9_9_0_0.initialMass) p_27_9_9_0_0_pointTab p_27_9_9_0_0_pointRun]; decide +kernel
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
def p_30_16_16_0_0 : Profile := ⟨HS105, ML197, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_30_16_16_0_0_seedTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 0) i k = p_30_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_seedLimit_eq : p_30_16_16_0_0.seedLimit = (66047877208827 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0.history p_30_16_16_0_0_seedTab p_30_16_16_0_0_seedRun]; decide +kernel
private def p_30_16_16_0_0_pointTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 2) i k = p_30_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 2) p_30_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_pointLimit_eq : p_30_16_16_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 2) (fun _ => p_30_16_16_0_0.initialMass) p_30_16_16_0_0_pointTab p_30_16_16_0_0_pointRun]; decide +kernel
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
def p_30_24_24_0_0 : Profile := ⟨HS106, ML200, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_30_24_24_0_0_seedTab (i : ℕ) : Mass := ML201.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 0) i k = p_30_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_seedLimit_eq : p_30_24_24_0_0.seedLimit = (63401549710978 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0.history p_30_24_24_0_0_seedTab p_30_24_24_0_0_seedRun]; decide +kernel
private def p_30_24_24_0_0_pointTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 2) i k = p_30_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 2) p_30_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_pointLimit_eq : p_30_24_24_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 2) (fun _ => p_30_24_24_0_0.initialMass) p_30_24_24_0_0_pointTab p_30_24_24_0_0_pointRun]; decide +kernel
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
def p_30_24_8_0_0 : Profile := ⟨HS107, ML203, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_30_24_8_0_0_seedTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 0) i k = p_30_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_seedLimit_eq : p_30_24_8_0_0.seedLimit = (63401549710978 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0.history p_30_24_8_0_0_seedTab p_30_24_8_0_0_seedRun]; decide +kernel
private def p_30_24_8_0_0_pointTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 2) i k = p_30_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 2) p_30_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_pointLimit_eq : p_30_24_8_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 2) (fun _ => p_30_24_8_0_0.initialMass) p_30_24_8_0_0_pointTab p_30_24_8_0_0_pointRun]; decide +kernel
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
def p_30_8_8_0_0 : Profile := ⟨HS108, ML206, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_30_8_8_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 0) i k = p_30_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_seedLimit_eq : p_30_8_8_0_0.seedLimit = (63454653849450 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0.history p_30_8_8_0_0_seedTab p_30_8_8_0_0_seedRun]; decide +kernel
private def p_30_8_8_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 2) i k = p_30_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 2) p_30_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_pointLimit_eq : p_30_8_8_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 2) (fun _ => p_30_8_8_0_0.initialMass) p_30_8_8_0_0_pointTab p_30_8_8_0_0_pointRun]; decide +kernel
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
def p_31_0_0_0_0 : Profile := ⟨HS109, ML209, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = (65647321061879 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]; decide +kernel
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]; decide +kernel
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
def p_31_11_0_0_0 : Profile := ⟨HS110, ML212, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_11_0_0_0_seedTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 0) i k = p_31_11_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_seedLimit_eq : p_31_11_0_0_0.seedLimit = (60131978958129 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0.history p_31_11_0_0_0_seedTab p_31_11_0_0_0_seedRun]; decide +kernel
private def p_31_11_0_0_0_pointTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 2) i k = p_31_11_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 2) p_31_11_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_pointLimit_eq : p_31_11_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 2) (fun _ => p_31_11_0_0_0.initialMass) p_31_11_0_0_0_pointTab p_31_11_0_0_0_pointRun]; decide +kernel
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
private def p_31_11_1_0_0_seedTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 0) i k = p_31_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_seedLimit_eq : p_31_11_1_0_0.seedLimit = (59975632758069 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0.history p_31_11_1_0_0_seedTab p_31_11_1_0_0_seedRun]; decide +kernel
private def p_31_11_1_0_0_pointTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 2) i k = p_31_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 2) p_31_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_pointLimit_eq : p_31_11_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 2) (fun _ => p_31_11_1_0_0.initialMass) p_31_11_1_0_0_pointTab p_31_11_1_0_0_pointRun]; decide +kernel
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
def p_31_11_8_0_0 : Profile := ⟨HS112, ML216, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_11_8_0_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 0) i k = p_31_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_seedLimit_eq : p_31_11_8_0_0.seedLimit = (58554807718608 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0.history p_31_11_8_0_0_seedTab p_31_11_8_0_0_seedRun]; decide +kernel
private def p_31_11_8_0_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 2) i k = p_31_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 2) p_31_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_pointLimit_eq : p_31_11_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 2) (fun _ => p_31_11_8_0_0.initialMass) p_31_11_8_0_0_pointTab p_31_11_8_0_0_pointRun]; decide +kernel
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
private def p_31_11_9_0_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 0) i k = p_31_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_seedLimit_eq : p_31_11_9_0_0.seedLimit = (58398461518548 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0.history p_31_11_9_0_0_seedTab p_31_11_9_0_0_seedRun]; decide +kernel
private def p_31_11_9_0_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 2) i k = p_31_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 2) p_31_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_pointLimit_eq : p_31_11_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 2) (fun _ => p_31_11_9_0_0.initialMass) p_31_11_9_0_0_pointTab p_31_11_9_0_0_pointRun]; decide +kernel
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
def p_31_13_9_0_0 : Profile := ⟨HS114, ML220, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_13_9_0_0_seedTab (i : ℕ) : Mass := ML221.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 0) i k = p_31_13_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_seedLimit_eq : p_31_13_9_0_0.seedLimit = (62055375197578 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0.history p_31_13_9_0_0_seedTab p_31_13_9_0_0_seedRun]; decide +kernel
private def p_31_13_9_0_0_pointTab (i : ℕ) : Mass := ML222.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 2) i k = p_31_13_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 2) p_31_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_pointLimit_eq : p_31_13_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 2) (fun _ => p_31_13_9_0_0.initialMass) p_31_13_9_0_0_pointTab p_31_13_9_0_0_pointRun]; decide +kernel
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
def p_31_15_11_0_0 : Profile := ⟨HS115, ML223, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_15_11_0_0_seedTab (i : ℕ) : Mass := ML224.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 0) i k = p_31_15_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_seedLimit_eq : p_31_15_11_0_0.seedLimit = (54177041461038 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0.history p_31_15_11_0_0_seedTab p_31_15_11_0_0_seedRun]; decide +kernel
private def p_31_15_11_0_0_pointTab (i : ℕ) : Mass := ML225.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 2) i k = p_31_15_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 2) p_31_15_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_pointLimit_eq : p_31_15_11_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 2) (fun _ => p_31_15_11_0_0.initialMass) p_31_15_11_0_0_pointTab p_31_15_11_0_0_pointRun]; decide +kernel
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
def p_31_15_15_0_0 : Profile := ⟨HS116, ML226, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := ML227.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = (53584074069988 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]; decide +kernel
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]; decide +kernel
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
def p_31_15_7_0_0 : Profile := ⟨HS117, ML229, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_31_15_7_0_0_seedTab (i : ℕ) : Mass := ML230.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 0) i k = p_31_15_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_seedLimit_eq : p_31_15_7_0_0.seedLimit = (55256665784187 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0.history p_31_15_7_0_0_seedTab p_31_15_7_0_0_seedRun]; decide +kernel
private def p_31_15_7_0_0_pointTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 2) i k = p_31_15_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 2) p_31_15_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_pointLimit_eq : p_31_15_7_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 2) (fun _ => p_31_15_7_0_0.initialMass) p_31_15_7_0_0_pointTab p_31_15_7_0_0_pointRun]; decide +kernel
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
def p_31_16_0_0_0 : Profile := ⟨HS118, ML232, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_16_0_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 0) i k = p_31_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_seedLimit_eq : p_31_16_0_0_0.seedLimit = (65594216923407 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0.history p_31_16_0_0_0_seedTab p_31_16_0_0_0_seedRun]; decide +kernel
private def p_31_16_0_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 2) i k = p_31_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 2) p_31_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_pointLimit_eq : p_31_16_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 2) (fun _ => p_31_16_0_0_0.initialMass) p_31_16_0_0_0_pointTab p_31_16_0_0_0_pointRun]; decide +kernel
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
private def p_31_17_0_0_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 0) i k = p_31_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_seedLimit_eq : p_31_17_0_0_0.seedLimit = (65201557286535 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0.history p_31_17_0_0_0_seedTab p_31_17_0_0_0_seedRun]; decide +kernel
private def p_31_17_0_0_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 2) i k = p_31_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 2) p_31_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_pointLimit_eq : p_31_17_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 2) (fun _ => p_31_17_0_0_0.initialMass) p_31_17_0_0_0_pointTab p_31_17_0_0_0_pointRun]; decide +kernel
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
private def p_31_17_17_0_0_seedTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 0) i k = p_31_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_seedLimit_eq : p_31_17_17_0_0.seedLimit = (65045211086475 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0.history p_31_17_17_0_0_seedTab p_31_17_17_0_0_seedRun]; decide +kernel
private def p_31_17_17_0_0_pointTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 2) i k = p_31_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 2) p_31_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_pointLimit_eq : p_31_17_17_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 2) (fun _ => p_31_17_17_0_0.initialMass) p_31_17_17_0_0_pointTab p_31_17_17_0_0_pointRun]; decide +kernel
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
def p_31_19_0_0_0 : Profile := ⟨HS121, ML237, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_19_0_0_0_seedTab (i : ℕ) : Mass := ML238.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 0) i k = p_31_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_seedLimit_eq : p_31_19_0_0_0.seedLimit = (61148031077985 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0.history p_31_19_0_0_0_seedTab p_31_19_0_0_0_seedRun]; decide +kernel
private def p_31_19_0_0_0_pointTab (i : ℕ) : Mass := ML239.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 2) i k = p_31_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 2) p_31_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_pointLimit_eq : p_31_19_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 2) (fun _ => p_31_19_0_0_0.initialMass) p_31_19_0_0_0_pointTab p_31_19_0_0_0_pointRun]; decide +kernel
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
def p_31_19_16_0_0 : Profile := ⟨HS122, ML240, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_31_19_16_0_0_seedTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 0) i k = p_31_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_seedLimit_eq : p_31_19_16_0_0.seedLimit = (61148031077985 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0.history p_31_19_16_0_0_seedTab p_31_19_16_0_0_seedRun]; decide +kernel
private def p_31_19_16_0_0_pointTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 2) i k = p_31_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 2) p_31_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_pointLimit_eq : p_31_19_16_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 2) (fun _ => p_31_19_16_0_0.initialMass) p_31_19_16_0_0_pointTab p_31_19_16_0_0_pointRun]; decide +kernel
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
private def p_31_19_17_0_0_seedTab (i : ℕ) : Mass := ML241.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 0) i k = p_31_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_seedLimit_eq : p_31_19_17_0_0.seedLimit = (60991684877925 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0.history p_31_19_17_0_0_seedTab p_31_19_17_0_0_seedRun]; decide +kernel
private def p_31_19_17_0_0_pointTab (i : ℕ) : Mass := ML242.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 2) i k = p_31_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 2) p_31_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_pointLimit_eq : p_31_19_17_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 2) (fun _ => p_31_19_17_0_0.initialMass) p_31_19_17_0_0_pointTab p_31_19_17_0_0_pointRun]; decide +kernel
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
private def p_31_19_1_0_0_seedTab (i : ℕ) : Mass := ML238.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 0) i k = p_31_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_seedLimit_eq : p_31_19_1_0_0.seedLimit = (60991684877925 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0.history p_31_19_1_0_0_seedTab p_31_19_1_0_0_seedRun]; decide +kernel
private def p_31_19_1_0_0_pointTab (i : ℕ) : Mass := ML239.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 2) i k = p_31_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 2) p_31_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_pointLimit_eq : p_31_19_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 2) (fun _ => p_31_19_1_0_0.initialMass) p_31_19_1_0_0_pointTab p_31_19_1_0_0_pointRun]; decide +kernel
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
def p_31_19_3_0_0 : Profile := ⟨HS125, ML245, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_19_3_0_0_seedTab (i : ℕ) : Mass := ML246.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 0) i k = p_31_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_seedLimit_eq : p_31_19_3_0_0.seedLimit = (57169106494475 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0.history p_31_19_3_0_0_seedTab p_31_19_3_0_0_seedRun]; decide +kernel
private def p_31_19_3_0_0_pointTab (i : ℕ) : Mass := ML247.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 2) i k = p_31_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 2) p_31_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_pointLimit_eq : p_31_19_3_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 2) (fun _ => p_31_19_3_0_0.initialMass) p_31_19_3_0_0_pointTab p_31_19_3_0_0_pointRun]; decide +kernel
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
private def p_31_1_0_0_0_seedTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 0) i k = p_31_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_seedLimit_eq : p_31_1_0_0_0.seedLimit = (65254661425007 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0.history p_31_1_0_0_0_seedTab p_31_1_0_0_0_seedRun]; decide +kernel
private def p_31_1_0_0_0_pointTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 2) i k = p_31_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 2) p_31_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_pointLimit_eq : p_31_1_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 2) (fun _ => p_31_1_0_0_0.initialMass) p_31_1_0_0_0_pointTab p_31_1_0_0_0_pointRun]; decide +kernel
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
private def p_31_1_1_0_0_seedTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 0) i k = p_31_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_seedLimit_eq : p_31_1_1_0_0.seedLimit = (65098315224947 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0.history p_31_1_1_0_0_seedTab p_31_1_1_0_0_seedRun]; decide +kernel
private def p_31_1_1_0_0_pointTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 2) i k = p_31_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 2) p_31_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_pointLimit_eq : p_31_1_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 2) (fun _ => p_31_1_1_0_0.initialMass) p_31_1_1_0_0_pointTab p_31_1_1_0_0_pointRun]; decide +kernel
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
def p_31_20_0_0_0 : Profile := ⟨HS128, ML250, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = (65263984154745 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ML252.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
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
private def p_31_21_0_0_0_seedTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 0) i k = p_31_21_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_seedLimit_eq : p_31_21_0_0_0.seedLimit = (64871324517873 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0.history p_31_21_0_0_0_seedTab p_31_21_0_0_0_seedRun]; decide +kernel
private def p_31_21_0_0_0_pointTab (i : ℕ) : Mass := ML252.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 2) i k = p_31_21_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 2) p_31_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_pointLimit_eq : p_31_21_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 2) (fun _ => p_31_21_0_0_0.initialMass) p_31_21_0_0_0_pointTab p_31_21_0_0_0_pointRun]; decide +kernel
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
def p_31_24_0_0_0 : Profile := ⟨HS130, ML254, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_31_24_0_0_0_seedTab (i : ℕ) : Mass := ML255.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 0) i k = p_31_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_seedLimit_eq : p_31_24_0_0_0.seedLimit = (64525060665079 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0.history p_31_24_0_0_0_seedTab p_31_24_0_0_0_seedRun]; decide +kernel
private def p_31_24_0_0_0_pointTab (i : ℕ) : Mass := ML256.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 2) i k = p_31_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 2) p_31_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_pointLimit_eq : p_31_24_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 2) (fun _ => p_31_24_0_0_0.initialMass) p_31_24_0_0_0_pointTab p_31_24_0_0_0_pointRun]; decide +kernel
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
private def p_31_24_8_0_0_seedTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 0) i k = p_31_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_seedLimit_eq : p_31_24_8_0_0.seedLimit = (62947889425558 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0.history p_31_24_8_0_0_seedTab p_31_24_8_0_0_seedRun]; decide +kernel
private def p_31_24_8_0_0_pointTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 2) i k = p_31_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 2) p_31_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_pointLimit_eq : p_31_24_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 2) (fun _ => p_31_24_8_0_0.initialMass) p_31_24_8_0_0_pointTab p_31_24_8_0_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737538952725,23150118199,572200392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41302885496,8231842049,685651127],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,417162124691,0,2188215184],
![3490506966796,0,58623408160,0],
![41645122547958,0,0,0],
![0,907873212948,61407701393,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369350557525,100621424708,17740112906,496314543]
  | some i => match i.val with
    | 1 => ![440467767738,125891136711,17770119844,406668675]
    | 3 => ![440467767738,125891136711,17770119844,406668675]
    | 4 => ![440467767738,125891136711,17770119844,406668675]
    | 5 => ![1473006767765,100621427708,17740112906,472467895]
    | 7 => ![1532815405245,100881168643,18083119106,458708483]
    | 9 => ![1493092177965,100621186076,17756724206,468772913]
    | 10 => ![1584576636245,101046153681,18535045415,447077823]
    | 12 => ![1439666708345,101815844028,21077093589,480137847]
    | 13 => ![1821138538785,100621427708,17740112906,469475057]
    | 15 => ![1461173359125,100621427708,17740112906,475190207]
    | 16 => ![1654230998125,101640358023,18846419906,439187875]
    | 17 => ![1577562136965,100621427708,17740112906,469475057]
    | 18 => ![1749596803845,103362018200,22553006193,416834399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 90219103, 90219103, 121998984, 90219103, 90219103, 79277319, 95481128, 90219103, 90219103, 90219103, 90219103, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 103358207, 100432974, 149811416, 162860960],[3329139, 3329139, 3329139, 3329139, 3329139, 3192346, 3192346, 2913473, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5781533, 3818959, 3942615, 2574085, 2356776]⟩,
⟨49888,100853174055,12847812147,0,61995776,0,61995776,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 103774476, 100837463, 149992074, 163242078],[3195175, 3195175, 3195175, 3195175, 3195175, 3099377, 3099377, 2858493, 3099377, 3099377, 3557271, 4099783, 3099377, 3099377, 3099377, 3099377, 4099783, 4099783, 4099783, 4099783, 5703066, 3801363, 3925516, 2571077, 2350429]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 103378366, 100452563, 149872086, 162879417],[3284150, 3284150, 3284150, 3284150, 3284150, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4151342, 3161124, 3161124, 3161124, 3161124, 4151342, 4151342, 4151342, 4151342, 5753141, 3818107, 3941787, 2573075, 2356469]⟩,
⟨58946,101018330662,18533999059,0,61995776,0,61995776,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 104290628, 101339006, 150148424, 163714643],[3079236, 3079236, 3079236, 3079236, 3079236, 3018918, 3018918, 2790321, 3018918, 3018918, 3469472, 4074560, 3018918, 3018918, 3018918, 3018918, 4074560, 4074560, 4074560, 4074560, 5638898, 3782198, 3904315, 2568473, 2342560]⟩,
⟨51784,101709047412,13191960577,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 120875261, 120875261, 158023658, 120875261, 120875261, 106215494, 99807087, 120875261, 120875261, 120875261, 120875261, 99807087, 99807087, 99807087, 99807087, 68952808, 106238303, 104368504, 149710709, 164241406],[3403816, 3403816, 3403816, 3403816, 3403816, 3244170, 3244170, 2437330, 3244170, 3244170, 3715272, 3969073, 3244170, 3244170, 3244170, 3244170, 3969073, 3969073, 3969073, 3969073, 5828660, 3714479, 3779490, 2575762, 2333788]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729132, 123729133, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481129, 95481129, 74893624, 103358207, 100432974, 150862983, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3133565, 4151940, 2729224, 2729224, 2729224, 2729224, 4151940, 4151940, 4151940, 4151940, 5347011, 3818959, 3942615, 2556574, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3210740, 3210740, 2913473, 3210740, 3210740, 3678792, 4151940, 3210740, 3210740, 3210740, 3210740, 4151940, 4151940, 4151940, 4151940, 5798260, 3818959, 3942615, 2574680, 2356776]⟩,
⟨48940,101613157114,13066320790,0,61995776,0,61995776,[132338444, 132338444, 132338444, 132338444, 132338444, 131204183, 131204183, 141738825, 131204183, 131204183, 116683067, 99460652, 132787559, 132787559, 132787559, 132787559, 99460652, 99460652, 99460652, 99460652, 72294306, 104700813, 101737582, 150358822, 164090190],[2942573, 2942573, 2942573, 2942573, 2942573, 2967481, 2967481, 2736145, 2967481, 2967481, 3361545, 3983717, 2932710, 2932710, 2932710, 2932710, 3983717, 3983717, 3983717, 3983717, 5552548, 3767936, 3887467, 2564969, 2336306]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3481370, 4151940, 3029822, 3029822, 3029822, 3029822, 4151940, 4151940, 4151940, 4151940, 5647594, 3818959, 3942615, 2568826, 2356776]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 168796599, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 109199496, 106108944, 150646884, 165016231],[2775038, 2775038, 2775038, 2775038, 2775038, 2816444, 2816444, 2257932, 2816444, 2816444, 3231284, 3759532, 2816444, 2816444, 2816444, 2816444, 3759532, 3759532, 3759532, 3759532, 5434324, 3611521, 3718977, 2560172, 2320885]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 103358206, 100432974, 149498312, 162860960],[3599404, 3599404, 3599404, 3599404, 3599404, 3353472, 3353472, 2913473, 3353472, 3353472, 3843186, 4151940, 3353472, 3353472, 3353472, 3353472, 4151940, 4151940, 4151940, 4151940, 5928055, 3818959, 3942615, 2579299, 2356776]⟩]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 105213326891389275 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 ![5000000000000,1490000000000,0,0] 105213326891389275 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 105213326891389275 ≤ 107559590180789115 := by decide +kernel
end p_27_25_25_0_0_v

namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23150118199,572200392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4146984302,8231842049,685651127],
![0,37155901195,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175013178476,298859875430,61594721566,468935211],
![3490506966797,118295683565,0,1593727072],
![0,0,0,0],
![43732597226555,703886875912,41368294002,0],
![16790647291951,203992902734,23243864311,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688870108,100705810621,18101627580,464970459]
  | some i => match i.val with
    | 1 => ![440467756696,126063578518,17770119844,406668675]
    | 3 => ![440467756696,126063578518,17770119844,406668675]
    | 4 => ![440467756696,126063578518,17770119844,406668675]
    | 5 => ![1397627369328,100842017897,17740112880,482343377]
    | 7 => ![1471733826088,101757826991,18200598780,456483257]
    | 9 => ![1417713110588,100689660297,17756724180,474689324]
    | 10 => ![1529516376368,101126485227,18535045415,447077823]
    | 12 => ![1354948285197,102428980717,19559365837,499073746]
    | 13 => ![1821138522808,100620780777,17740112880,469424742]
    | 15 => ![1461173343148,100620780777,17740112880,469424742]
    | 16 => ![1614171728968,103153778695,19243107480,430476743]
    | 17 => ![1577562120988,100620780777,17740112880,469424742]
    | 18 => ![1749596787868,103362002871,22780404797,403233347]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 103936882, 103936882, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5888084, 3794498, 3794498, 2472875, 2242506]⟩,
⟨49888,101650939197,12674977815,0,61995776,0,61995776,[117738667, 117738667, 117738667, 117738667, 117738667, 126840528, 126840528, 137024804, 126840528, 126840528, 111457293, 97137555, 126840528, 126840528, 126840528, 126840528, 97137555, 97137555, 97137555, 97137555, 69452202, 106114675, 104479908, 156112998, 170234578],[3331990, 3331990, 3331990, 3331990, 3331990, 3077152, 3077152, 2839663, 3077152, 3077152, 3533019, 4081919, 3077152, 3077152, 3077152, 3077152, 4081919, 4081919, 4081919, 4081919, 5783332, 3718777, 3775617, 2469147, 2233986]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 103944369, 103956471, 155949823, 169741384],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4151342, 3161124, 3161124, 3161124, 3161124, 4151342, 4151342, 4151342, 4151342, 5859692, 3794237, 3793816, 2471865, 2242199]⟩,
⟨58946,101018330662,18533999059,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 104905411, 104842913, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3435007, 4074560, 2992858, 2992858, 2992858, 2992858, 4074560, 4074560, 4074560, 4074560, 5707156, 3760823, 3762996, 2466241, 2228840]⟩,
⟨51784,102323334841,13054899966,0,61995776,0,61995776,[108395822, 108395822, 108395822, 108395822, 108395822, 120356764, 120356764, 146945236, 120356764, 120356764, 105759881, 102026401, 120356764, 120356764, 120356764, 120356764, 102026401, 102026401, 102026401, 102026401, 67633452, 107399995, 106082619, 155760235, 170891577],[3639464, 3639464, 3639464, 3639464, 3639464, 3258687, 3258687, 2621815, 3258687, 3258687, 3731113, 3875258, 3258687, 3258687, 3258687, 3258687, 3875258, 3875258, 3875258, 3875258, 5948413, 3674088, 3719892, 2475022, 2225036]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729133, 133663588, 123729133, 123729133, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 103936882, 103936882, 157168410, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3030604, 4151940, 2637324, 2637324, 2637324, 2637324, 4151940, 4151940, 4151940, 4151940, 5347011, 3794498, 3794498, 2451572, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3550932, 4151940, 3093568, 3093568, 3093568, 3093568, 4151940, 4151940, 4151940, 4151940, 5798260, 3794498, 3794498, 2469678, 2242506]⟩,
⟨48940,103049550040,12767535237,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 133884505, 133884505, 144634356, 133884505, 133884505, 118406159, 100887586, 134748471, 134748471, 134748471, 134748471, 100887586, 100887586, 100887586, 100887586, 71670446, 108788193, 105709281, 156543246, 171392921],[3012947, 3012947, 3012947, 3012947, 3012947, 2908622, 2908622, 2672560, 2908622, 2908622, 3313301, 3923398, 2889650, 2889650, 2889650, 2889650, 3923398, 3923398, 3923398, 3923398, 5602209, 3625821, 3732873, 2461982, 2218980]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3363307, 4151940, 2934283, 2934283, 2934283, 2934283, 4151940, 4151940, 4151940, 4151940, 5647594, 3794498, 3794498, 2463824, 2242506]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 109186945, 109881014, 156952311, 171878198],[2775038, 2775038, 2775038, 2775038, 2775038, 2724545, 2724545, 2230291, 2724545, 2724545, 3128323, 3759532, 2724545, 2724545, 2724545, 2724545, 3759532, 3759532, 3759532, 3759532, 5434324, 3611957, 3587825, 2455170, 2213119]⟩,
⟨51867,100596899271,17547907592,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 104099823, 104363196, 156076615, 170124610],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 3553450, 4138922, 3095876, 3095876, 3095876, 3095876, 4138922, 4138922, 4138922, 4138922, 5800358, 3788832, 3779675, 2469753, 2235817]⟩]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 107807123117420693 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 ![5000000000000,1490000000000,0,0] 107807123117420693 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 107807123117420693 ≤ 110181987415837003 := by decide +kernel
end p_27_25_8_0_0_v

namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737538952725,23150118199,572200392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5448766820,8231842049,685651127],
![0,35854118677,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,417155558994,61594721566,465569722],
![3490506966796,0,0,1506061357],
![0,0,0,91031206],
![43732597226555,907879778645,41368294002,0],
![16790647291951,0,23243864311,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369350541548,100620780778,17740112880,496779711]
  | some i => match i.val with
    | 1 => ![440467756696,125891136711,17770119844,406668675]
    | 3 => ![440467756696,125891136711,17770119844,406668675]
    | 4 => ![440467756696,125891136711,17770119844,406668675]
    | 5 => ![1473006751788,100620780778,17740112880,472467895]
    | 7 => ![1532815389268,102190949552,18083119080,458708483]
    | 9 => ![1493092493048,100624641352,17756724180,469172906]
    | 10 => ![1584576620268,101126485228,18535045415,447077823]
    | 12 => ![1424957485197,102428980718,19559365837,483521867]
    | 13 => ![1821138522808,100620780778,17740112880,469424740]
    | 15 => ![1461173343148,100620780778,17740112880,475190207]
    | 16 => ![1688534426168,102687175848,18506731980,446848059]
    | 17 => ![1577562120988,100620780778,17740112880,469424740]
    | 18 => ![1749596787868,103362002872,23271318781,416834399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,125890356708,17769044132,135946601,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,125890356708,17769044132,135946601,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481129, 122726252, 122726252, 122726252, 122726252, 95481129, 95481129, 95481129, 95481129, 69472026, 103936882, 103936882, 156116843, 169722927],[3329139, 3329139, 3329139, 3329139, 3329139, 3192346, 3192346, 2913473, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5781533, 3794498, 3794498, 2469083, 2242506]⟩,
⟨49888,102084867903,12580967969,0,61995776,0,61995776,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 106944153, 104341370, 156297501, 170104045],[3195175, 3195175, 3195175, 3195175, 3195175, 3099377, 3099377, 2858493, 3099377, 3099377, 3557271, 4099783, 3099377, 3099377, 3099377, 3099377, 4099783, 4099783, 4099783, 4099783, 5703066, 3689937, 3780434, 2466075, 2236159]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 103944369, 103956471, 156177514, 169741384],[3284150, 3284150, 3284150, 3284150, 3284150, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4151342, 3161124, 3161124, 3161124, 3161124, 4151342, 4151342, 4151342, 4151342, 5753141, 3794237, 3793816, 2468073, 2242199]⟩,
⟨58946,101018330662,18533999059,0,61995776,0,61995776,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 104905411, 104842913, 156453851, 170576610],[3079236, 3079236, 3079236, 3079236, 3079236, 3018918, 3018918, 2790321, 3018918, 3018918, 3469472, 4074560, 3018918, 3018918, 3018918, 3018918, 4074560, 4074560, 4074560, 4074560, 5638898, 3760823, 3762996, 2463471, 2228840]⟩,
⟨51784,102323334841,13054899966,0,61995776,0,61995776,[113996536, 113996536, 113996536, 113996536, 113996536, 120058608, 120058608, 146945236, 120058608, 120058608, 105497885, 102026401, 120058608, 120058608, 120058608, 120058608, 102026401, 102026401, 102026401, 102026401, 68723730, 107399995, 106082619, 155971704, 171066600],[3444731, 3444731, 3444731, 3444731, 3444731, 3267035, 3267035, 2621815, 3267035, 3267035, 3740223, 3875258, 3267035, 3267035, 3267035, 3267035, 3875258, 3875258, 3875258, 3875258, 5849453, 3674088, 3719892, 2471500, 2222922]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481128, 95481128, 74893624, 103936882, 103936882, 157168410, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3133565, 4151940, 2729224, 2729224, 2729224, 2729224, 4151940, 4151940, 4151940, 4151940, 5347011, 3794498, 3794498, 2451572, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3210740, 3210740, 2913473, 3210740, 3210740, 3678792, 4151940, 3210740, 3210740, 3210740, 3210740, 4151940, 4151940, 4151940, 4151940, 5798260, 3794498, 3794498, 2469678, 2242506]⟩,
⟨48940,102582045152,12864781404,0,61995776,0,61995776,[135082705, 135082705, 135082705, 135082705, 135082705, 128908993, 128908993, 139259350, 128908993, 128908993, 118356560, 98238752, 134692026, 134692026, 134692026, 134692026, 98238752, 98238752, 98238752, 98238752, 72828525, 107894533, 104840914, 156767866, 170574726],[2882310, 2882310, 2882310, 2882310, 2882310, 3019239, 3019239, 2790593, 3019239, 3019239, 3314690, 4035369, 2890889, 2890889, 2890889, 2890889, 4035369, 4035369, 4035369, 4035369, 5510022, 3656893, 3763065, 2458242, 2228862]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481129, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3481370, 4151940, 3029822, 3029822, 3029822, 3029822, 4151940, 4151940, 4151940, 4151940, 5647594, 3794498, 3794498, 2463824, 2242506]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 174039783, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 109186945, 110459922, 156952311, 171878198],[2775038, 2775038, 2775038, 2775038, 2775038, 2816444, 2816444, 2187012, 2816444, 2816444, 3231284, 3759532, 2816444, 2816444, 2816444, 2816444, 3759532, 3759532, 3759532, 3759532, 5434324, 3611957, 3567696, 2455170, 2213119]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 103936882, 103936882, 155803739, 169722927],[3599404, 3599404, 3599404, 3599404, 3599404, 3353472, 3353472, 2913473, 3353472, 3353472, 3843186, 4151940, 3353472, 3353472, 3353472, 3353472, 4151940, 4151940, 4151940, 4151940, 5928055, 3794498, 3794498, 2474297, 2242506]⟩]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 107301576504617712 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 ![5000000000000,1490000000000,0,0] 107301576504617712 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 107301576504617712 ≤ 109647839794017552 := by decide +kernel
end p_27_25_9_0_0_v

namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1256887646732,31828599925,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41313587939,0,597449244],
![0,0,8277232316,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1944176564868,417162124691,0,566916830],
![3490506966796,0,58623408160,1621298354],
![0,0,0,0],
![41645122547958,907873212948,38566630619,0],
![16133335159506,0,22841070774,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1128983514140,113046568489,19631197935,501134844]
  | some i => match i.val with
    | 1 => ![440467767739,123556834866,18296929967,407869623]
    | 3 => ![440467767739,123556834866,18296929967,407869623]
    | 4 => ![440467767739,123556834866,18296929967,407869623]
    | 5 => ![1071753444446,91932240539,18266923031,557676940]
    | 7 => ![1138194869026,93256461730,19679848118,497935340]
    | 9 => ![1001533963146,91931349659,18328924031,564066480]
    | 10 => ![1172989114140,93706335218,20159098436,478816332]
    | 12 => ![1015637119146,92027143315,21154418770,556213229]
    | 13 => ![1376060816906,91932240539,18266923031,557676940]
    | 15 => ![1108680207906,91932243539,18266923031,557676940]
    | 16 => ![1111891489906,91932240539,18266923031,557676940]
    | 17 => ![1197915444546,91932240539,18266923031,557676940]
    | 18 => ![1190130899706,94231043219,22382631566,470307722]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 4209382, 4151940, 3680354, 3680354, 3680354, 3680354, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 4209382, 4151940, 3680354, 3680354, 3680354, 3680354, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 4209382, 4151940, 3680354, 3680354, 3680354, 3680354, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 113603304, 95481128, 129282729, 129282729, 129282729, 129282729, 95481128, 95481128, 95481128, 95481128, 66542346, 103358206, 100432974, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3172853, 3172853, 2920749, 3172853, 3172853, 3458403, 4151940, 3009675, 3009675, 3009675, 3009675, 4151940, 4151940, 4151940, 4151940, 6047448, 3818959, 3942615, 2583548, 2356776]⟩,
⟨49888,93229585679,14499448373,0,61995776,0,61995776,[109441754, 109441754, 109441754, 109441754, 109441754, 132971458, 132971458, 143647998, 132971458, 132971458, 116844663, 100564777, 132971458, 132971458, 132971458, 132971458, 100564777, 100564777, 100564777, 100564777, 67577065, 105073321, 102099548, 149443872, 164020558],[3603097, 3603097, 3603097, 3603097, 3603097, 2928672, 2928672, 2694220, 2928672, 2928672, 3357020, 3937043, 2928672, 2928672, 2928672, 2928672, 3937043, 3937043, 3937043, 3937043, 5953531, 3754984, 3872165, 2580206, 2337466]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841372, 123841372, 110177639, 95533945, 125384257, 125384257, 125384257, 125384257, 95533945, 95533945, 95533945, 95533945, 65448792, 103433451, 100506090, 149031074, 162929850],[4117269, 4117269, 4117269, 4117269, 4117269, 3161124, 3161124, 2910811, 3161124, 3161124, 3577511, 4149707, 3117926, 3117926, 3117926, 3117926, 4149707, 4149707, 4149707, 4149707, 6148031, 3815779, 3939524, 2587080, 2355629]⟩,
⟨58946,93679923134,20158052080,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 134903189, 134903189, 146949484, 134903189, 134903189, 118542114, 102191769, 134903189, 134903189, 134903189, 134903189, 102191769, 102191769, 102191769, 102191769, 68118931, 105622233, 102632925, 149548971, 164107544],[3486773, 3486773, 3486773, 3486773, 3486773, 2886252, 2886252, 2621744, 2886252, 2886252, 3309495, 3868267, 2886252, 2886252, 2886252, 2886252, 3868267, 3868267, 3868267, 3868267, 5904348, 3735899, 3849619, 2578456, 2336017]⟩,
⟨51784,91918257964,15376494272,0,61995776,0,61995776,[97657353, 97657353, 97657353, 97657353, 97657353, 126167229, 126167229, 154411430, 126167229, 126167229, 110865651, 95827178, 126167229, 126167229, 126167229, 126167229, 95827178, 95827178, 95827178, 95827178, 65668422, 104132527, 103838451, 149073674, 163714164],[4059946, 4059946, 4059946, 4059946, 4059946, 3096004, 3096004, 2497483, 3096004, 3096004, 3553590, 4137311, 3096004, 3096004, 3096004, 3096004, 4137311, 4137311, 4137311, 4137311, 6126771, 3787695, 3798658, 2586371, 2342568]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 128449016, 95481128, 146177434, 146177434, 146177434, 146177434, 95481128, 95481128, 95481128, 95481128, 71281451, 103358206, 100432974, 150162370, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3032117, 4151940, 2638675, 2638675, 2638675, 2638675, 4151940, 4151940, 4151940, 4151940, 5633174, 3818959, 3942615, 2568241, 2356776]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 115404796, 95481128, 131332862, 131332862, 131332862, 131332862, 95481128, 95481129, 95481129, 95481129, 67117425, 103358207, 100432974, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3172853, 3172853, 2920749, 3172853, 3172853, 3397334, 4151940, 2964655, 2964655, 2964655, 2964655, 4151940, 4151940, 4151940, 4151940, 5995250, 3818959, 3942615, 2581690, 2356776]⟩,
⟨48940,91822474499,15102890636,0,61995776,0,61995776,[106912591, 106912591, 106912591, 106912591, 106912591, 123422441, 123422441, 133332273, 123422441, 123422441, 115561450, 95481128, 131511137, 131511137, 131511137, 131511137, 95481128, 95481128, 95481128, 95481128, 67167433, 103358206, 100432974, 149364420, 162860960],[3691034, 3691034, 3691034, 3691034, 3691034, 3172853, 3172853, 2920749, 3172853, 3172853, 3392948, 4151940, 2960740, 2960740, 2960740, 2960740, 4151940, 4151940, 4151940, 4151940, 5990711, 3818959, 3942615, 2581529, 2356776]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 119758147, 95481128, 136287059, 136287059, 136287059, 136287059, 95481128, 95481128, 95481128, 95481128, 68507118, 103358206, 100432974, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3275448, 4151940, 2855863, 2855863, 2855863, 2855863, 4151940, 4151940, 4151940, 4151940, 5869114, 3818959, 3942615, 2577202, 2356776]⟩,
⟨50132,94126343610,14308870606,0,61995776,0,61995776,[114435602, 114435602, 114435602, 114435602, 114435602, 135854869, 135854869, 163376341, 135854869, 135854869, 119378374, 103804608, 135854869, 135854869, 135854869, 135854869, 103804608, 103804608, 103804608, 103804608, 68385886, 108353398, 105286792, 149600750, 164150398],[3429465, 3429465, 3429465, 3429465, 3429465, 2865354, 2865354, 2348193, 2865354, 2865354, 3286081, 3800089, 2865354, 2865354, 2865354, 2865354, 3800089, 3800089, 3800089, 3800089, 5880117, 3640939, 3747562, 2577593, 2335303]⟩,
⟨57995,113045788486,19630110666,0,61995776,0,61995776,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 116395289, 100292523, 132460061, 132460061, 132460061, 132460061, 100292523, 100292523, 100292523, 100292523, 67433614, 104981468, 102010295, 149416048, 163997530],[3633892, 3633892, 3633892, 3633892, 3633892, 2939902, 2939902, 2706352, 2939902, 2939902, 3369602, 3948552, 2939902, 2939902, 2939902, 2939902, 3948552, 3948552, 3948552, 3948552, 5966551, 3758178, 3875938, 2580669, 2337849]⟩]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 105644114008765249 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 ![5000000000000,1490000000000,0,0] 105644114008765249 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 105644114008765249 ≤ 108090809038022923 := by decide +kernel
end p_27_26_24_0_0_v

namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1222873254812,31828599925,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![88156914445,2971081013,10024952152,0],
![0,61300411226,0,531765188],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,251795111807,0,539226708],
![4092688924308,148572909695,66850788420,1353867427],
![0,0,0,0],
![42869872125291,699042281722,33787202411,0],
![16790647291951,202667130116,23821169211,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733634688,94538693319,18697741226,537226399]
  | some i => match i.val with
    | 1 => ![440467756696,123556834866,18296929967,407869623]
    | 3 => ![440467756696,123556834866,18296929967,407869623]
    | 4 => ![440467756696,123556834866,18296929967,407869623]
    | 5 => ![1071753428468,91920078948,18266923006,549362061]
    | 7 => ![1149943903097,93420148084,19496900342,506585549]
    | 9 => ![1007757875168,92168631512,18328924006,560600654]
    | 10 => ![1172989103097,93019319836,20326712094,478670237]
    | 12 => ![1002265103097,92210228072,21445062536,563659590]
    | 13 => ![1376060800928,91920078948,18266923006,549362061]
    | 15 => ![1108680191928,91920078948,18266923006,549362061]
    | 16 => ![1111891473928,91920078948,18266923006,549362061]
    | 17 => ![1197915428568,91920078948,18266923006,549362061]
    | 18 => ![1201219903097,93788874934,22260624840,465495914]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 115463911, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 115463910, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 116244660, 101767891, 132288643, 132288643, 132288643, 132288643, 101767891, 101767891, 101767891, 101767891, 70599892, 115463910, 112196064, 155548606, 169722927],[3831854, 3831854, 3831854, 3831854, 3831854, 3172853, 3172853, 2920749, 3172853, 3172853, 3373820, 3886185, 2943666, 2943666, 2943666, 2943666, 3886185, 3886185, 3886185, 3886185, 5687429, 3395679, 3507332, 2478546, 2242506]⟩,
⟨49888,93323734889,14479051122,0,61995776,0,61995776,[110571478, 110571478, 110571478, 110571478, 110571478, 131735323, 131735323, 142312611, 131735323, 131735323, 120059203, 106193453, 136629666, 136629666, 136629666, 136629666, 106193453, 106193453, 106193453, 106193453, 71817585, 116957001, 113646897, 155784788, 170911898],[3563818, 3563818, 3563818, 3563818, 3563818, 2955817, 2955817, 2723545, 2955817, 2955817, 3267019, 3716038, 2848340, 2848340, 2848340, 2848340, 3716038, 3716038, 3716038, 3716038, 5590496, 3353875, 3456888, 2474613, 2224790]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841372, 133784840, 123841372, 123841372, 113122632, 101990919, 128735716, 128735716, 128735716, 128735716, 101990919, 101990919, 101990919, 101990919, 69603266, 115478450, 112269179, 155355301, 169791817],[4091971, 4091971, 4091971, 4091971, 4091971, 3161124, 3161124, 2910811, 3161124, 3161124, 3475116, 3876757, 3024090, 3024090, 3024090, 3024090, 3876757, 3876757, 3876757, 3876757, 5769621, 3395272, 3504790, 2481765, 2241359]⟩,
⟨58946,92922548025,20325665738,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 148172941, 133014760, 133014760, 121183470, 108613412, 137909103, 137909103, 137909103, 137909103, 108613412, 108613412, 108613412, 108613412, 72176477, 116557997, 114593672, 155854398, 170969511],[3486773, 3486773, 3486773, 3486773, 3486773, 2927721, 2927721, 2601370, 2927721, 2927721, 3235541, 3631898, 2820244, 2820244, 2820244, 2820244, 3631898, 3631898, 3631898, 3631898, 5561928, 3365047, 3423969, 2473454, 2224094]⟩,
⟨51784,91894205129,15381860972,0,61995776,0,61995776,[96371576, 96371576, 96371576, 96371576, 96371576, 123536401, 123536401, 156532799, 123536401, 123536401, 112854648, 103327433, 128430744, 128430744, 128430744, 128430744, 103327433, 103327433, 103327433, 103327433, 69517719, 115535251, 115944262, 155338709, 170542701],[4114299, 4114299, 4114299, 4114299, 4114299, 3169663, 3169663, 2462156, 3169663, 3169663, 3484434, 3820260, 3032629, 3032629, 3032629, 3032629, 3820260, 3820260, 3820260, 3820260, 5777385, 3393682, 3382230, 2482041, 2229249]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422441, 123422441, 131090373, 101767891, 149183348, 149183348, 149183348, 149183348, 101767891, 101767891, 101767891, 101767891, 75338997, 115463910, 112196064, 156467797, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2969980, 3886185, 2584544, 2584544, 2584544, 2584544, 3886185, 3886185, 3886185, 3886185, 5316203, 3395679, 3507332, 2463239, 2242506]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767890, 101767890, 101767891, 101767890, 71174971, 115463910, 112196064, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3172853, 3172853, 2920749, 3172853, 3172853, 3323381, 3886185, 2898646, 2898646, 2898646, 2898646, 3886185, 3886185, 3886185, 3886185, 5641651, 3395679, 3507332, 2476688, 2242506]⟩,
⟨48940,91822474499,15102890636,0,61995776,0,61995776,[106912591, 106912591, 106912591, 106912591, 106912591, 123422442, 123422442, 133332273, 123422442, 123422442, 118202806, 101767890, 134517051, 134517051, 134517051, 134517051, 101767890, 101767890, 101767890, 101767890, 71224979, 115463910, 112196064, 155669847, 169722927],[3691034, 3691034, 3691034, 3691034, 3691034, 3172853, 3172853, 2920749, 3172853, 3172853, 3318995, 3886185, 2894732, 2894732, 2894732, 2894732, 3886185, 3886185, 3886185, 3886185, 5637670, 3395679, 3507332, 2476527, 2242506]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767891, 101767891, 101767890, 72564664, 115463910, 112196064, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 3201494, 3886185, 2789855, 2789855, 2789855, 2789855, 3886185, 3886185, 3886185, 3886185, 5531027, 3395679, 3507332, 2472200, 2242506]⟩,
⟨50132,93692738661,14403443492,0,61995776,0,61995776,[115501859, 115501859, 115501859, 115501859, 115501859, 134582089, 134582089, 162485809, 134582089, 134582089, 122560714, 112214111, 139476433, 139476433, 139476433, 139476433, 112214111, 112214111, 112214111, 112214111, 72616126, 117323996, 116906010, 155939672, 171040088],[3394617, 3394617, 3394617, 3394617, 3394617, 2893303, 2893303, 2363023, 2893303, 2893303, 3196980, 3506705, 2785826, 2785826, 2785826, 2785826, 3506705, 3506705, 3506705, 3506705, 5526930, 3343600, 3355303, 2472034, 2223242]⟩,
⟨51867,94537913316,18696687661,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 115170427, 103231579, 131066145, 131066145, 131066145, 131066145, 103231579, 103231579, 103231579, 103231579, 70256971, 115957728, 112675905, 155482093, 170175044],[3921356, 3921356, 3921356, 3921356, 3921356, 3095876, 3095876, 2855527, 3095876, 3095876, 3403916, 3824312, 2970512, 2970512, 2970512, 2970512, 3824312, 3824312, 3824312, 3824312, 5714726, 3381853, 3490648, 2479653, 2234977]⟩]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 107337887342352088 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 ![5000000000000,1490000000000,0,0] 107337887342352088 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 107337887342352088 ≤ 109712751640768398 := by decide +kernel
end p_27_27_0_0_0_v

namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,33981712338,0,0],
![1375678824756,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41463869511,0,566242349],
![0,0,8730477877,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2029144689144,306952618206,61594721566,600624352],
![3490506966796,110202940789,0,1371006727],
![43732597226555,0,0,91031206],
![0,706240936865,40422652520,0],
![16790647291951,201638841781,24189505793,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750177155489,89628202624,17813677444,588833518]
  | some i => match i.val with
    | 1 => ![440467756697,125565171267,17843684407,407247638]
    | 3 => ![440467756697,125565171267,17843684407,407247638]
    | 4 => ![440467756697,125565171267,17843684407,407247638]
    | 5 => ![766179602709,89628202624,17813677444,588833518]
    | 7 => ![965938227169,92113189476,19240538151,539211102]
    | 9 => ![792245611809,91719107214,17837919685,588833518]
    | 10 => ![828644200798,96561997825,19521443015,530380878]
    | 12 => ![688317400798,89715106331,18303550144,643057940]
    | 13 => ![1024314368029,89628202624,17813677444,588833518]
    | 15 => ![829278976589,89628202624,17813677444,588833518]
    | 16 => ![634772619029,91520079237,17813677444,699626062]
    | 17 => ![835221503589,90684282642,17838449130,588833518]
    | 18 => ![670342200798,89851496571,20735970641,661139474]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353501, 103358207, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3855134, 3855134, 2993399, 3855134, 3855134, 4418743, 4151940, 3855134, 3855134, 3855134, 3855134, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3855134, 3855134, 2993399, 3855134, 3855134, 4418743, 4151940, 3855134, 3855134, 3855134, 3855134, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3855134, 3855134, 2993399, 3855134, 3855134, 4418743, 4151940, 3855134, 3855134, 3855134, 3855134, 4151940, 4151940, 4151940, 4151940, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,89519080514,17512091413,0,61995776,0,61995776,[94590002, 94590002, 94590002, 94590002, 94590002, 118912827, 118912827, 130023911, 118912827, 118912827, 104491065, 95481128, 118912827, 118912827, 118912827, 118912827, 95481128, 95481129, 95481129, 95481129, 64956746, 103936882, 103936882, 155241065, 169722927],[4190499, 4190499, 4190499, 4190499, 4190499, 3299115, 3299115, 2993399, 3299115, 3299115, 3775229, 4151940, 3299115, 3299115, 3299115, 3299115, 4151940, 4151940, 4151940, 4151940, 6198544, 3794498, 3794498, 2483667, 2242506]⟩,
⟨49888,92008844997,14763919568,0,61995776,0,61995776,[119251580, 119251580, 119251580, 119251580, 119251580, 130003144, 130003144, 140441353, 130003144, 130003144, 114236347, 100614904, 130003144, 130003144, 130003144, 130003144, 100614904, 100614904, 100614904, 100614904, 68067672, 108696196, 105619888, 155844456, 170961282],[3289631, 3289631, 3289631, 3289631, 3289631, 2993855, 2993855, 2764637, 2993855, 2993855, 3436393, 3934924, 2993855, 2993855, 2993855, 2993855, 3934924, 3934924, 3934924, 3934924, 5909000, 3629020, 3735981, 2473619, 2224194]⟩,
⟨53272,91718327211,17836886983,0,61995776,0,61995776,[97808022, 97808022, 97808022, 97808022, 97808022, 120359971, 120359971, 130023911, 120359971, 120359971, 105762699, 95481129, 120359971, 120359971, 120359971, 120359971, 95481129, 95481129, 95481129, 95481129, 65362682, 106964169, 103936882, 155319800, 169722927],[4053577, 4053577, 4053577, 4053577, 4053577, 3258598, 3258598, 2993399, 3258598, 3258598, 3731015, 4151940, 3258598, 3258598, 3258598, 3258598, 4151940, 4151940, 4151940, 4151940, 6156871, 3689241, 3794498, 2482356, 2242506]⟩,
⟨58946,96561217822,19520396659,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 142295065, 122380763, 122380763, 107538409, 101528424, 122380763, 122380763, 122380763, 122380763, 101528424, 101528424, 101528424, 101528424, 65929531, 108382314, 105919368, 155429745, 170618047],[3863622, 3863622, 3863622, 3863622, 3863622, 3202019, 3202019, 2723930, 3202019, 3202019, 3669275, 3896308, 3202019, 3202019, 3202019, 3202019, 3896308, 3896308, 3896308, 3896308, 6103071, 3639933, 3725568, 2480525, 2228339]⟩,
⟨51784,89519080514,15911801870,0,61995776,0,61995776,[84977376, 84977376, 84977376, 84977376, 84977376, 114590027, 114590027, 133599626, 114590027, 114590027, 100692535, 95481129, 114590027, 114590027, 114590027, 114590027, 95481129, 95481129, 95481129, 95481129, 63744164, 103936882, 104514562, 155005874, 170267230],[4693849, 4693849, 4693849, 4693849, 4693849, 3424096, 3424096, 2914878, 3424096, 3424096, 3931643, 4151940, 3424096, 3424096, 3424096, 3424096, 4151940, 4151940, 4151940, 4151940, 6323029, 3794498, 3774412, 2487584, 2233442]⟩,
⟨46746,89519080514,13232027496,0,61995776,0,61995776,[126458483, 126458483, 126458483, 126458483, 126458483, 119115948, 119115948, 130023911, 119115948, 119115948, 117084230, 95481128, 133244090, 133244090, 133244090, 133244090, 95481128, 95481128, 95481128, 95481128, 68976784, 103936882, 103936882, 156020787, 169722927],[3087849, 3087849, 3087849, 3087849, 3087849, 3293428, 3293428, 2993399, 3293428, 3293428, 3350313, 4151940, 2922685, 2922685, 2922685, 2922685, 4151940, 4151940, 4151940, 4151940, 5826484, 3794498, 3794498, 2470683, 2242506]⟩,
⟨49416,89519080514,15110927439,0,61995776,0,61995776,[102380079, 102380079, 102380079, 102380079, 102380079, 119115948, 119115948, 130023911, 119115948, 119115948, 107569395, 95481128, 122416026, 122416026, 122416026, 122416026, 95481128, 95481128, 95481128, 95481128, 65939422, 103936882, 103936882, 155431663, 169722927],[3860307, 3860307, 3860307, 3860307, 3860307, 3293428, 3293428, 2993399, 3293428, 3293428, 3668198, 4151940, 3201031, 3201031, 3201031, 3201031, 4151940, 4151940, 4151940, 4151940, 6102173, 3794498, 3794498, 2480493, 2242506]⟩,
⟨48940,90421509606,15394306768,0,61995776,0,61995776,[78366912, 78366912, 78366912, 78366912, 78366912, 111617301, 111617301, 130023911, 111617301, 111617301, 98080341, 95481128, 111617301, 111617301, 111617301, 111617301, 95481128, 95481128, 95481128, 95481128, 62910290, 105661922, 103936882, 154844137, 169722927],[5106755, 5106755, 5106755, 5106755, 5106755, 3527455, 3527455, 2993399, 3527455, 3527455, 4042066, 4151940, 3527455, 3527455, 3527455, 3527455, 4151940, 4151940, 4151940, 4151940, 6408635, 3734519, 3794498, 2490277, 2242506]⟩,
⟨54848,90577209619,17837422926,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 107859302, 95481128, 122745945, 122745945, 122745945, 122745945, 95481128, 95481128, 95481128, 95481128, 66031967, 105959550, 103936882, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3258598, 3258598, 2993399, 3258598, 3258598, 3658118, 4151940, 3191794, 3191794, 3191794, 3191794, 4151940, 4151940, 4151940, 4151940, 6093773, 3724171, 3794498, 2480194, 2242506]⟩,
⟨50132,89519080514,15313753436,0,61995776,0,61995776,[82758200, 82758200, 82758200, 82758200, 82758200, 113592063, 113592063, 151356945, 113592063, 113592063, 99815604, 95481128, 113592063, 113592063, 113592063, 113592063, 95481128, 95481128, 95481128, 95481128, 63464227, 103936882, 107383374, 154951578, 170222292],[4825831, 4825831, 4825831, 4825831, 4825831, 3458794, 3458794, 2548348, 3458794, 3458794, 3968712, 4151940, 3458794, 3458794, 3458794, 3458794, 4151940, 4151940, 4151940, 4151940, 6351767, 3794498, 3674666, 2488488, 2234190]⟩,
⟨45067,89519080514,14715101231,0,61995776,0,61995776,[92614411, 92614411, 92614411, 92614411, 92614411, 118024404, 118024404, 130023911, 118024404, 118024404, 103710389, 95481128, 118024404, 118024404, 118024404, 118024404, 95481128, 95481128, 95481128, 95481128, 64707535, 103936882, 103936882, 155192728, 169722927],[4290280, 4290280, 4290280, 4290280, 4290280, 3323990, 3323990, 2993399, 3323990, 3323990, 3804072, 4151940, 3323990, 3323990, 3323990, 3323990, 4151940, 4151940, 4151940, 4151940, 6224129, 3794498, 3794498, 2484472, 2242506]⟩]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 101736756500507591 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 ![5000000000000,1490000000000,0,0] 101736756500507591 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 101736756500507591 ≤ 104083019789907431 := by decide +kernel
end p_27_27_11_0_0_v

namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1384814343924,33624495338,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![232359282564,3571936681,0,492149464],
![0,60849837130,10478197713,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2048193031165,262202801321,0,1728412815],
![4092688924308,138165220181,66850788420,0],
![0,0,0,164681320],
![40782397446694,901709411838,28269678360,0],
![16133335159506,0,23162922938,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749892790925,89973901963,17813677469,588977785]
  | some i => match i.val with
    | 1 => ![440467767738,125565171267,17843684407,407247638]
    | 3 => ![440467767738,125565171267,17843684407,407247638]
    | 4 => ![440467767738,125565171267,17843684407,407247638]
    | 5 => ![757044017985,89973901963,17813677469,588977785]
    | 7 => ![958535811839,91731425081,19254775941,538860985]
    | 9 => ![783110027085,91719107214,17837919685,588977785]
    | 10 => ![828644211839,96530411247,19528433398,530282617]
    | 12 => ![679181811839,89973901963,19467793049,652247489]
    | 13 => ![1042990471785,89973901963,17813677469,588977785]
    | 15 => ![844091279085,89973901963,17813677469,588977785]
    | 16 => ![661206451765,90030978662,17813677469,670329023]
    | 17 => ![835221519565,90577989622,17838449130,588977785]
    | 18 => ![661206611839,90030978662,20836464201,670329023]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3833694, 3833694, 2993399, 3833694, 3833694, 3882616, 4257980, 3383192, 3383192, 3383192, 3383192, 4257980, 4257980, 4257980, 4257980, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3833694, 3833694, 2993399, 3833694, 3833694, 3882616, 4257980, 3383192, 3383192, 3383192, 3383192, 4257980, 4257980, 4257980, 4257980, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3833694, 3833694, 2993399, 3833694, 3833694, 3882616, 4257980, 3383192, 3383192, 3383192, 3383192, 4257980, 4257980, 4257980, 4257980, 6254566, 3395679, 3507332, 2603537, 2356776]⟩,
⟨53888,89876297514,17432848412,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912827, 130023911, 118912827, 118912827, 115826770, 101767890, 131813076, 131813076, 131813076, 131813076, 101767891, 101767890, 101767890, 101767890, 68872021, 115463910, 112196064, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2993399, 3299115, 3299115, 3385520, 3886185, 2954110, 2954110, 2954110, 2954110, 3886185, 3886185, 3886185, 3886185, 5835993, 3395679, 3507332, 2589129, 2356776]⟩,
⟨49888,91635174688,14844874545,0,61995776,0,61995776,[118337663, 118337663, 118337663, 118337663, 118337663, 130099346, 130099346, 140545279, 130099346, 130099346, 125656586, 106952881, 142999595, 142999595, 142999595, 142999595, 106952881, 106952881, 106952881, 106952881, 72009932, 117213216, 113895860, 149516668, 164080809],[3315219, 3315219, 3315219, 3315219, 3315219, 2991742, 2991742, 2762355, 2991742, 2991742, 3110301, 3689634, 2708459, 2708459, 2708459, 2708459, 3689634, 3689634, 3689634, 3689634, 5575185, 3346702, 3448232, 2578994, 2336462]⟩,
⟨53272,91718327211,17836886983,0,61995776,0,61995776,[96680180, 96680180, 96680180, 96680180, 96680180, 120359971, 120359971, 130023911, 120359971, 120359971, 117098404, 101767890, 133260220, 133260220, 133260220, 133260220, 101767890, 101767890, 101767890, 101767890, 69277957, 115463910, 112196064, 148986778, 162860960],[4101253, 4101253, 4101253, 4101253, 4101253, 3258598, 3258598, 2993399, 3258598, 3258598, 3349916, 3886185, 2922331, 2922331, 2922331, 2922331, 3886185, 3886185, 3886185, 3886185, 5799148, 3395679, 3507332, 2587818, 2356776]⟩,
⟨58946,96529631244,19527387042,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122887954, 122887954, 142346089, 122887954, 122887954, 119319793, 107840331, 135788203, 135788203, 135788203, 135788203, 107840331, 107840331, 107840331, 107840331, 69987077, 117512622, 114186793, 149124318, 163756080],[3863622, 3863622, 3863622, 3863622, 3863622, 3187818, 3187818, 2722810, 3187818, 3187818, 3287721, 3658778, 2866818, 2866818, 2866818, 2866818, 3658778, 3658778, 3658778, 3658778, 5736211, 3338319, 3438116, 2585527, 2341870]⟩,
⟨51784,89876297514,15832099148,0,61995776,0,61995776,[83849534, 83849534, 83849534, 83849534, 83849534, 114590027, 114590027, 142100291, 114590027, 114590027, 112028240, 101767890, 127490276, 127490276, 127490276, 127490276, 101767891, 101767891, 101767891, 101767891, 67659439, 115463910, 114147083, 148672852, 163382424],[4760926, 4760926, 4760926, 4760926, 4760926, 3424096, 3424096, 2728207, 3424096, 3424096, 3513167, 3886185, 3058961, 3058961, 3058961, 3058961, 3886185, 3886185, 3886185, 3886185, 5946054, 3395679, 3439497, 2593045, 2348092]⟩,
⟨46746,89876297514,13155014998,0,61995776,0,61995776,[128764178, 128764178, 128764178, 128764178, 128764178, 119115948, 119115948, 130023911, 119115948, 119115948, 129776733, 101767890, 147688401, 147688401, 147688401, 147688401, 101767890, 101767890, 101767890, 101767890, 73325181, 115463910, 112196064, 149771773, 162860960],[3023293, 3023293, 3023293, 3023293, 3023293, 3293428, 3293428, 2993399, 3293428, 3293428, 2998827, 3886185, 2609439, 2609439, 2609439, 2609439, 3886185, 3886185, 3886185, 3886185, 5470487, 3395679, 3507332, 2574745, 2356776]⟩,
⟨49416,89876297514,15033983218,0,61995776,0,61995776,[104208733, 104208733, 104208733, 104208733, 104208733, 119115948, 119115948, 130023911, 119115948, 119115948, 120073391, 101767890, 136645812, 136645812, 136645812, 136645812, 101767890, 101767890, 101767890, 101767890, 70227643, 115463910, 112196064, 149170978, 162860960],[3785046, 3785046, 3785046, 3785046, 3785046, 3293428, 3293428, 2993399, 3293428, 3293428, 3266621, 3886185, 2847985, 2847985, 2847985, 2847985, 3886185, 3886185, 3886185, 3886185, 5717061, 3395679, 3507332, 2584750, 2356776]⟩,
⟨48940,89876297514,15507716890,0,61995776,0,61995776,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 130023911, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 112196064, 148618556, 162860960],[4892908, 4892908, 4892908, 4892908, 4892908, 3458794, 3458794, 2993399, 3458794, 3458794, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5971463, 3395679, 3507332, 2593949, 2356776]⟩,
⟨54848,90577209619,17837422926,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 119640685, 101767890, 136153385, 136153385, 136153385, 136153385, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3258598, 3258598, 2993399, 3258598, 3258598, 3278736, 3886185, 2858798, 2858798, 2858798, 2858798, 3886185, 3886185, 3886185, 3886185, 5728057, 3395679, 3507332, 2585196, 2356776]⟩,
⟨50132,89876297514,15235841404,0,61995776,0,61995776,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 152090592, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 115761082, 148618556, 163337486],[4892908, 4892908, 4892908, 4892908, 4892908, 3458794, 3458794, 2536131, 3458794, 3458794, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5971463, 3395679, 3387359, 2593949, 2348840]⟩,
⟨45067,89876297514,14646932911,0,61995776,0,61995776,[92579285, 92579285, 92579285, 92579285, 92579285, 118515798, 118515798, 130023911, 118515798, 118515798, 115477893, 101767890, 131416047, 131416047, 131416047, 131416047, 101767890, 101767890, 101767890, 101767890, 68760651, 115463910, 112196064, 148886442, 162860960],[4292054, 4292054, 4292054, 4292054, 4292054, 3310231, 3310231, 2993399, 3310231, 3310231, 3395288, 3886185, 2962828, 2962828, 2962828, 2962828, 3886185, 3886185, 3886185, 3886185, 5846101, 3395679, 3507332, 2589488, 2356776]⟩]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 101817681616317670 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 ![5000000000000,1490000000000,0,0] 101817681616317670 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 101817681616317670 ≤ 104163944905717510 := by decide +kernel
end p_27_27_19_0_0_v

namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,33624495338,0,0],
![1384814343924,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![232359282564,3571936681,0,0],
![0,60849837130,10478197713,492149464],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2048193031165,400368021502,0,572771310],
![4092688924308,0,66850788420,1155641505],
![0,0,0,164681320],
![42869872125291,700139854914,33465350247,0],
![16790647291951,201569556925,24143021375,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749892774948,89973901963,17813677445,588977785]
  | some i => match i.val with
    | 1 => ![440467756696,125565171267,17843684407,407247638]
    | 3 => ![440467756696,125565171267,17843684407,407247638]
    | 4 => ![440467756696,125565171267,17843684407,407247638]
    | 5 => ![757044002008,89973901963,17813677445,588977785]
    | 7 => ![958535800797,91731425081,19254775941,538860985]
    | 9 => ![783110011108,91719107214,17837919685,588977785]
    | 10 => ![828644200797,96530411247,19528433398,530282617]
    | 12 => ![679181800797,90072210015,19467809183,652247489]
    | 13 => ![1042990455808,89973901963,17813677445,588977785]
    | 15 => ![844091263108,89973901963,17813677445,588977785]
    | 16 => ![661206435788,90208600255,17813677445,670329023]
    | 17 => ![835221503588,90577989622,17838449130,588977785]
    | 18 => ![661206600797,90208600255,20836480335,670329023]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411047, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3833694, 3833694, 2993399, 3833694, 3833694, 3882616, 4257980, 3383192, 3383192, 3383192, 3383192, 4257980, 4257980, 4257980, 4257980, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3833694, 3833694, 2993399, 3833694, 3833694, 3882616, 4257980, 3383192, 3383192, 3383192, 3383192, 4257980, 4257980, 4257980, 4257980, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,125564391264,17842608695,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411047, 115463910, 112196064, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 3833694, 3833694, 2993399, 3833694, 3833694, 3882616, 4257980, 3383192, 3383192, 3383192, 3383192, 4257980, 4257980, 4257980, 4257980, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,89876297514,17432848412,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912827, 130023911, 118912827, 118912827, 115826770, 101767890, 131813076, 131813076, 131813076, 131813076, 101767891, 101767891, 101767891, 101767891, 68872021, 115463910, 112196064, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3299115, 3299115, 2993399, 3299115, 3299115, 3385520, 3886185, 2954110, 2954110, 2954110, 2954110, 3886185, 3886185, 3886185, 3886185, 5835993, 3395679, 3507332, 2484127, 2242506]⟩,
⟨49888,91635174688,14844874545,0,61995776,0,61995776,[118337663, 118337663, 118337663, 118337663, 118337663, 130099346, 130099346, 140545279, 130099346, 130099346, 125656586, 106952881, 142999595, 142999595, 142999595, 142999595, 106952881, 106952881, 106952881, 106952881, 72009932, 117213216, 113895860, 155822096, 170942776],[3315219, 3315219, 3315219, 3315219, 3315219, 2991742, 2991742, 2762355, 2991742, 2991742, 3110301, 3689634, 2708459, 2708459, 2708459, 2708459, 3689634, 3689634, 3689634, 3689634, 5575185, 3346702, 3448232, 2473992, 2224417]⟩,
⟨53272,91718327211,17836886983,0,61995776,0,61995776,[96680180, 96680180, 96680180, 96680180, 96680180, 120359971, 120359971, 130023911, 120359971, 120359971, 117098404, 101767890, 133260220, 133260220, 133260220, 133260220, 101767890, 101767890, 101767890, 101767890, 69277957, 115463910, 112196064, 155292205, 169722927],[4101253, 4101253, 4101253, 4101253, 4101253, 3258598, 3258598, 2993399, 3258598, 3258598, 3349916, 3886185, 2922331, 2922331, 2922331, 2922331, 3886185, 3886185, 3886185, 3886185, 5799148, 3395679, 3507332, 2482816, 2242506]⟩,
⟨58946,96529631244,19527387042,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 122887954, 122887954, 142346089, 122887954, 122887954, 119319793, 107840331, 135788203, 135788203, 135788203, 135788203, 107840331, 107840331, 107840331, 107840331, 69987077, 117512622, 114186793, 155429745, 170618047],[3863622, 3863622, 3863622, 3863622, 3863622, 3187818, 3187818, 2722810, 3187818, 3187818, 3287721, 3658778, 2866818, 2866818, 2866818, 2866818, 3658778, 3658778, 3658778, 3658778, 5736211, 3338319, 3438116, 2480525, 2228339]⟩,
⟨51784,89876297514,15832099148,0,61995776,0,61995776,[83849534, 83849534, 83849534, 83849534, 83849534, 114590027, 114590027, 142100291, 114590027, 114590027, 112028240, 101767890, 127490276, 127490276, 127490276, 127490276, 101767891, 101767891, 101767891, 101767891, 67659439, 115463910, 114147083, 154978279, 170244391],[4760926, 4760926, 4760926, 4760926, 4760926, 3424096, 3424096, 2728207, 3424096, 3424096, 3513167, 3886185, 3058961, 3058961, 3058961, 3058961, 3886185, 3886185, 3886185, 3886185, 5946054, 3395679, 3439497, 2488043, 2233822]⟩,
⟨46746,89876297514,13155014998,0,61995776,0,61995776,[128764178, 128764178, 128764178, 128764178, 128764178, 119115948, 119115948, 130023911, 119115948, 119115948, 129776733, 101767890, 147688401, 147688401, 147688401, 147688401, 101767890, 101767890, 101767890, 101767890, 73325181, 115463910, 112196064, 156077200, 169722927],[3023293, 3023293, 3023293, 3023293, 3023293, 3293428, 3293428, 2993399, 3293428, 3293428, 2998827, 3886185, 2609439, 2609439, 2609439, 2609439, 3886185, 3886185, 3886185, 3886185, 5470487, 3395679, 3507332, 2469743, 2242506]⟩,
⟨49416,89876297514,15033983218,0,61995776,0,61995776,[104208733, 104208733, 104208733, 104208733, 104208733, 119115948, 119115948, 130023911, 119115948, 119115948, 120073391, 101767890, 136645812, 136645812, 136645812, 136645812, 101767891, 101767890, 101767890, 101767890, 70227643, 115463910, 112196064, 155476405, 169722927],[3785046, 3785046, 3785046, 3785046, 3785046, 3293428, 3293428, 2993399, 3293428, 3293428, 3266621, 3886185, 2847985, 2847985, 2847985, 2847985, 3886185, 3886185, 3886185, 3886185, 5717061, 3395679, 3507332, 2479748, 2242506]⟩,
⟨48940,89876297514,15507716890,0,61995776,0,61995776,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 130023911, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 112196064, 154923983, 169722927],[4892908, 4892908, 4892908, 4892908, 4892908, 3458794, 3458794, 2993399, 3458794, 3458794, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5971463, 3395679, 3507332, 2488947, 2242506]⟩,
⟨54848,90577209619,17837422926,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 119640685, 101767890, 136153385, 136153385, 136153385, 136153385, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3258598, 3258598, 2993399, 3258598, 3258598, 3278736, 3886185, 2858798, 2858798, 2858798, 2858798, 3886185, 3886185, 3886185, 3886185, 5728057, 3395679, 3507332, 2480194, 2242506]⟩,
⟨50132,89876297514,15235841404,0,61995776,0,61995776,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 152090592, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67379502, 115463910, 115761082, 154923983, 170199453],[4892908, 4892908, 4892908, 4892908, 4892908, 3458794, 3458794, 2536131, 3458794, 3458794, 3543657, 3886185, 3086902, 3086902, 3086902, 3086902, 3886185, 3886185, 3886185, 3886185, 5971463, 3395679, 3387359, 2488947, 2234571]⟩,
⟨45067,89876297514,14646932911,0,61995776,0,61995776,[92579285, 92579285, 92579285, 92579285, 92579285, 118515798, 118515798, 130023911, 118515798, 118515798, 115477893, 101767890, 131416047, 131416047, 131416047, 131416047, 101767890, 101767890, 101767890, 101767890, 68760651, 115463910, 112196064, 155191869, 169722927],[4292054, 4292054, 4292054, 4292054, 4292054, 3310231, 3310231, 2993399, 3310231, 3310231, 3395288, 3886185, 2962828, 2962828, 2962828, 2962828, 3886185, 3886185, 3886185, 3886185, 5846101, 3395679, 3507332, 2484486, 2242506]⟩]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 103867057728861287 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 ![5000000000000,1490000000000,0,0] 103867057728861287 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 103867057728861287 ≤ 106213321018261127 := by decide +kernel
end p_27_27_3_0_0_v

namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1256887646732,31828599925,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![643698555428,3992788550,11526288928,0],
![0,78339319973,0,488000966],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1727441448377,426347743531,0,527862141],
![6100235842148,0,75019464092,1006347277],
![0,0,0,127863260],
![42432093660913,641896305446,53074464400,0],
![17337171977006,215772768079,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1128983669396,113046568489,19631197935,498859180]
  | some i => match i.val with
    | 1 => ![440467522995,123556834866,18296929967,407869623]
    | 3 => ![440467522995,123556834866,18296929967,407869623]
    | 4 => ![440467522995,123556834866,18296929967,407869623]
    | 5 => ![1071753231742,91923699913,18266922480,536308556]
    | 7 => ![1138480469396,93135450773,19672478890,496946940]
    | 9 => ![1001534081502,92142358335,18328924380,564066480]
    | 10 => ![1172989269396,92889543481,20356135065,478559756]
    | 12 => ![1001534081502,92142358335,21319389434,564066480]
    | 13 => ![1376060935262,91923702913,18266922480,536308556]
    | 15 => ![1108680326262,91923699913,18266922480,536308556]
    | 16 => ![1080944119462,92187845947,18573378780,527728492]
    | 17 => ![1197915231842,91923699913,18266922480,536308556]
    | 18 => ![1214330869396,93279506795,22116389866,461046808]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199363, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 3111350, 4168624, 2709395, 2709395, 2709395, 2709395, 4168624, 4168624, 4168624, 4168624, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 3111350, 4168624, 2709395, 2709395, 2709395, 2709395, 4168624, 4168624, 4168624, 4168624, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3680354, 3680354, 2920749, 3680354, 3680354, 3111350, 4168624, 2709395, 2709395, 2709395, 2709395, 4168624, 4168624, 4168624, 4168624, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422441, 133332273, 123422441, 123422441, 145006297, 107168382, 165019935, 165019935, 165019935, 165019935, 107168382, 107168382, 107168382, 107168382, 73191624, 127199362, 123599381, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3172853, 3172853, 2920749, 3172853, 3172853, 2664393, 3682141, 2320823, 2320823, 2320823, 2320823, 3682141, 3682141, 3682141, 3682141, 5481119, 3067106, 3167899, 2391214, 2170225]⟩,
⟨49888,93035825300,14541426198,0,61995776,0,61995776,[109469221, 109469221, 109469221, 109469221, 109469221, 132921592, 132921592, 143594128, 132921592, 132921592, 148261592, 112225484, 168724523, 168724523, 168724523, 168724523, 112225484, 112225484, 112225484, 112225484, 74230791, 128905521, 125257251, 160994494, 176590023],[3602142, 3602142, 3602142, 3602142, 3602142, 2929767, 2929767, 2695403, 2929767, 2929767, 2599894, 3506309, 2259132, 2259132, 2259132, 2259132, 3506309, 3506309, 3506309, 3506309, 5398397, 3019336, 3121482, 2387857, 2156211]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841372, 133784840, 123841372, 123841372, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127219919, 123672496, 160580834, 175498601],[4117269, 4117269, 4117269, 4117269, 4117269, 3161124, 3161124, 2910811, 3161124, 3161124, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5568169, 3066530, 3165852, 2394746, 2169393]⟩,
⟨58946,92789598085,20355088709,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 134479718, 134479718, 148387707, 134479718, 134479718, 149945107, 113499808, 170640395, 170640395, 170640395, 170640395, 113499808, 113499808, 113499808, 113499808, 74768209, 128559287, 126031685, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 2895551, 2895551, 2597794, 2895551, 2895551, 2571859, 3462002, 2228069, 2228069, 2228069, 2228069, 3462002, 3462002, 3462002, 3462002, 5355686, 3029030, 3099799, 2386122, 2155169]⟩,
⟨51784,91822474499,15397865604,0,61995776,0,61995776,[96301307, 96301307, 96301307, 96301307, 96301307, 123422442, 123422442, 155615372, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199362, 127199363, 160580834, 176247657],[4117269, 4117269, 4117269, 4117269, 4117269, 3172853, 3172853, 2477434, 3172853, 3172853, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5568169, 3067106, 3067106, 2394746, 2160346]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 159852009, 107168383, 170456466, 181914640, 181914640, 181914640, 107168383, 107168383, 107168383, 107168383, 77930729, 127199363, 123599381, 161712130, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2406883, 3682141, 2230291, 2091902, 2091902, 2091902, 3682141, 3682141, 3682141, 3682141, 5136927, 3067106, 3167899, 2375907, 2170225]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 146807789, 107168383, 167070068, 167070068, 167070068, 167070068, 107168383, 107168383, 107168383, 107168383, 73766703, 127199362, 123599381, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3172853, 3172853, 2920749, 3172853, 3172853, 2624833, 3682141, 2286683, 2286683, 2286683, 2286683, 3682141, 3682141, 3682141, 3682141, 5435340, 3067106, 3167899, 2389356, 2170225]⟩,
⟨48940,92086964086,15047873888,0,61995776,0,61995776,[103936882, 103936882, 103936882, 103936882, 103936882, 125493093, 125493093, 135569180, 125493093, 125493093, 145454668, 108270744, 165530190, 165530190, 165530190, 165530190, 108270744, 108270744, 108270744, 108270744, 73334754, 127571276, 123960768, 160820700, 175770217],[3794498, 3794498, 3794498, 3794498, 3794498, 3114878, 3114878, 2871627, 3114878, 3114878, 2654547, 3643813, 2312326, 2312326, 2312326, 2312326, 3643813, 3643813, 3643813, 3643813, 5469725, 3056693, 3157781, 2390752, 2166113]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 151161141, 107168382, 170456466, 172024265, 172024265, 170456466, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2551609, 3682141, 2230291, 2211355, 2211355, 2230291, 3682141, 3682141, 3682141, 3682141, 5328834, 3067106, 3167899, 2384868, 2170225]⟩,
⟨50132,93180071327,14515260549,0,61995776,0,61995776,[116762535, 116762535, 116762535, 116762535, 116762535, 137198424, 137198424, 161432899, 137198424, 137198424, 151961975, 115026461, 172935630, 172935630, 172935630, 172935630, 115026461, 115026461, 115026461, 115026461, 75412042, 129108353, 128139222, 161223608, 176779649],[3359320, 3359320, 3359320, 3359320, 3359320, 2835850, 2835850, 2380557, 2835850, 2835850, 2538273, 3408921, 2200348, 2200348, 2200348, 2200348, 3408921, 3408921, 3408921, 3408921, 5311150, 3013657, 3040791, 2384042, 2153921]⟩,
⟨57995,113045788486,19630110666,0,61995776,0,61995776,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 147798282, 111874785, 168197268, 168197268, 168197268, 168197268, 111874785, 111874785, 111874785, 111874785, 74082892, 128822624, 125176701, 160965808, 176566281],[3633892, 3633892, 3633892, 3633892, 3633892, 2939902, 2939902, 2706352, 2939902, 2939902, 2607609, 3518503, 2267912, 2267912, 2267912, 2267912, 3518503, 3518503, 3518503, 3518503, 5410171, 3021657, 3123737, 2388335, 2156498]⟩]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 113656060863207418 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 ![5000000000000,1490000000000,0,0] 113656060863207418 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 113656060863207418 ≤ 116102755892465092 := by decide +kernel
end p_27_2_0_0_0_v

namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1222873254812,31828599925,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![671488992096,3947609782,11526288928,490094213],
![0,78384498741,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1733665403629,222538056968,0,526878660],
![6100235842148,203809686564,75019464092,1135194017],
![0,0,0,0],
![42432093660913,857669073525,53074464400,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733769022,94538693319,18697741226,537226399]
  | some i => match i.val with
    | 1 => ![440467522995,123556834866,18296929967,407869623]
    | 3 => ![440467522995,123556834866,18296929967,407869623]
    | 4 => ![440467522995,123556834866,18296929967,407869623]
    | 5 => ![1071753231742,91923702912,18266922480,534215310]
    | 7 => ![1143590934322,93125563188,19661047538,495173390]
    | 9 => ![1007758009502,91966481628,18328924380,560600654]
    | 10 => ![1172989269396,93227021188,20281341764,478560222]
    | 12 => ![1007758069396,91966481628,21319389434,560600654]
    | 13 => ![1376060935262,91923702912,18266922480,534215310]
    | 15 => ![1108680326262,91923699912,18266922480,534215310]
    | 16 => ![1080944119462,92187845946,18573378780,525635246]
    | 17 => ![1197915231842,91923699912,18266922480,534215310]
    | 18 => ![1232252869396,92579651174,21919212058,454161029]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002779, 127199363, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 3119851, 4178339, 2716983, 2716983, 2716983, 2716983, 4178339, 4178339, 4178339, 4178339, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002778, 127199363, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 3119851, 4178339, 2716983, 2716983, 2716983, 2716983, 4178339, 4178339, 4178339, 4178339, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 3119851, 4178339, 2716983, 2716983, 2716983, 2716983, 4178339, 4178339, 4178339, 4178339, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 144702660, 107168383, 164674390, 164674390, 164674390, 164674390, 107168382, 107168383, 107168383, 107168383, 73191624, 127199363, 123599381, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3172853, 3172853, 2920749, 3172853, 3172853, 2671061, 3682141, 2326578, 2326578, 2326578, 2326578, 3682141, 3682141, 3682141, 3682141, 5481119, 3067106, 3167899, 2391214, 2170225]⟩,
⟨49888,93025959386,14543563630,0,61995776,0,61995776,[109960608, 109960608, 109960608, 109960608, 109960608, 131382611, 131382611, 143510688, 131382611, 131382611, 148207268, 112184364, 168662701, 168662701, 168662701, 168662701, 112184364, 112184364, 112184364, 112184364, 74310378, 128891648, 125243771, 161009931, 176602799],[3585057, 3585057, 3585057, 3585057, 3585057, 2963562, 2963562, 2697236, 2963562, 2963562, 2600798, 3507739, 2260162, 2260162, 2260162, 2260162, 3507739, 3507739, 3507739, 3507739, 5392062, 3019724, 3121859, 2387600, 2156057]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841373, 133784840, 123841372, 123841372, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72194998, 127219919, 123672496, 160599634, 175498601],[4091971, 4091971, 4091971, 4091971, 4091971, 3161124, 3161124, 2910811, 3161124, 3161124, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5560453, 3066530, 3165852, 2394433, 2169393]⟩,
⟨58946,93127557326,20280295408,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 147841771, 133014760, 133014760, 149641470, 113269972, 170294850, 170294850, 170294850, 170294850, 113269972, 113269972, 113269972, 113269972, 74768209, 129034510, 125943486, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 2927721, 2927721, 2606885, 2927721, 2927721, 2576915, 3469993, 2232982, 2232982, 2232982, 2232982, 3469993, 3469993, 3469993, 3469993, 5355686, 3015724, 3102268, 2386122, 2155169]⟩,
⟨51784,91822474499,15397865604,0,61995776,0,61995776,[96899764, 96899764, 96899764, 96899764, 96899764, 123422442, 123422442, 155615372, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72194998, 127199363, 127199363, 160599634, 176263217],[4091971, 4091971, 4091971, 4091971, 4091971, 3172853, 3172853, 2477434, 3172853, 3172853, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5560453, 3067106, 3067106, 2394433, 2160158]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 159548372, 107168383, 181569095, 181569095, 181569095, 181569095, 107168382, 107168383, 107168383, 107168383, 77930729, 127199363, 123599381, 161712130, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2411939, 3682141, 2096075, 2096075, 2096075, 2096075, 3682141, 3682141, 3682141, 3682141, 5136927, 3067106, 3167899, 2375907, 2170225]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 146504152, 107168382, 166724523, 166724523, 166724523, 166724523, 107168382, 107168382, 107168382, 107168382, 73766703, 127199362, 123599381, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3172853, 3172853, 2920749, 3172853, 3172853, 2631501, 3682141, 2292437, 2292437, 2292437, 2292437, 3682141, 3682141, 3682141, 3682141, 5435340, 3067106, 3167899, 2389356, 2170225]⟩,
⟨48940,92086964086,15047873888,0,61995776,0,61995776,[103936882, 103936882, 103936882, 103936882, 103936882, 125493093, 125493093, 135569180, 125493093, 125493093, 145151030, 108270744, 165184645, 165184645, 165184645, 165184645, 108270744, 108270744, 108270744, 108270744, 73334754, 127571276, 123960768, 160820700, 175770217],[3794498, 3794498, 3794498, 3794498, 3794498, 3114878, 3114878, 2871627, 3114878, 3114878, 2661215, 3643813, 2318080, 2318080, 2318080, 2318080, 3643813, 3643813, 3643813, 3643813, 5469725, 3056693, 3157781, 2390752, 2166113]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 150857503, 107168382, 170456466, 171678720, 171678720, 171678720, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2556665, 3682141, 2230291, 2215529, 2215529, 2215529, 3682141, 3682141, 3682141, 3682141, 5328834, 3067106, 3167899, 2384868, 2170225]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 132319170, 132319170, 159993644, 132319170, 132319170, 152532661, 115458438, 170456466, 173585082, 173585082, 173585082, 115458438, 115458438, 115458438, 115458438, 75691147, 128122946, 127906701, 161277743, 176824454],[3311072, 3311072, 3311072, 3311072, 3311072, 2942996, 2942996, 2404524, 2942996, 2942996, 2528769, 3395833, 2230291, 2192504, 2192504, 2192504, 3395833, 3395833, 3395833, 3395833, 5291844, 3041247, 3047301, 2383141, 2153380]⟩,
⟨51867,94537913316,18696687661,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 143628426, 108632071, 163451892, 163451892, 163451892, 163451892, 108632071, 108632071, 108632071, 108632071, 72848703, 127693180, 124079222, 160726426, 175881827],[3921356, 3921356, 3921356, 3921356, 3921356, 3095876, 3095876, 2855527, 3095876, 3095876, 2694650, 3631249, 2346935, 2346935, 2346935, 2346935, 3631249, 3631249, 3631249, 3631249, 5508416, 3053280, 3154465, 2392322, 2164765]⟩]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 111235539596356342 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 ![5000000000000,1490000000000,0,0] 111235539596356342 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 111235539596356342 ≤ 113610403894772652 := by decide +kernel
end p_27_3_0_0_0_v

namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746400,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,31828599925,103284411,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![769548488276,82332108523,11526288928,494265187],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,426347743531,75019464092,1554360814],
![6100235842148,0,0,0],
![0,0,0,107711863],
![42432093660913,641689861398,53074464400,0],
![17337171977006,215979212127,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1064199435721,91923699913,18163638069,530044336]
  | some i => match i.val with
    | 1 => ![440467522995,124014489300,18193645557,407869623]
    | 3 => ![440467522995,124014489300,18193645557,407869623]
    | 4 => ![440467522995,124014489300,18193645557,407869623]
    | 5 => ![1106728727561,91923702913,18163638069,530044336]
    | 7 => ![1211690869395,92853007561,20041318895,477464096]
    | 9 => ![1126814137761,91938264481,18225639969,528308480]
    | 10 => ![1172989269395,94268448581,20029025289,478562256]
    | 12 => ![1028754869395,92142247243,20028296159,548908663]
    | 13 => ![1376184420641,91923702913,18163638069,530044336]
    | 15 => ![1108680326261,91923702913,18163638069,530044336]
    | 16 => ![1116791958381,91923702913,18163638069,530044336]
    | 17 => ![1197915231841,91923699913,18163638069,530044336]
    | 18 => ![1232252869395,92579651175,21850540463,457365351]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124013709297,18192569845,135946600,2863339,100334165,3946792,[64841801, 64841801, 64841801, 64841801, 64841801, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199363, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2920749, 4014962, 4014962, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,124013709297,18192569845,135946601,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2920749, 4014962, 4014962, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,124013709297,18192569845,135946601,2863339,100334165,3946792,[64841801, 64841801, 64841801, 64841801, 64841801, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199362, 123599381, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2920749, 4014962, 4014962, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133332273, 122726252, 122726252, 145384611, 107168382, 165450463, 165450463, 165450463, 165450463, 107168383, 107168383, 107168383, 107168383, 73736308, 127199363, 123599381, 160898585, 175429710],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192346, 2920749, 3192346, 3192346, 2656085, 3682141, 2313654, 2313654, 2313654, 2313654, 3682141, 3682141, 3682141, 3682141, 5437760, 3067106, 3167899, 2389455, 2170225]⟩,
⟨49888,92753020118,14602695414,0,61995776,0,61995776,[116508670, 116508670, 116508670, 116508670, 116508670, 128553593, 128553593, 147040293, 128553593, 128553593, 150505210, 113923774, 170456466, 171277804, 171277804, 171277804, 113923774, 113923774, 113923774, 113923774, 75370925, 128507853, 125814002, 161215633, 176773049],[3366428, 3366428, 3366428, 3366428, 3366428, 3029189, 3029189, 2620232, 3029189, 3029189, 2562532, 3447261, 2230291, 2220371, 2220371, 2220371, 3447261, 3447261, 3447261, 3447261, 5313995, 3030470, 3105894, 2384175, 2154001]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 133784840, 123841373, 123841373, 146364489, 107391411, 166565583, 166565583, 166565583, 166565583, 107391411, 107391411, 107391411, 107391411, 74049108, 127219919, 123672496, 160959255, 175498601],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2910811, 3161124, 3161124, 2634568, 3674386, 2295084, 2295084, 2295084, 2295084, 3674386, 3674386, 3674386, 3674386, 5412860, 3066530, 3165852, 2388444, 2169393]⟩,
⟨58946,94267668578,20027978933,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 146753946, 126404937, 126404937, 148617144, 112494617, 169129148, 169129148, 169129148, 169129148, 112494617, 112494617, 112494617, 112494617, 74768209, 129430879, 125767740, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2626015, 3089348, 3089348, 2593973, 3496952, 2252394, 2252394, 2252394, 2252394, 3496952, 3496952, 3496952, 3496952, 5355686, 3006421, 3107189, 2386122, 2155169]⟩,
⟨51784,91822474499,15397865604,0,61995776,0,61995776,[98918669, 98918669, 98918669, 98918669, 98918669, 118397252, 118397252, 146945236, 118397252, 118397252, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72521987, 127199363, 125798645, 160663056, 176315709],[4006628, 4006628, 4006628, 4006628, 4006628, 3313551, 3313551, 2621815, 3313551, 3313551, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5534424, 3067106, 3106323, 2393377, 2159524]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 158530072, 107168383, 170456466, 170456466, 180410249, 180410249, 107168383, 107168383, 107168383, 107168383, 77932652, 127199363, 123599381, 161712503, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2428897, 3682141, 2230291, 2230291, 2110072, 2110072, 3682141, 3682141, 3682141, 3682141, 5136794, 3067106, 3167899, 2375901, 2170225]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133332273, 122834610, 122834610, 145479827, 107168382, 165558821, 165558821, 165558821, 165558821, 107168382, 107168382, 107168383, 107168383, 73766703, 127199363, 123599381, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3189312, 3189312, 2920749, 3189312, 3189312, 2653994, 3682141, 2311849, 2311849, 2311849, 2311849, 3682141, 3682141, 3682141, 3682141, 5435340, 3067106, 3167899, 2389356, 2170225]⟩,
⟨48940,91822474499,15102890636,0,61995776,0,61995776,[107383788, 107383788, 107383788, 107383788, 107383788, 123284951, 123284951, 133332273, 123284951, 123284951, 145875550, 107168383, 166009162, 166009162, 166009162, 166009162, 107168383, 107168383, 107168383, 107168383, 73893027, 127199363, 123599381, 160928982, 175429710],[3674651, 3674651, 3674651, 3674651, 3674651, 3176703, 3176703, 2920749, 3176703, 3176703, 2645304, 3682141, 2304350, 2304350, 2304350, 2304350, 3682141, 3682141, 3682141, 3682141, 5425285, 3067106, 3167899, 2388948, 2170225]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 149833178, 107168382, 170456466, 170456466, 170513018, 170513018, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2573723, 3682141, 2230291, 2230291, 2229608, 2229608, 3682141, 3682141, 3682141, 3682141, 5328834, 3067106, 3167899, 2384868, 2170225]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 129695169, 129695169, 160246289, 129695169, 129695169, 151508336, 114683083, 172419380, 170456466, 170456466, 172419380, 114683083, 114683083, 114683083, 114683083, 75691147, 128122946, 127947518, 161277743, 176824454],[3311072, 3311072, 3311072, 3311072, 3311072, 3000618, 3000618, 2400317, 3000618, 3000618, 2545827, 3420860, 2206583, 2230291, 2230291, 2206583, 3420860, 3420860, 3420860, 3420860, 5291844, 3041247, 3046159, 2383141, 2153380]⟩,
⟨45067,91822474499,14275540691,0,61995776,0,61995776,[102326819, 102326819, 102326819, 102326819, 102326819, 120365094, 120365094, 133332273, 120365094, 120365094, 143309813, 107168382, 163089305, 163089305, 163089305, 163089305, 107168382, 107168382, 107168382, 107168382, 73073983, 127199362, 123599381, 160770121, 175429710],[3862558, 3862558, 3862558, 3862558, 3862558, 3258454, 3258454, 2920749, 3258454, 3258454, 2701647, 3682141, 2352973, 2352973, 2352973, 2352973, 3682141, 3682141, 3682141, 3682141, 5490483, 3067106, 3167899, 2391594, 2170225]⟩]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 110491490491783609 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 ![5000000000000,1490000000000,0,0] 110491490491783609 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 110491490491783609 ≤ 112837753781183449 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![128923288836,2387402531,1193118588,1454759],
![0,61873387266,8786443297,610346437],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,253708791227,70134893156,448707878],
![5632854796916,185188160906,0,1191995191],
![43065895001329,0,0,143391088],
![0,863180481207,35400029794,0],
![17337171977006,0,24060342318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973783403,111476029485,19927630687,462668652]
  | some i => match i.val with
    | 1 => ![440467315848,124085560677,18342320235,406667418]
    | 3 => ![436927793842,124394251393,18342320235,410030684]
    | 4 => ![436927793842,124394251393,18342320235,410030684]
    | 5 => ![1397627503663,100620013251,18312312747,482343377]
    | 7 => ![1410164745863,100620013251,18312312747,477565776]
    | 9 => ![1293568062343,100623942823,18328924047,522461361]
    | 10 => ![1529516179643,100800958027,19080628347,447770495]
    | 12 => ![1359988451497,101969128145,21638043077,496686592]
    | 13 => ![1820454356123,100620013251,18312312747,469282559]
    | 15 => ![1461173477483,100620013251,18312312747,469282559]
    | 16 => ![1658027381503,101693449580,19112188647,446886879]
    | 17 => ![1577561924263,100620013251,18312312747,469282559]
    | 18 => ![1731391651497,104073886041,22765305589,384562959]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 119449474, 116068829, 159603249, 175429710],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 4086458, 4480971, 3569008, 3569008, 3569008, 3569008, 4480971, 4480971, 4480971, 4480971, 6248907, 3284090, 3378743, 2411025, 2170225]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 119449474, 116068829, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 3219825, 3886185, 2806217, 2806217, 2806217, 2806217, 3886185, 3886185, 3886185, 3886185, 5547664, 3284090, 3378743, 2385543, 2170225]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 119449474, 116068829, 161171355, 175429710],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 3202701, 3886185, 2790932, 2790932, 2790932, 2790932, 3886185, 3886185, 3886185, 3886185, 5532122, 3284090, 3378743, 2384912, 2170225]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841372, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 119454982, 116088418, 160819163, 175448167],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 3361961, 3883659, 2933082, 2933082, 2933082, 2933082, 3883659, 3883659, 3883659, 3883659, 5676666, 3283936, 3378194, 2390777, 2170002]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 119704212, 116974861, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3781267, 2645423, 2645423, 2645423, 2645423, 3781267, 3781267, 3781267, 3781267, 5384162, 3276958, 3353375, 2378909, 2159915]⟩,
⟨51784,101862512558,13157719234,0,61995776,0,61995776,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 121348983, 119991056, 161019792, 176610961],[3625445, 3625445, 3625445, 3625445, 3625445, 3009283, 3009283, 2438701, 3009283, 3009283, 3271237, 3591134, 2852105, 2852105, 2852105, 2852105, 3591134, 3591134, 3591134, 3591134, 5594325, 3230907, 3268927, 2387436, 2155958]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142372483, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 119449474, 116068829, 162410676, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2722230, 3886185, 2370737, 2370737, 2370737, 2370737, 3886185, 3886185, 3886185, 3886185, 5067077, 3284090, 3378743, 2364274, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 119449474, 116068829, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3284090, 3378743, 2382346, 2170225]⟩,
⟨48940,101678639312,13052699771,0,61995776,0,61995776,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 134448442, 104645140, 153004894, 153004894, 153004894, 153004894, 104645140, 104645140, 104645140, 104645140, 76410972, 120420197, 117012078, 161920049, 176318461],[2935904, 2935904, 2935904, 2935904, 2935904, 3012947, 3012947, 2785262, 3012947, 3012947, 2896238, 3769872, 2520905, 2520905, 2520905, 2520905, 3769872, 3769872, 3769872, 3769872, 5242052, 3256911, 3352333, 2372445, 2159491]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767891, 101767891, 101767891, 75157854, 119449474, 116068829, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3284090, 3378743, 2376492, 2170225]⟩,
⟨50132,103970004169,12161885450,0,61995776,0,61995776,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 166169509, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 124312441, 121320375, 162141653, 177539469],[2807020, 2807020, 2807020, 2807020, 2807020, 2572271, 2572271, 2301680, 2572271, 2572271, 2817643, 3330637, 2453078, 2453078, 2453078, 2453078, 3330637, 3330637, 3330637, 3330637, 5163020, 3147935, 3231708, 2368754, 2144744]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 121377400, 117942190, 161300664, 176843424],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 3144227, 3671226, 2738741, 2738741, 2738741, 2738741, 3671226, 3671226, 3671226, 3671226, 5479052, 3230111, 3326292, 2382759, 2153151]⟩]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 114056148013610746 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 ![5000000000000,1490000000000,0,0] 114056148013610746 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 114056148013610746 ≤ 116502843042868420 := by decide +kernel
end p_27_8_0_0_0_v

namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41302885496,331449617,685651127],
![0,0,7900392432,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2018957331180,301395302086,0,469200988],
![4903369256141,158947567636,70130717986,1212911311],
![44055923685857,0,2757070054,0],
![0,648317386962,58455197065,0],
![17337171977006,216375080956,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973783402,111476029485,19927630687,463198694]
  | some i => match i.val with
    | 1 => ![440467315847,123355710055,18342320235,406667418]
    | 3 => ![436927793841,123528151863,18342320235,410030684]
    | 4 => ![436927793841,123528151863,18342320235,410030684]
    | 5 => ![1397627503662,100572839593,18312312746,482587414]
    | 7 => ![1410164745862,100572839593,18312312746,478195494]
    | 9 => ![1293568062342,100834865241,18328924046,522928083]
    | 10 => ![1529516179642,100802923853,19080628346,461579702]
    | 12 => ![1371638451496,101485177399,19401651146,492249393]
    | 13 => ![1820454356122,100621979077,18312312746,469271062]
    | 15 => ![1461173477482,100572839593,18312312746,469271062]
    | 16 => ![1658027381502,101693449580,19112188646,446875382]
    | 17 => ![1577561924262,100572839593,18312312746,469271062]
    | 18 => ![1731391651496,104075851867,22494481581,384562367]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 107387053, 117254177, 159603249, 175429710],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 4384919, 4151940, 3822918, 3822918, 3822918, 3822918, 4151940, 4151940, 4151940, 4151940, 6682516, 3674538, 3345555, 2411025, 2170225]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117254177, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4393641, 4151940, 3831225, 3831225, 3831225, 3831225, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3345555, 2411203, 2170225]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 117254177, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4393641, 4151940, 3831225, 3831225, 3831225, 3831225, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3345555, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729132, 123729132, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481129, 95481129, 95481129, 68298113, 113581567, 117254177, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 3395923, 4151940, 2963395, 2963395, 2963395, 2963395, 4151940, 4151940, 4151940, 4151940, 5888084, 3459159, 3345555, 2385543, 2170225]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481129, 132086289, 132086289, 132086289, 132086289, 95481129, 95481129, 95481129, 95481129, 68493359, 113734866, 117254177, 161171355, 175429710],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 3378798, 4151940, 2948110, 2948110, 2948110, 2948110, 4151940, 4151940, 4151940, 4151940, 5870362, 3453829, 3345555, 2384912, 2170225]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 112309167, 117273766, 160819163, 175448167],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 3570522, 4151342, 3111521, 3111521, 3111521, 3111521, 4151342, 4151342, 4151342, 4151342, 6035176, 3503400, 3345006, 2390777, 2170002]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 115194255, 117578126, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3215775, 4124273, 2802601, 2802601, 2802601, 2802601, 4124273, 4124273, 4124273, 4124273, 5707156, 3403229, 3336485, 2378909, 2159915]⟩,
⟨51784,101375991830,13266272372,0,61995776,0,61995776,[109731026, 109731026, 109731026, 109731026, 109731026, 129947364, 129947364, 141614962, 129947364, 129947364, 114187332, 98603814, 129947364, 129947364, 129947364, 129947364, 98603814, 98603814, 98603814, 98603814, 67893373, 113263781, 118538774, 161054982, 176640086],[3593040, 3593040, 3593040, 3593040, 3593040, 2995080, 2995080, 2738865, 2995080, 2995080, 3438097, 4019937, 2995080, 2995080, 2995080, 2995080, 4019937, 4019937, 4019937, 4019937, 5924821, 3470208, 3309588, 2386850, 2155607]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481129, 95481129, 95481129, 95481129, 74882969, 117323388, 117254177, 162410676, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2860346, 4151940, 2489930, 2489930, 2489930, 2489930, 4151940, 4151940, 4151940, 4151940, 5347748, 3343617, 3345555, 2364274, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481129, 95481129, 95481129, 69287740, 114358583, 117254177, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3309125, 4151940, 2885922, 2885922, 2885922, 2885922, 4151940, 4151940, 4151940, 4151940, 5798260, 3432143, 3345555, 2382346, 2170225]⟩,
⟨48940,101678639312,13052699771,0,61995776,0,61995776,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 116765639, 118197426, 161920049, 176318461],[2935904, 2935904, 2935904, 2935904, 2935904, 3012947, 3012947, 2785262, 3012947, 3012947, 3040241, 4030312, 2645926, 2645926, 2645926, 2645926, 4030312, 4030312, 4030312, 4030312, 5547842, 3359233, 3319145, 2372445, 2159491]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481129, 95481129, 95481129, 71100308, 115781740, 117254177, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3150149, 4151940, 2744026, 2744026, 2744026, 2744026, 4151940, 4151940, 4151940, 4151940, 5647594, 3386781, 3345555, 2376492, 2170225]⟩,
⟨50132,103970004169,12161885450,0,61995776,0,61995776,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 164192689, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 117662712, 122186355, 162141653, 177539469],[2807020, 2807020, 2807020, 2807020, 2807020, 2572271, 2572271, 2334599, 2572271, 2572271, 2955758, 3698228, 2572271, 2572271, 2572271, 2572271, 3698228, 3698228, 3698228, 3698228, 5456892, 3334116, 3207462, 2368754, 2144744]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 114258320, 119127538, 161300664, 176843424],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 3320325, 3910379, 2895919, 2895919, 2895919, 2895919, 3910379, 3910379, 3910379, 3910379, 5809850, 3435629, 3293104, 2382759, 2153151]⟩]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 111803476641772742 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 ![5000000000000,1490000000000,0,0] 111803476641772742 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 111803476641772742 ≤ 114250171671030416 := by decide +kernel
end p_27_8_8_0_0_v

namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23203528501,488341355,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![284979136132,64207379494,9979561885,611801195],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,251544944949,70134893156,448454335],
![5632854796916,187352007185,0,1335639822],
![43065895001329,0,0,0],
![0,646020118073,35401483073,0],
![17337171977006,217160363134,24058889039,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688673383,100651817405,18185486092,460607846]
  | some i => match i.val with
    | 1 => ![440467522996,126558097672,17853978880,406668675]
    | 3 => ![440467522996,126558097672,17853978880,406668675]
    | 4 => ![440467522996,126558097672,17853978880,406668675]
    | 5 => ![1397627503663,100830345378,17823971392,482343377]
    | 7 => ![1471048666223,101076924085,18354091192,456693415]
    | 9 => ![1417712913863,100677984778,17840582692,475074132]
    | 10 => ![1529516179643,100747636573,18618904452,447770496]
    | 12 => ![1359188051497,101961482527,21272147834,496991554]
    | 13 => ![1821038014903,100620013251,17823971392,469282560]
    | 15 => ![1461173477483,100620013251,17823971392,469282560]
    | 16 => ![1604940255203,101960341717,19378981492,429334479]
    | 17 => ![1577561924263,100620013251,17823971392,469282560]
    | 18 => ![1681933251497,106005316343,24071531514,415442311]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125518776331,17852903168,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,125518776331,17852903168,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,125518776331,17852903168,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767891, 101767891, 101767891, 101767891, 72355659, 119449474, 116068829, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 3219825, 3886185, 2806217, 2806217, 2806217, 2806217, 3886185, 3886185, 3886185, 3886185, 5547664, 3284090, 3378743, 2385543, 2170225]⟩,
⟨49888,100969182743,12822679081,0,61995776,0,61995776,[117683862, 117683862, 117683862, 117683862, 117683862, 126802494, 126802494, 137533076, 126802494, 126802494, 125326649, 103674796, 142624121, 142624121, 142624121, 142624121, 103674796, 103674796, 103674796, 103674796, 73499079, 120092824, 116693970, 161355261, 176018732],[3333524, 3333524, 3333524, 3333524, 3333524, 3078217, 3078217, 2828501, 3078217, 3078217, 3119539, 3805576, 2716704, 2716704, 2716704, 2716704, 3805576, 3805576, 3805576, 3805576, 5456644, 3266077, 3361240, 2381850, 2163111]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 122724653, 101767890, 139662999, 139662999, 139662999, 139662999, 101767891, 101767891, 101767891, 101767891, 72668460, 119449475, 116088418, 161194155, 175448167],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 3192390, 3886185, 2781729, 2781729, 2781729, 2781729, 3886185, 3886185, 3886185, 3886185, 5522764, 3284090, 3378194, 2384533, 2170002]⟩,
⟨58946,100639407204,18617858096,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 128179003, 104067721, 145870153, 145870153, 145870153, 145870153, 104067721, 104067721, 104067721, 104067721, 74409618, 119629109, 116974861, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3789948, 2645423, 2645423, 2645423, 2645423, 3789948, 3789948, 3789948, 3789948, 5384162, 3279061, 3353375, 2378909, 2159915]⟩,
⟨51784,101854864553,13159425667,0,61995776,0,61995776,[108734981, 108734981, 108734981, 108734981, 108734981, 120592134, 120592134, 158835084, 120592134, 120592134, 119869483, 109750074, 136413760, 136413760, 136413760, 136413760, 109750074, 109750074, 109750074, 109750074, 71757021, 121338229, 120135450, 161017374, 176608960],[3627671, 3627671, 3627671, 3627671, 3627671, 3252097, 3252097, 2423817, 3252097, 3252097, 3272330, 3592377, 2853081, 2853081, 2853081, 2853081, 3592377, 3592377, 3592377, 3592377, 5595318, 3231208, 3264884, 2387476, 2155982]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142400968, 101767891, 162055021, 162055021, 162055021, 162055021, 101767891, 101767891, 101767891, 101767891, 78949608, 119449474, 116068829, 162412439, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2721605, 3886185, 2370197, 2370197, 2370197, 2370197, 3886185, 3886185, 3886185, 3886185, 5066448, 3284090, 3378743, 2364245, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767891, 101767891, 101767891, 101767891, 73345286, 119449474, 116068829, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3284090, 3378743, 2382346, 2170225]⟩,
⟨48940,101853721855,13016280673,0,61995776,0,61995776,[128395180, 128395180, 128395180, 128395180, 128395180, 134235954, 134235954, 145014023, 134235954, 134235954, 131858578, 107361450, 150057580, 150057580, 150057580, 150057580, 107361450, 107361450, 107361450, 107361450, 75584226, 121336622, 117902567, 161759694, 177157499],[3033625, 3033625, 3033625, 3033625, 3033625, 2900904, 2900904, 2664223, 2900904, 2900904, 2953110, 3675428, 2569986, 2569986, 2569986, 2569986, 3675428, 3675428, 3675428, 3675428, 5299240, 3231253, 3327401, 2375115, 2149357]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 119449474, 116068829, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3284090, 3378743, 2376492, 2170225]⟩,
⟨50132,105903938737,11740078056,0,61995776,0,61995776,[134554597, 134554597, 134554597, 134554597, 134554597, 138510477, 138510477, 179268537, 138510477, 138510477, 135614687, 123079284, 154332104, 154332104, 154332104, 154332104, 123079284, 123079284, 123079284, 123079284, 76783266, 127031851, 123436610, 161992258, 177415823],[2893907, 2893907, 2893907, 2893907, 2893907, 2807038, 2807038, 2123861, 2807038, 2807038, 2870628, 3182461, 2498804, 2498804, 2498804, 2498804, 3182461, 3182461, 3182461, 3182461, 5216300, 3071796, 3172457, 2371242, 2146237]⟩,
⟨51867,100543488969,17558034153,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 124772447, 102459934, 141993428, 141993428, 141993428, 141993428, 102459934, 102459934, 102459934, 102459934, 73322165, 119494233, 116495144, 161320947, 175831393],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 3135055, 3856931, 2730554, 2730554, 2730554, 2730554, 3856931, 3856931, 3856931, 3856931, 5470727, 3282837, 3366806, 2382421, 2165374]⟩]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 112080305678158397 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 ![5000000000000,1490000000000,0,0] 112080305678158397 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 112080305678158397 ≤ 114455169976574707 := by decide +kernel
end p_27_9_0_0_0_v

namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305298041757,64260789796,1197115497,611801195],
![0,0,8782446388,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186096,251492569674,70134893156,1640703069],
![5632854796916,187404382459,0,0],
![0,0,0,143391088],
![43065895001329,863180481207,35401518249,0],
![17337171977006,0,24058853863,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314290100922,100620013252,17812151231,514100799]
  | some i => match i.val with
    | 1 => ![440467522995,126610472947,17842158719,406668675]
    | 3 => ![440467522995,126610473939,17842158719,406668675]
    | 4 => ![440467522995,126610472947,17842158719,406668675]
    | 5 => ![1417946311162,100620013252,17812151231,474600411]
    | 7 => ![1485681849282,101084133780,18350608631,456884827]
    | 9 => ![1438032052422,100623942824,17828762531,468817008]
    | 10 => ![1529516179642,100800958028,18607084291,447770496]
    | 12 => ![1387466941202,100823030342,20921058137,486215271]
    | 13 => ![1821052250482,100620013252,17812151231,469282560]
    | 15 => ![1461173477482,100620013252,17812151231,469282560]
    | 16 => ![1614460878682,101883883448,19278434831,431282899]
    | 17 => ![1577561924262,100620013252,17812151231,469282560]
    | 18 => ![1681817651496,106009806148,24064942849,419129435]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449475, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 119449474, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767891, 139675955, 139675955, 139675955, 139675955, 101767891, 101767891, 101767891, 101767891, 72672094, 119449474, 116068829, 161194860, 175429710],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 3192072, 3886185, 2781445, 2781445, 2781445, 2781445, 3886185, 3886185, 3886185, 3886185, 5522475, 3284090, 3378743, 2384521, 2170225]⟩,
⟨49888,100976378087,12821120223,0,61995776,0,61995776,[118854514, 118854514, 118854514, 118854514, 118854514, 126486829, 126486829, 137593930, 126486829, 126486829, 126040531, 103704786, 143436532, 143436532, 143436532, 143436532, 103704786, 103704786, 103704786, 103704786, 73726967, 120102942, 116703802, 161399462, 176027996],[3300748, 3300748, 3300748, 3300748, 3300748, 3087055, 3087055, 2827165, 3087055, 3087055, 3099551, 3804309, 2698864, 2698864, 2698864, 2698864, 3804309, 3804309, 3804309, 3804309, 5438503, 3265794, 3360964, 2381114, 2162999]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 119454982, 116088418, 161255531, 175448167],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 3164637, 3883659, 2756957, 2756957, 2756957, 2756957, 3883659, 3883659, 3883659, 3883659, 5497575, 3283936, 3378194, 2383511, 2170002]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 119704212, 116974861, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3781267, 2645423, 2645423, 2645423, 2645423, 3781267, 3781267, 3781267, 3781267, 5384162, 3276958, 3353375, 2378909, 2159915]⟩,
⟨51784,100714974314,13413759462,0,61995776,0,61995776,[110997308, 110997308, 110997308, 110997308, 110997308, 121034072, 121034072, 156358659, 121034072, 121034072, 121249085, 104421002, 137983774, 137983774, 137983774, 137983774, 104421002, 104421002, 104421002, 104421002, 72197423, 119735368, 119735368, 161102794, 176679657],[3549012, 3549012, 3549012, 3549012, 3549012, 3239724, 3239724, 2465056, 3239724, 3239724, 3233704, 3777665, 2818604, 2818604, 2818604, 2818604, 3777665, 3777665, 3777665, 3777665, 5560260, 3276085, 3276085, 2386054, 2155129]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767891, 162055806, 162055806, 162055806, 162055806, 101767891, 101767891, 101767891, 101767891, 78949828, 119449474, 116068829, 162412482, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2721589, 3886185, 2370184, 2370184, 2370184, 2370184, 3886185, 3886185, 3886185, 3886185, 5066433, 3284090, 3378743, 2364244, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767891, 101767890, 101767890, 101767890, 73345286, 119449474, 116068829, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3284090, 3378743, 2382346, 2170225]⟩,
⟨48940,101777146459,13032209199,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 121228945, 117797937, 161788452, 177058914],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 2942911, 3686525, 2561184, 2561184, 2561184, 2561184, 3686525, 3686525, 3686525, 3686525, 5288984, 3234268, 3330330, 2374636, 2150548]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 119449474, 116068829, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3284090, 3378743, 2376492, 2170225]⟩,
⟨50132,105908453877,11739093266,0,61995776,0,61995776,[134545359, 134545359, 134545359, 134545359, 134545359, 137375990, 137375990, 179306724, 137375990, 137375990, 135609054, 123091640, 154325693, 154325693, 154325693, 154325693, 123091640, 123091640, 123091640, 123091640, 76781468, 127038200, 123442779, 161991909, 177415534],[2894110, 2894110, 2894110, 2894110, 2894110, 2831951, 2831951, 2123400, 2831951, 2831951, 2870752, 3182115, 2498911, 2498911, 2498911, 2498911, 3182115, 3182115, 3182115, 3182115, 5216424, 3071618, 3172284, 2371248, 2146241]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767890, 101767890, 101767890, 101767890, 71057811, 119449474, 116068829, 160881756, 175429710],[3752556, 3752556, 3752556, 3752556, 3752556, 3353472, 3353472, 2913473, 3353472, 3353472, 3333657, 3886185, 2907818, 2907818, 2907818, 2907818, 3886185, 3886185, 3886185, 3886185, 5650977, 3284090, 3378743, 2389735, 2170225]⟩]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 111627937320564085 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 ![5000000000000,1490000000000,0,0] 111627937320564085 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 111627937320564085 ≤ 113974200609963925 := by decide +kernel
end p_27_9_1_0_0_v

namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23150118199,572200392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41302885496,0,685651127],
![0,0,8231842049,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175013178476,298859875430,73059420477,465725653],
![4903369256141,161715371695,0,1211583152],
![827045270042,0,0,0],
![43228878415815,864460090515,58283564627,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688673382,100706777764,18101627055,465649668]
  | some i => match i.val with
    | 1 => ![440467522995,126063579511,17770119844,406668675]
    | 3 => ![440467522995,126063578519,17770119844,406668675]
    | 4 => ![440467522995,126063578519,17770119844,406668675]
    | 5 => ![1397627503662,100540012713,17740112355,487390908]
    | 7 => ![1468307489422,101086064507,18289120455,462630532]
    | 9 => ![1417712913862,100543928757,17756723655,480354772]
    | 10 => ![1529516179642,101127726602,18535045415,447757724]
    | 12 => ![1365086451496,102008188382,19559379440,498790948]
    | 13 => ![1821138326082,100621655156,17740112355,469268940]
    | 15 => ![1461173477482,100540012713,17740112355,469268940]
    | 16 => ![1685175956802,102161504110,18539988255,446874108]
    | 17 => ![1577561924262,100540012713,17740112355,469268940]
    | 18 => ![1749596851496,103364625278,21178913584,403233347]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353501, 107343771, 117456574, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3339888, 2411203, 2170225]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117456574, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3339888, 2411203, 2170225]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117456574, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 4814144, 4151940, 4199891, 4199891, 4199891, 4199891, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3339888, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 113581567, 117456574, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5888084, 3459159, 3339888, 2385543, 2170225]⟩,
⟨49888,101058280354,12803376250,0,61995776,0,61995776,[117464562, 117464562, 117464562, 117464562, 117464562, 126650304, 126650304, 137670947, 126650304, 126650304, 111290140, 97455978, 126650304, 126650304, 126650304, 126650304, 97455978, 97455978, 97455978, 97455978, 69398843, 114445816, 118103989, 161346981, 176039719],[3339664, 3339664, 3339664, 3339664, 3339664, 3082478, 3082478, 2825474, 3082478, 3082478, 3538830, 4068459, 3082478, 3082478, 3082478, 3082478, 4068459, 4068459, 4068459, 4068459, 5788175, 3429110, 3321761, 2381988, 2162858]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 113827166, 117476163, 161194155, 175448167],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4151342, 3161124, 3161124, 3161124, 3161124, 4151342, 4151342, 4151342, 4151342, 5859692, 3450620, 3339340, 2384533, 2170002]⟩,
⟨58946,101018330662,18533999059,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 115194255, 118362606, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3435007, 4074560, 2992858, 2992858, 2992858, 2992858, 4074560, 4074560, 4074560, 4074560, 5707156, 3403229, 3314521, 2378909, 2159915]⟩,
⟨51784,101899959481,13149364028,0,61995776,0,61995776,[109206864, 109206864, 109206864, 109206864, 109206864, 120919612, 120919612, 146945236, 120919612, 120919612, 106254466, 100496819, 120919612, 120919612, 120919612, 120919612, 100496819, 100496819, 100496819, 100496819, 67791336, 113183665, 119602311, 161035191, 176623706],[3611264, 3611264, 3611264, 3611264, 3611264, 3242929, 3242929, 2621815, 3242929, 3242929, 3713917, 3939916, 3242929, 3242929, 3242929, 3242929, 3939916, 3939916, 3939916, 3939916, 5934082, 3472994, 3279811, 2387180, 2155804]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 117650147, 117456574, 162412742, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3030604, 4151940, 2637324, 2637324, 2637324, 2637324, 4151940, 4151940, 4151940, 4151940, 5347011, 3334468, 3339888, 2364240, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729132, 133663588, 123729133, 123729133, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 114358583, 117456574, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3550932, 4151940, 3093568, 3093568, 3093568, 3093568, 4151940, 4151940, 4151940, 4151940, 5798260, 3432143, 3339888, 2382346, 2170225]⟩,
⟨48940,102146936563,12955288784,0,61995776,0,61995776,[134814038, 134814038, 134814038, 134814038, 134814038, 129133696, 129133696, 139502095, 129133696, 129133696, 121870120, 98358378, 138690524, 138690524, 138690524, 138690524, 98358378, 98358378, 98358378, 98358378, 72776225, 117097603, 118399823, 162002054, 176318461],[2888210, 2888210, 2888210, 2888210, 2888210, 3012947, 3012947, 2785262, 3012947, 3012947, 3216316, 4030312, 2803084, 2803084, 2803084, 2803084, 4030312, 4030312, 4030312, 4030312, 5514186, 3349939, 3313479, 2371079, 2159491]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 115781740, 117456574, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3363307, 4151940, 2934283, 2934283, 2934283, 2934283, 4151940, 4151940, 4151940, 4151940, 5647594, 3386781, 3339888, 2376492, 2170225]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 158766648, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 117885316, 121512139, 162196643, 177584982],[2775038, 2775038, 2775038, 2775038, 2775038, 2724545, 2724545, 2424957, 2724545, 2724545, 3128323, 3759532, 2724545, 2724545, 2724545, 2724545, 3759532, 3759532, 3759532, 3759532, 5434324, 3327884, 3226339, 2367839, 2144194]⟩,
⟨51867,100596899271,17547907592,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 114340429, 117770008, 161320947, 175831393],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 3553450, 4138922, 3095876, 3095876, 3095876, 3095876, 4138922, 4138922, 4138922, 4138922, 5800358, 3432774, 3331112, 2382421, 2165374]⟩]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 109718700418694906 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 ![5000000000000,1490000000000,0,0] 109718700418694906 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 109718700418694906 ≤ 112093564717111216 := by decide +kernel
end p_27_9_8_0_0_v

namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737538952725,23150118199,572200392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41302885496,8231842049,685651127],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,460574473068,0,465569722],
![4903369256141,0,73058497478,1211764916],
![826956255030,0,0,0],
![43228967430827,864460864571,34225848148,0],
![17337171977006,0,24058639479,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369350344821,100540012713,17740112354,497271203]
  | some i => match i.val with
    | 1 => ![440467522994,125891136711,17770119844,406668675]
    | 3 => ![440467522994,125891136711,17770119844,406668675]
    | 4 => ![440467522994,125891136711,17770119844,406668675]
    | 5 => ![1473006886121,100540012713,17740112354,472467895]
    | 7 => ![1532815523601,100881168643,18083118554,459664947]
    | 9 => ![1493092296321,100543928757,17756723654,468803843]
    | 10 => ![1584576754601,101127687119,18535045415,447757331]
    | 12 => ![1468339251495,100621697455,19559310397,473541635]
    | 13 => ![1821138326081,100621697455,17740112354,469268547]
    | 15 => ![1461173477481,100540012713,17740112354,475190207]
    | 16 => ![1641297926521,101767741611,18974491154,436375431]
    | 17 => ![1577561924261,100540012713,17740112354,469268547]
    | 18 => ![1749596851495,103364585795,21178913111,416834399]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 90219103, 90219103, 121998984, 90219103, 90219103, 79277319, 95481128, 90219103, 90219103, 90219103, 90219103, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3339918, 2411203, 2170225]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3339918, 2411203, 2170225]⟩,
⟨66736,125890356708,17769044132,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3676043, 3339918, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 114503277, 117455485, 161361176, 175429710],[3329139, 3329139, 3329139, 3329139, 3329139, 3192346, 3192346, 2913473, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5781533, 3427112, 3339918, 2381751, 2170225]⟩,
⟨49888,100853174055,12847812147,0,61995776,0,61995776,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 115234596, 117859974, 161541834, 175810828],[3195175, 3195175, 3195175, 3195175, 3195175, 3099377, 3099377, 2858493, 3099377, 3099377, 3557271, 4099783, 3099377, 3099377, 3099377, 3099377, 4099783, 4099783, 4099783, 4099783, 5703066, 3402100, 3328593, 2378743, 2165622]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841373, 123841373, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 114748876, 117475074, 161421846, 175448167],[3284150, 3284150, 3284150, 3284150, 3284150, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4151342, 3161124, 3161124, 3161124, 3161124, 4151342, 4151342, 4151342, 4151342, 5753141, 3418573, 3339370, 2380741, 2170002]⟩,
⟨58946,101018330662,18533999059,0,61995776,0,61995776,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 115867513, 118361517, 161698184, 176283394],[3079236, 3079236, 3079236, 3079236, 3079236, 3018918, 3018918, 2790321, 3018918, 3018918, 3469472, 4074560, 3018918, 3018918, 3018918, 3018918, 4074560, 4074560, 4074560, 4074560, 5638898, 3384379, 3314551, 2376139, 2159915]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[117467084, 117467084, 117467084, 117467084, 117467084, 122467106, 122467106, 146945236, 122467106, 122467106, 107614280, 95481128, 122467106, 122467106, 122467106, 122467106, 95481128, 95481128, 95481128, 95481128, 69399334, 114446202, 117649058, 161347076, 176881838],[3339594, 3339594, 3339594, 3339594, 3339594, 3199601, 3199601, 2621815, 3199601, 3199601, 3666637, 4151940, 3199601, 3199601, 3199601, 3199601, 4151940, 4151940, 4151940, 4151940, 5788131, 3429097, 3334499, 2381986, 2152687]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729132, 123729132, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481128, 95481128, 74893624, 117649058, 117455485, 162412742, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3133565, 4151940, 2729224, 2729224, 2729224, 2729224, 4151940, 4151940, 4151940, 4151940, 5347011, 3334499, 3339918, 2364240, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 114358583, 117455485, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3210740, 3210740, 2913473, 3210740, 3210740, 3678792, 4151940, 3210740, 3210740, 3210740, 3210740, 4151940, 4151940, 4151940, 4151940, 5798260, 3432143, 3339918, 2382346, 2170225]⟩,
⟨48940,101740671324,13039796429,0,61995776,0,61995776,[131303789, 131303789, 131303789, 131303789, 131303789, 132069527, 132069527, 142673649, 132069527, 132069527, 116052118, 99921338, 132069527, 132069527, 132069527, 132069527, 99921338, 99921338, 99921338, 99921338, 72092893, 116561078, 118911120, 161869516, 176801242],[2965293, 2965293, 2965293, 2965293, 2965293, 2948478, 2948478, 2715617, 2948478, 2948478, 3379210, 3964243, 2948478, 2948478, 2948478, 2948478, 3964243, 3964243, 3964243, 3964243, 5568581, 3364960, 3299163, 2373286, 2153660]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 115781740, 117455485, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3481370, 4151940, 3029822, 3029822, 3029822, 3029822, 4151940, 4151940, 4151940, 4151940, 5647594, 3386781, 3339918, 2376492, 2170225]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 158766648, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 117885316, 121511050, 162196643, 177584982],[2775038, 2775038, 2775038, 2775038, 2775038, 2816444, 2816444, 2424957, 2816444, 2816444, 3231284, 3759532, 2816444, 2816444, 2816444, 2816444, 3759532, 3759532, 3759532, 3759532, 5434324, 3327884, 3226369, 2367839, 2144194]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 113235806, 117455485, 161048071, 175429710],[3599404, 3599404, 3599404, 3599404, 3599404, 3353472, 3353472, 2913473, 3353472, 3353472, 3843186, 4151940, 3353472, 3353472, 3353472, 3353472, 4151940, 4151940, 4151940, 4151940, 5928055, 3471181, 3339918, 2386965, 2170225]⟩]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 109214878054920661 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 ![5000000000000,1490000000000,0,0] 109214878054920661 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 109214878054920661 ≤ 111561141344320501 := by decide +kernel
end p_27_9_9_0_0_v

namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![376925826051,0,0,10836772],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1200326100730,93528620604,11071498486,500602633],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,232362242190,0,1717669814],
![4478572147332,157835697257,72754242144,0],
![40230093928486,0,0,0],
![0,706478623597,45046693585,0],
![16133335159506,187438493525,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023496239,127554238911,22013374618,429372933]
  | some i => match i.val with
    | 1 => ![440467445062,126056334677,17732837621,406659964]
    | 3 => ![415725217396,126211078038,17732837621,431059782]
    | 4 => ![415725217396,126211077046,17732837621,431059782]
    | 5 => ![1397627385305,112447714819,17702830685,549222469]
    | 7 => ![1405530449625,112447714819,17702830685,549222469]
    | 9 => ![1301959321805,112704089692,17778184085,547113493]
    | 10 => ![1529516392345,112848105498,17702830685,549222469]
    | 12 => ![1329631896239,112554779809,19060785192,511192213]
    | 13 => ![1615185781725,112447714819,17702830685,549222469]
    | 15 => ![1461173359125,112447714819,17702830685,549222469]
    | 16 => ![1578937496239,114830467910,19571922172,496882213]
    | 17 => ![1577562136965,112447714819,17702830685,549222469]
    | 18 => ![1672539096239,114236569453,22290508520,435080071]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126055554674,17731761909,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213798, 119726616, 148117535, 162860960],[5498091, 5498091, 5498091, 5498091, 5498091, 4565562, 4565562, 4096887, 4565562, 4565562, 3228079, 4324815, 2265836, 2265836, 2265836, 2265836, 4324815, 4324815, 4324815, 4324815, 5970682, 3178695, 3276330, 2602293, 2356776]⟩,
⟨66736,126055554674,17731761909,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,126055554674,17731761909,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 123213798, 119726616, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,112356322830,12446006636,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 129214810, 113402623, 113402623, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74947391, 123213798, 119726616, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3465381, 3465381, 3011166, 3465381, 3465381, 2661672, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343292, 3178695, 3276330, 2577877, 2356776]⟩,
⟨49888,112356322830,10355676386,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 129214810, 113402623, 113402623, 145515745, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75070465, 123213798, 119726616, 149607597, 162860960],[3498768, 3498768, 3498768, 3498768, 3498768, 3465381, 3465381, 3011166, 3465381, 3465381, 2653206, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5334778, 3178695, 3276330, 2577479, 2356776]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 140463017, 103774394, 194672814, 194672814, 194672814, 194672814, 103774394, 103774394, 103774394, 103774394, 73457514, 123216586, 119815476, 149294750, 162944686],[3786854, 3786854, 3786854, 3786854, 3786854, 3461479, 3461479, 3099499, 3461479, 3461479, 2764161, 3801366, 1937812, 1937812, 1937812, 1937812, 3801366, 3801366, 3801366, 3801366, 5459953, 3178617, 3273843, 2582689, 2355382]⟩,
⟨58946,112828360149,15920337446,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 129214810, 118593941, 118593941, 151564432, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77001350, 123213798, 119726616, 149982109, 162860960],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3011166, 3308044, 3308044, 2544893, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5201214, 3178695, 3276330, 2571243, 2356776]⟩,
⟨51784,112463503188,10792412396,0,61995776,0,61995776,[106370501, 106370501, 106370501, 106370501, 106370501, 115385875, 115385875, 128119901, 115385875, 115385875, 141813015, 107344283, 196543826, 196543826, 196543826, 196543826, 107344283, 107344283, 107344283, 107344283, 73888466, 123320396, 121328388, 149378337, 163966319],[3709883, 3709883, 3709883, 3709883, 3709883, 3397864, 3397864, 3041332, 3397864, 3397864, 2734516, 3676025, 1915214, 1915214, 1915214, 1915214, 3676025, 3676025, 3676025, 3676025, 5425648, 3175710, 3231483, 2581297, 2338369]⟩,
⟨46746,112356322830,8308541003,0,61995776,0,61995776,[129214810, 129214810, 129214810, 129214810, 129214810, 113402623, 113402623, 129214810, 113402623, 113402623, 155743831, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 78335514, 123213798, 119726616, 150240882, 162860960],[3011166, 3011166, 3011166, 3011166, 3011166, 3465381, 3465381, 3011166, 3465381, 3465381, 2475295, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5108927, 3178695, 3276330, 2566933, 2356776]⟩,
⟨49416,112356322830,10191805990,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 129214810, 113402623, 113402623, 148230307, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213798, 119726616, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3465381, 3465381, 3011166, 3465381, 3465381, 2600415, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5274837, 3178695, 3276330, 2574680, 2356776]⟩,
⟨48940,114812890076,10320630914,0,61995776,0,61995776,[126314939, 126314939, 126314939, 126314939, 126314939, 132242229, 132242229, 142860218, 132242229, 132242229, 153975445, 110227872, 207049651, 207049651, 207049651, 207049651, 110227872, 110227872, 110227872, 110227872, 77771003, 125482513, 121931121, 150131390, 164589583],[3091868, 3091868, 3091868, 3091868, 3091868, 2944686, 2944686, 2711520, 2944686, 2944686, 2504743, 3575765, 1804181, 1804181, 1804181, 1804181, 3575765, 3575765, 3575765, 3575765, 5147975, 3115175, 3214608, 2568757, 2327990]⟩,
⟨54848,112356322830,12985510654,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 129214810, 113402622, 113402622, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77749586, 123213798, 119726616, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3465381, 3465381, 3011166, 3465381, 3465381, 2505860, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5149457, 3178695, 3276330, 2568826, 2356776]⟩,
⟨50132,114146576949,9942289339,0,61995776,0,61995776,[133803070, 133803070, 133803070, 133803070, 133803070, 129133696, 129133696, 153863678, 129133696, 129133696, 158541824, 120007027, 202924354, 219728891, 219728891, 219728891, 120007027, 120007027, 120007027, 120007027, 79228700, 124994310, 125137024, 150414123, 164823587],[2910410, 2910410, 2910410, 2910410, 2910410, 3012947, 3012947, 2506604, 3012947, 3012947, 2428701, 3268479, 1838152, 1699770, 1699770, 1699770, 3268479, 3268479, 3268479, 3268479, 5047143, 3128844, 3124848, 2564049, 2324093]⟩,
⟨65075,127553458908,22012248409,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 153199086, 115962883, 202924354, 212324197, 212324197, 212324197, 115962883, 115962883, 115962883, 115962883, 77523171, 128408712, 124774503, 150083320, 164549798],[3127513, 3127513, 3127513, 3127513, 3127513, 2968314, 2968314, 2650437, 2968314, 2968314, 2517672, 3381709, 1838152, 1760746, 1760746, 1760746, 3381709, 3381709, 3381709, 3381709, 5165118, 3033246, 3134998, 2569557, 2328652]⟩]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 112821812297030827 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 ![5000000000000,1490000000000,0,0] 112821812297030827 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 112821812297030827 ≤ 115351497139336291 := by decide +kernel
end p_30_16_16_0_0_v

namespace p_30_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![376925826051,0,0,10836772],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78321366762,31213844969,0,112198137],
![0,20781574449,7972967677,500997392],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,310485280143,59642290949,2138567308],
![3490506966796,107289764663,0,0],
![41645122547958,0,0,0],
![0,907873212948,39144494427,0],
![16133335159506,0,22263206967,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023496239,131411146440,21288404564,429588303]
  | some i => match i.val with
    | 1 => ![440467445062,126723316275,17582311819,406659964]
    | 3 => ![415725217396,126895758083,17582311819,431059782]
    | 4 => ![415725217396,126895758083,17582311819,431059782]
    | 5 => ![1397627385305,112466091870,17552304880,580741759]
    | 7 => ![1405530449625,112466091870,17552304880,580741759]
    | 9 => ![1301959321805,112464068016,17685226780,579589707]
    | 10 => ![1529516392345,112848105498,17552304880,580741759]
    | 12 => ![1309589592685,113407785970,21072110972,516144547]
    | 13 => ![1821362997465,112466088870,17552304880,580741759]
    | 15 => ![1461173359125,112466091870,17552304880,580741759]
    | 16 => ![1683761550125,113609435118,18454423480,542607199]
    | 17 => ![1577562136965,112466091870,17552304880,580741759]
    | 18 => ![1634795127645,115725258786,23183655120,423352595]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358207, 100432974, 148117535, 162860960],[5498091, 5498091, 5498091, 5498091, 5498091, 4565562, 4565562, 4096887, 4565562, 4565562, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3818959, 3942615, 2602293, 2356776]⟩,
⟨66736,126722536272,17581236107,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨66736,126722536272,17581236107,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3942615, 2603537, 2356776]⟩,
⟨53888,112356322830,12446006636,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 128116082, 113402623, 113402623, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103358207, 100432974, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3465381, 3465381, 3041439, 3465381, 3465381, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3818959, 3942615, 2577877, 2356776]⟩,
⟨49888,112356322830,10355676386,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 128116082, 113402623, 113402623, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 103358207, 100432974, 149607597, 162860960],[3498768, 3498768, 3498768, 3498768, 3498768, 3465381, 3465381, 3041439, 3465381, 3465381, 4383008, 4330601, 3105916, 3105916, 3105916, 3105916, 4330601, 4330601, 4330601, 4330601, 5876913, 3818959, 3942615, 2577479, 2356776]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 103519520, 100589723, 149294750, 163008651],[3786854, 3786854, 3786854, 3786854, 3786854, 3461479, 3461479, 3099499, 3461479, 3461479, 4649341, 4329571, 3301982, 3301982, 3301982, 3301982, 4329571, 4329571, 4329571, 4329571, 6023314, 3812140, 3935989, 2582689, 2354316]⟩,
⟨58946,112828360149,15920337446,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128116082, 118593941, 118593941, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 103358207, 100432974, 149982109, 162860960],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3041439, 3308044, 3308044, 4095040, 4330601, 2901776, 2901776, 2901776, 2901776, 4330601, 4330601, 4330601, 4330601, 5707156, 3818959, 3942615, 2571243, 2356776]⟩,
⟨51784,113300491448,10605662485,0,61995776,0,61995776,[104767119, 104767119, 104767119, 104767119, 104767119, 114030752, 114030752, 126615226, 114030752, 114030752, 86097970, 96677872, 119326314, 119326314, 119326314, 119326314, 96677872, 96677872, 96677872, 96677872, 66927061, 105754260, 104584100, 149317798, 163916213],[3765631, 3765631, 3765631, 3765631, 3765631, 3443541, 3443541, 3083461, 3443541, 3443541, 4627203, 4101351, 3287538, 3287538, 3287538, 3287538, 4101351, 4101351, 4101351, 4101351, 6012529, 3731309, 3771994, 2582305, 2339203]⟩,
⟨46746,112356322830,8308541003,0,61995776,0,61995776,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 103358206, 100432974, 150863661, 162860960],[3041439, 3041439, 3041439, 3041439, 3041439, 3465381, 3465381, 3041439, 3465381, 3465381, 3546660, 4330601, 2505517, 2505517, 2505517, 2505517, 4330601, 4330601, 4330601, 4330601, 5346769, 3818959, 3942615, 2556563, 2356776]⟩,
⟨49416,112356322830,10191805990,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 103358207, 100432974, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3465381, 3465381, 3041439, 3465381, 3465381, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3818959, 3942615, 2574680, 2356776]⟩,
⟨48940,113590717473,10574856280,0,61995776,0,61995776,[134700894, 134700894, 134700894, 134700894, 134700894, 124689341, 124689341, 134700894, 124689341, 124689341, 104352053, 95061116, 144625312, 144625312, 144625312, 144625312, 95061116, 95061116, 95061116, 95061116, 72754199, 104453011, 101496794, 150448022, 163863314],[2890694, 2890694, 2890694, 2890694, 2890694, 3137382, 3137382, 2890694, 3137382, 3137382, 3780062, 4169695, 2672759, 2672759, 2672759, 2672759, 4169695, 4169695, 4169695, 4169695, 5515939, 3776552, 3897645, 2563484, 2340084]⟩,
⟨54848,112356322830,12985510654,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103358207, 100432974, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3465381, 3465381, 3041439, 3465381, 3465381, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3818959, 3942615, 2568826, 2356776]⟩,
⟨50132,115622432064,9620392926,0,61995776,0,61995776,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 110192769, 107074106, 150300114, 164729227],[2976717, 2976717, 2976717, 2976717, 2976717, 2861750, 2861750, 2553791, 2861750, 2861750, 3877929, 3767567, 2745462, 2745462, 2745462, 2745462, 3767567, 3767567, 3767567, 3767567, 5576642, 3576985, 3685419, 2565947, 2325664]⟩,
⟨65075,131410366437,21287278355,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 105147609, 136461808, 136461808, 136461808, 136461808, 105147609, 105147609, 105147609, 105147609, 70873893, 107855979, 104803451, 150083320, 164549798],[3127513, 3127513, 3127513, 3127513, 3127513, 2968314, 2968314, 2650437, 2968314, 2968314, 4025940, 3752402, 2852026, 2852026, 2852026, 2852026, 3752402, 3752402, 3752402, 3752402, 5665617, 3658234, 3764368, 2569557, 2328652]⟩]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 108637722552100463 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 ![5000000000000,1490000000000,0,0] 108637722552100463 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 108637722552100463 ≤ 111167407394405927 := by decide +kernel
end p_30_24_24_0_0_v

namespace p_30_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![376925826051,0,0,10836772],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78321366762,51995419418,0,112198137],
![0,0,7972967677,508119598],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,310485280143,0,1940744543],
![3490506966796,107283198966,62613604354,0],
![43732597226555,0,0,72269866],
![0,907879778645,64612158312,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023485197,129090239262,21724657751,429539828]
  | some i => match i.val with
    | 1 => ![440467429085,126723316275,17582311819,406659964]
    | 3 => ![415725206354,126895758083,17582311819,431059782]
    | 4 => ![415725206354,126895758083,17582311819,431059782]
    | 5 => ![1397627369328,112465444941,17552304857,573569236]
    | 7 => ![1405530433648,112465444941,17552304857,573569236]
    | 9 => ![1301959636888,112468189199,17685226757,572467501]
    | 10 => ![1529516376368,112936514457,17552304857,573569236]
    | 12 => ![1322711885197,112860839895,18715801957,533103524]
    | 13 => ![1821362981488,112465444941,17552304857,573569236]
    | 15 => ![1461173343148,112465444941,17552304857,573569236]
    | 16 => ![1617337655748,115034521459,19112188457,519332852]
    | 17 => ![1577562120988,112465444941,17552304857,573569236]
    | 18 => ![1634795111668,115725317725,22053752133,417045396]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[5498091, 5498091, 5498091, 5498091, 5498091, 4565562, 4565562, 4096887, 4565562, 4565562, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3804283, 3794498, 2497291, 2242506]⟩,
⟨66736,126722536272,17581236107,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,126722536272,17581236107,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,112356322830,12446006636,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 128116082, 113402623, 113402623, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 103936882, 103936882, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3465381, 3465381, 3041439, 3465381, 3465381, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3794498, 3794498, 2472875, 2242506]⟩,
⟨49888,112356322830,10355676386,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 128116082, 113402623, 113402623, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 103936882, 103936882, 155913024, 169722927],[3498768, 3498768, 3498768, 3498768, 3498768, 3465381, 3465381, 3041439, 3465381, 3465381, 4383008, 4330601, 3105916, 3105916, 3105916, 3105916, 4330601, 4330601, 4330601, 4330601, 5876913, 3794498, 3794498, 2472477, 2242506]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 103942239, 104093630, 155600178, 169870618],[3786854, 3786854, 3786854, 3786854, 3786854, 3461479, 3461479, 3099499, 3461479, 3461479, 4649341, 4329571, 3301982, 3301982, 3301982, 3301982, 4329571, 4329571, 4329571, 4329571, 6023314, 3794311, 3789048, 2477687, 2240047]⟩,
⟨58946,112828360149,15920337446,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593940, 118593940, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 104839205, 103936882, 156287536, 169722927],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3041439, 3308044, 3308044, 4095040, 4330601, 2901776, 2901776, 2901776, 2901776, 4330601, 4330601, 4330601, 4330601, 5707156, 3763124, 3794498, 2466241, 2242506]⟩,
⟨51784,112752493185,10727932571,0,61995776,0,61995776,[105816895, 105816895, 105816895, 105816895, 105816895, 114917986, 114917986, 127600377, 114917986, 114917986, 86738140, 94698049, 120213549, 120213549, 120213549, 120213549, 94698049, 94698049, 94698049, 94698049, 67131419, 104694182, 105309322, 155662862, 170810986],[3729131, 3729131, 3729131, 3729131, 3729131, 3412693, 3412693, 3055878, 3412693, 3412693, 4589130, 4185042, 3262697, 3262697, 3262697, 3262697, 4185042, 4185042, 4185042, 4185042, 5993980, 3768167, 3746779, 2476643, 2226009]⟩,
⟨46746,112356322830,8308541003,0,61995776,0,61995776,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 103936882, 103936882, 157169088, 169722927],[3041439, 3041439, 3041439, 3041439, 3041439, 3465381, 3465381, 3041439, 3465381, 3465381, 3546660, 4330601, 2505517, 2505517, 2505517, 2505517, 4330601, 4330601, 4330601, 4330601, 5346769, 3794498, 3794498, 2451561, 2242506]⟩,
⟨49416,112356322830,10191805990,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816082, 91816082, 91816082, 69287740, 103936882, 103936882, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3465381, 3465381, 3041439, 3465381, 3465381, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3794498, 3794498, 2469678, 2242506]⟩,
⟨48940,114930331276,10296201851,0,61995776,0,61995776,[129386967, 129386967, 129386967, 129386967, 129386967, 129133696, 129133696, 139502095, 129133696, 129133696, 101111537, 97427175, 140134163, 140134163, 140134163, 140134163, 97427175, 97427175, 97427175, 97427175, 71719749, 108857232, 105776367, 156552809, 171456131],[3007386, 3007386, 3007386, 3007386, 3007386, 3012947, 3012947, 2785262, 3012947, 3012947, 3913931, 4069676, 2771383, 2771383, 2771383, 2771383, 4069676, 4069676, 4069676, 4069676, 5598285, 3623421, 3730540, 2461823, 2218217]⟩,
⟨54848,112356322830,12985510654,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3465381, 3465381, 3041439, 3465381, 3465381, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3794498, 3794498, 2463824, 2242506]⟩,
⟨50132,115622432064,9620392926,0,61995776,0,61995776,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 110180219, 109245584, 156605541, 171591194],[2976717, 2976717, 2976717, 2976717, 2976717, 2861750, 2861750, 2553791, 2861750, 2861750, 3877929, 3767567, 2745462, 2745462, 2745462, 2745462, 3767567, 3767567, 3767567, 3767567, 5576642, 3577422, 3609918, 2460945, 2216586]⟩,
⟨65075,129089459259,21723531542,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 106716865, 136461808, 136461808, 136461808, 136461808, 106716865, 106716865, 106716865, 106716865, 70873893, 111991375, 108821808, 156388747, 171411765],[3127513, 3127513, 3127513, 3127513, 3127513, 2968314, 2968314, 2650437, 2968314, 2968314, 4025940, 3697840, 2852026, 2852026, 2852026, 2852026, 3697840, 3697840, 3697840, 3697840, 5665617, 3514449, 3624652, 2464555, 2218753]⟩]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 110729376223805399 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 ![5000000000000,1490000000000,0,0] 110729376223805399 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 110729376223805399 ≤ 113259061066110863 := by decide +kernel
end p_30_24_8_0_0_v

namespace p_30_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![376925826051,0,0,10836772],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78321366762,51995419418,0,112198137],
![0,0,7972967677,515198669],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,310485280143,70838653201,1727151104],
![4903369256141,148699135188,0,0],
![514610055979,0,0,0],
![43541313629878,866463842424,61523214691,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023651495,126783388450,22158268810,429427886]
  | some i => match i.val with
    | 1 => ![440467563418,126723316275,17582311819,406659964]
    | 3 => ![415724972652,126895758083,17582311819,431059782]
    | 4 => ![415724972652,126895758083,17582311819,431059782]
    | 5 => ![1397627503661,112470419789,17552304331,566374798]
    | 7 => ![1405530236921,112470419789,17552304331,566374798]
    | 9 => ![1301959440161,112473130731,17567380231,565849886]
    | 10 => ![1529516179641,112848105498,17552304331,566374798]
    | 12 => ![1322711651495,112781067074,18855419304,525209368]
    | 13 => ![1821363115821,112470419789,17552304331,566374798]
    | 15 => ![1461173477481,112470419789,17552304331,566374798]
    | 16 => ![1683761668481,114065392037,18454423831,535008126]
    | 17 => ![1577561924261,112470419789,17552304331,566374798]
    | 18 => ![1634795251495,115648151240,21136890376,457177838]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 113636232, 159667295, 175429710],[5498091, 5498091, 5498091, 5498091, 5498091, 4565562, 4565562, 4096887, 4565562, 4565562, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3665523, 3457259, 2409959, 2170225]⟩,
⟨66736,126722536272,17581236107,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343771, 113636232, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3457259, 2411203, 2170225]⟩,
⟨66736,126722536272,17581236107,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 113636232, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3457259, 2411203, 2170225]⟩,
⟨53888,112356322830,12446006636,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 113402622, 113402622, 128116082, 113402622, 113402622, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816082, 91816082, 91816082, 68298113, 113581567, 113636232, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3465381, 3465381, 3041439, 3465381, 3465381, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3459159, 3457259, 2385543, 2170225]⟩,
⟨49888,112356322830,10355676386,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 113402622, 113402622, 128116082, 113402622, 113402622, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 113636232, 113636232, 161157356, 175429710],[3498768, 3498768, 3498768, 3498768, 3498768, 3465381, 3465381, 3041439, 3465381, 3465381, 4383008, 4330601, 3105916, 3105916, 3105916, 3105916, 4330601, 4330601, 4330601, 4330601, 5876913, 3457259, 3457259, 2385145, 2170225]⟩,
⟨53272,112359125512,13485540288,0,61995776,0,61995776,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 112411774, 113654010, 160844510, 175446461],[3786854, 3786854, 3786854, 3786854, 3786854, 3461479, 3461479, 3099499, 3461479, 3461479, 4649341, 4329571, 3301982, 3301982, 3301982, 3301982, 4329571, 4329571, 4329571, 4329571, 6023314, 3499832, 3456640, 2390355, 2170023]⟩,
⟨58946,112828360149,15920337446,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593941, 118593940, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 115194255, 113636232, 161531868, 175429710],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3041439, 3308044, 3308044, 4095040, 4330601, 2901776, 2901776, 2901776, 2901776, 4330601, 4330601, 4330601, 4330601, 5707156, 3403229, 3457259, 2378909, 2170225]⟩,
⟨51784,112752493185,10727932571,0,61995776,0,61995776,[105816895, 105816895, 105816895, 105816895, 105816895, 114917986, 114917986, 127600377, 114917986, 114917986, 86738140, 94698049, 120213549, 120213549, 120213549, 120213549, 94698049, 94698049, 94698049, 94698049, 67131419, 112665524, 115173299, 160907194, 176517769],[3729131, 3729131, 3729131, 3729131, 3729131, 3412693, 3412693, 3055878, 3412693, 3412693, 4589130, 4185042, 3262697, 3262697, 3262697, 3262697, 4185042, 4185042, 4185042, 4185042, 5993980, 3491009, 3403816, 2389311, 2157084]⟩,
⟨46746,112356322830,8308541003,0,61995776,0,61995776,[128116082, 128116082, 128116082, 128116082, 128116082, 113402622, 113402622, 128116082, 113402622, 113402622, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 113636232, 113636232, 162413421, 175429710],[3041439, 3041439, 3041439, 3041439, 3041439, 3465381, 3465381, 3041439, 3465381, 3465381, 3546660, 4330601, 2505517, 2505517, 2505517, 2505517, 4330601, 4330601, 4330601, 4330601, 5346769, 3457259, 3457259, 2364229, 2170225]⟩,
⟨49416,112356322830,10191805990,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113402622, 113402622, 128116082, 113402622, 113402622, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816082, 91816082, 91816082, 69287740, 113636232, 113636232, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3465381, 3465381, 3041439, 3465381, 3465381, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3457259, 3457259, 2382346, 2170225]⟩,
⟨48940,113954829700,10499116926,0,61995776,0,61995776,[134700894, 134700894, 134700894, 134700894, 134700894, 124689341, 124689341, 134700894, 124689341, 124689341, 104352053, 95061116, 144625312, 144625312, 144625312, 144625312, 95061116, 95061116, 95061116, 95061116, 72754199, 117080310, 114700052, 161997782, 176432065],[2890694, 2890694, 2890694, 2890694, 2890694, 3137382, 3137382, 2890694, 3137382, 3137382, 3780062, 4169695, 2672759, 2672759, 2672759, 2672759, 4169695, 4169695, 4169695, 4169695, 5515939, 3350423, 3420270, 2371150, 2158119]⟩,
⟨54848,112356322830,12985510654,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 113636232, 113636232, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3465381, 3465381, 3041439, 3465381, 3465381, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3457259, 3457259, 2376492, 2170225]⟩,
⟨50132,115622432064,9620392926,0,61995776,0,61995776,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 116481565, 117863713, 161849874, 177297978],[2976717, 2976717, 2976717, 2976717, 2976717, 2861750, 2861750, 2553791, 2861750, 2861750, 3877929, 3767567, 2745462, 2745462, 2745462, 2745462, 3767567, 3767567, 3767567, 3767567, 5576642, 3367187, 3328489, 2373613, 2147661]⟩,
⟨65075,126782608447,22157142601,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 108276617, 136461808, 136461808, 136461808, 136461808, 108276617, 108276617, 108276617, 108276617, 70873893, 115603967, 119032492, 161633080, 177118549],[3127513, 3127513, 3127513, 3127513, 3127513, 2968314, 2968314, 2650437, 2968314, 2968314, 4025940, 3643608, 2852026, 2852026, 2852026, 2852026, 3643608, 3643608, 3643608, 3643608, 5665617, 3391758, 3295765, 2377223, 2149828]⟩]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 112653828001734413 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 ![5000000000000,1490000000000,0,0] 112653828001734413 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 112653828001734413 ≤ 115183512844039877 := by decide +kernel
end p_30_8_8_0_0_v

namespace p_31_0_0_0_0_v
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
![1194246649030,15596197090,11483853369,0],
![0,77888208950,0,555976064],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,222915558851,76038346880,1625757273],
![6100235842149,203530424194,0,0],
![42432093660913,0,0,0],
![0,641280375204,28833804249,0],
![17337171977006,216388698322,24240660151,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973783401,119573284664,18399307206,474351519]
  | some i => match i.val with
    | 1 => ![440467563418,127883484004,17320482739,406659964]
    | 3 => ![415724972652,128038227364,17320482739,431059782]
    | 4 => ![415724972652,128038227364,17320482739,431059782]
    | 5 => ![1397627503661,104838014230,17290475251,504648863]
    | 7 => ![1405530236921,104838014230,17290475251,504648863]
    | 9 => ![1295880185381,105056161794,17596282651,521390295]
    | 10 => ![1529516179641,105184356921,17617437609,496240095]
    | 12 => ![1364572486901,105210971702,20436813261,494939705]
    | 13 => ![1748007503141,104838014230,17290475251,504648863]
    | 15 => ![1461173477481,104838014230,17290475251,504648863]
    | 16 => ![1564901251495,107100647672,19492310861,442992479]
    | 17 => ![1577561924261,104838014230,17290475251,504648863]
    | 18 => ![1729232451495,106962603748,22460192141,440142771]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 127199363, 123599381, 159667295, 175429710],[5498091, 5498091, 5498091, 5498091, 5498091, 4544801, 4544801, 4077593, 4544801, 4544801, 3228079, 4324815, 2265836, 2265836, 2265836, 2265836, 4324815, 4324815, 4324815, 4324815, 5970682, 3067106, 3167899, 2409959, 2170225]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,104736788818,14136281002,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 127199362, 123599381, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 2661672, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343292, 3067106, 3167899, 2385543, 2170225]⟩,
⟨49888,104736788818,12006434241,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 145515745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75070465, 127199362, 123599381, 161157356, 175429710],[3498768, 3498768, 3498768, 3498768, 3498768, 3403816, 3403816, 3094948, 3403816, 3403816, 2653206, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5334778, 3067106, 3167899, 2385145, 2170225]⟩,
⟨53272,104736788818,15092427246,0,61995776,0,61995776,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 127199362, 123960002, 160826147, 175769496],[3805764, 3805764, 3805764, 3805764, 3805764, 3461479, 3461479, 3099499, 3461479, 3461479, 2770674, 3771325, 1942777, 1942777, 1942777, 1942777, 3771325, 3771325, 3771325, 3771325, 5467490, 3067106, 3157803, 2390661, 2166121]⟩,
⟨58946,105164611572,17616391253,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 127563858, 123953560, 161531868, 175763426],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3033568, 3308044, 3308044, 2544893, 3772008, 1916374, 1916374, 1916374, 1916374, 3772008, 3772008, 3772008, 3772008, 5201214, 3056900, 3157983, 2378909, 2166195]⟩,
⟨51784,105110260995,12433077372,0,61995776,0,61995776,[109165759, 109165759, 109165759, 109165759, 109165759, 118159382, 118159382, 131199494, 118159382, 118159382, 143517607, 108634561, 198906282, 198906282, 198906282, 198906282, 108634561, 108634561, 108634561, 108634561, 74432612, 127724522, 127310060, 161033639, 176622421],[3612694, 3612694, 3612694, 3612694, 3612694, 3320210, 3320210, 2967584, 3320210, 3320210, 2697084, 3631163, 1886681, 1886681, 1886681, 1886681, 3631163, 3631163, 3631163, 3631163, 5382332, 3052402, 3064006, 2387206, 2155820]⟩,
⟨46746,104736788818,9951238149,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 162223586, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80404006, 127199362, 123599381, 162191843, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2367390, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4965844, 3067106, 3167899, 2367918, 2170225]⟩,
⟨49416,104736788818,11833046761,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 148230307, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75937018, 127199362, 123599381, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 2600415, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5274837, 3067106, 3167899, 2382346, 2170225]⟩,
⟨48940,107033824414,11938762273,0,61995776,0,61995776,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 129871879, 126196260, 161638751, 177123243],[3123307, 3123307, 3123307, 3123307, 3123307, 2956499, 2956499, 2724282, 2956499, 2956499, 2516146, 3534150, 1785668, 1785668, 1785668, 1785668, 3534150, 3534150, 3534150, 3534150, 5163096, 2996737, 3095191, 2377129, 2149771]⟩,
⟨54848,104736788818,14682976947,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 127199362, 123599381, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2505860, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5149457, 3067106, 3167899, 2376492, 2170225]⟩,
⟨50132,106863652937,11530756317,0,61995776,0,61995776,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 223562123, 223562123, 122100584, 122100584, 122100584, 122100584, 80111611, 129757222, 129696120, 162135131, 177534071],[2810813, 2810813, 2810813, 2810813, 2810813, 2973933, 2973933, 2428126, 2973933, 2973933, 2382643, 3209863, 1668204, 1668204, 1668204, 1668204, 3209863, 3209863, 3209863, 3209863, 4986070, 2999255, 3000597, 2368863, 2144809]⟩,
⟨57995,119572504661,18398219937,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136476, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 128512620, 124875470, 161300664, 176632070],[3374010, 3374010, 3374010, 3374010, 3374010, 3152862, 3152862, 2903810, 3152862, 3152862, 2607076, 3674231, 1852576, 1852576, 1852576, 1852576, 3674231, 3674231, 3674231, 3674231, 5283670, 3030337, 3132171, 2382759, 2155703]⟩]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 113532398143296226 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 ![5000000000000,1490000000000,0,0] 113532398143296226 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 113532398143296226 ≤ 115979093172553900 := by decide +kernel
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
![578808260422,75405329474,774880952,0],
![0,0,9759511893,608729573],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,254251165228,71153775944,459900955],
![5632854796916,184814359471,0,1131667430],
![43065895001329,0,0,149472862],
![0,647591349559,34828975944,0],
![17337171977006,215589131649,24631396168,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733769021,101858777836,17309857633,537226399]
  | some i => match i.val with
    | 1 => ![440467522994,130328854160,16768606487,407869623]
    | 3 => ![440467522994,130328854160,16768606487,407869623]
    | 4 => ![440467522994,130328854160,16768606487,407869623]
    | 5 => ![1071753231741,96621790669,16738598999,524964625]
    | 7 => ![1122591798521,97600926251,17874258241,500771521]
    | 9 => ![1015266781361,96632226485,16824843553,556419414]
    | 10 => ![1172989269395,97459688991,19346350889,478580130]
    | 12 => ![972328869395,96871356630,17409039599,581688927]
    | 13 => ![1377888055401,96621790669,16738598999,515407092]
    | 15 => ![1108680326261,96621790669,16738598999,515407092]
    | 16 => ![1184404673241,96621790669,16738598999,515407092]
    | 17 => ![1197915231841,96621790669,16738598999,515407092]
    | 18 => ![1177697066581,97838248641,19517248065,475964040]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,96513436084,15960503100,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095931, 113095931, 112897832, 98102844, 156469220, 156469220, 156469220, 156469220, 98102844, 98102844, 98102844, 98102844, 70599892, 119449474, 116068829, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3476044, 3476044, 3207734, 3476044, 3476044, 3482932, 4041114, 2463215, 2463215, 2463215, 2463215, 4041114, 4041114, 4041114, 4041114, 5687429, 3284090, 3378743, 2391214, 2170225]⟩,
⟨49888,97493849983,13575603452,0,61995776,0,61995776,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 115377990, 102189093, 159906561, 159906561, 159906561, 159906561, 102189093, 102189093, 102189093, 102189093, 71391617, 120828087, 117408425, 160946501, 176550301],[3655262, 3655262, 3655262, 3655262, 3655262, 3247077, 3247077, 2983637, 3247077, 3247077, 3398085, 3868380, 2405974, 2405974, 2405974, 2405974, 3868380, 3868380, 3868380, 3868380, 5624405, 3245491, 3341236, 2388657, 2156691]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 110142115, 98325873, 152649971, 152649971, 152649971, 152649971, 98325873, 98325873, 98325873, 98325873, 69720201, 119464184, 116141944, 160622315, 175498601],[4061451, 4061451, 4061451, 4061451, 4061451, 3461479, 3461479, 3195063, 3461479, 3461479, 3578746, 4031686, 2526816, 2526816, 2526816, 2526816, 4031686, 4031686, 4031686, 4031686, 5759007, 3283678, 3376695, 2394055, 2169393]⟩,
⟨58946,97352384955,19345304533,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 117836642, 106604546, 163314096, 163314096, 163314096, 163314096, 106604546, 106604546, 106604546, 106604546, 72176477, 120629166, 119112619, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 3227621, 3227621, 2820808, 3227621, 3227621, 3329247, 3701745, 2349230, 2349230, 2349230, 2349230, 3701745, 3701745, 3701745, 3701745, 5561928, 3251061, 3293521, 2386122, 2155169]⟩,
⟨51784,96551296517,14342764675,0,61995776,0,61995776,[93493099, 93493099, 93493099, 93493099, 93493099, 110611688, 110611688, 122818834, 110611688, 110611688, 108047377, 98925993, 149746797, 149746797, 149746797, 149746797, 98925993, 98925993, 98925993, 98925993, 69051511, 119502712, 116859443, 160492616, 176174644],[4245900, 4245900, 4245900, 4245900, 4245900, 3562420, 3562420, 3189753, 3562420, 3562420, 3651579, 4006318, 2575161, 2575161, 2575161, 2575161, 4006318, 4006318, 4006318, 4006318, 5819701, 3282599, 3356607, 2396215, 2161228]⟩,
⟨46746,96513436084,11724112718,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095932, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102844, 98102844, 75367455, 119449474, 116068829, 161717649, 175429710],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 3049373, 4041114, 2149231, 2149231, 2149231, 2149231, 4041114, 4041114, 4041114, 4041114, 5314235, 3284090, 3378743, 2375815, 2170225]⟩,
⟨49416,96513436084,13604349542,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 119449474, 116068829, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3476044, 3476044, 3207734, 3476044, 3476044, 3420296, 4041114, 2421638, 2421638, 2421638, 2421638, 4041114, 4041114, 4041114, 4041114, 5641651, 3284090, 3378743, 2389356, 2170225]⟩,
⟨48940,96513436084,14127118947,0,61995776,0,61995776,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 118393546, 98102845, 164085930, 164085930, 164085930, 164085930, 98102845, 98102845, 98102845, 98102845, 72354255, 119449474, 116068829, 161133213, 175429710],[3448609, 3448609, 3448609, 3448609, 3448609, 3476044, 3476044, 3207734, 3476044, 3476044, 3313654, 4041114, 2336377, 2336377, 2336377, 2336377, 4041114, 4041114, 4041114, 4041114, 5547776, 3284090, 3378743, 2385547, 2170225]⟩,
⟨54848,96513436084,16514960907,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 3295200, 4041114, 2321165, 2321165, 2321165, 2321165, 4041114, 4041114, 4041114, 4041114, 5531027, 3284090, 3378743, 2384868, 2170225]⟩,
⟨50132,97731469999,13522562220,0,61995776,0,61995776,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 118066314, 108099130, 163632408, 163632408, 163632408, 163632408, 108099130, 108099130, 108099130, 108099130, 72249794, 121162218, 119345913, 161112952, 176688064],[3471034, 3471034, 3471034, 3471034, 3471034, 3142759, 3142759, 2813046, 3142759, 3142759, 3322816, 3649779, 2343929, 2343929, 2343929, 2343929, 3649779, 3649779, 3649779, 3649779, 5556091, 3236136, 3286990, 2385885, 2155027]⟩,
⟨51867,101857997833,17308804068,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 111823599, 100071712, 154980400, 154980400, 154980400, 154980400, 100071712, 100071712, 100071712, 100071712, 70256971, 120113728, 116714283, 160726426, 176037871],[3921356, 3921356, 3921356, 3921356, 3921356, 3385001, 3385001, 3095874, 3385001, 3385001, 3520282, 3957886, 2488008, 2488008, 2488008, 2488008, 3957886, 3957886, 3957886, 3957886, 5714726, 3265492, 3360671, 2392322, 2162880]⟩]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 107222446093647148 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 ![5000000000000,1490000000000,0,0] 107222446093647148 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 107222446093647148 ≤ 109597310392063458 := by decide +kernel
end p_31_11_0_0_0_v

namespace p_31_11_1_0_0_v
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
![698615539782,75405329474,774880952,0],
![0,0,9759511893,608729573],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,249789974998,71153775944,437777764],
![5632854796916,189275549700,0,1144244079],
![43065895001329,0,0,159019405],
![0,647165529444,34828975944,0],
![17337171977006,216014951764,24631396168,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033467135921,95722742179,16738598999,547793909]
  | some i => match i.val with
    | 1 => ![440467522994,130328854160,16768606487,407869623]
    | 3 => ![440467522994,130328854160,16768606487,407869623]
    | 4 => ![440467522994,130328854160,16768606487,407869623]
    | 5 => ![1118581337681,95511340603,16738598999,518460461]
    | 7 => ![1207202469395,96607268857,18009755241,490429175]
    | 9 => ![1135074084761,96524676977,16824843553,513670387]
    | 10 => ![1172989269395,99809917560,18802650302,500014839]
    | 12 => ![1045070126801,95634547139,19605067793,543795157]
    | 13 => ![1377888055401,95511340603,16738598999,515407091]
    | 15 => ![1108680326261,95511340603,16738598999,521872911]
    | 16 => ![1184404673241,95511340603,16738598999,515407091]
    | 17 => ![1197915231841,95511340603,16763371210,515407091]
    | 18 => ![1197802869395,96314275957,19056311729,493062687]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 119449474, 116068829, 160934387, 175429710],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 3403563, 4041114, 2410490, 2410490, 2410490, 2410490, 4041114, 4041114, 4041114, 4041114, 5629376, 3284090, 3378743, 2388858, 2170225]⟩,
⟨49888,96500342102,13790845084,0,61995776,0,61995776,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 119505754, 102676494, 165627380, 165627380, 165627380, 165627380, 102676494, 102676494, 102676494, 102676494, 72709298, 120992526, 117568209, 161202076, 176761828],[3378510, 3378510, 3378510, 3378510, 3378510, 3313706, 3313706, 2961919, 3313706, 3313706, 3282514, 3847777, 2310708, 2310708, 2310708, 2310708, 3847777, 3847777, 3847777, 3847777, 5519513, 3240887, 3336762, 2384401, 2154136]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 115986943, 98325873, 160750531, 160750531, 160750531, 160750531, 98325873, 98325873, 98325873, 98325873, 71586010, 119524719, 116141944, 160984205, 175498601],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 3381035, 4031686, 2391920, 2391920, 2391920, 2391920, 4031686, 4031686, 4031686, 4031686, 5608931, 3281983, 3376695, 2388029, 2169393]⟩,
⟨58946,99809137557,18801603946,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 117836642, 105431741, 163314096, 163314096, 163314096, 163314096, 105431741, 105431741, 105431741, 105431741, 72176477, 121922088, 118471463, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 3329247, 3742522, 2349230, 2349230, 2349230, 2349230, 3742522, 3742522, 3742522, 3742522, 5561928, 3214861, 3311473, 2386122, 2155169]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 119449474, 119449474, 160712339, 176356497],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 3528193, 4041114, 2493259, 2493259, 2493259, 2493259, 4041114, 4041114, 4041114, 4041114, 5720508, 3284090, 3284090, 2392556, 2159032]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102845, 98102844, 75367455, 119449474, 116068829, 161717649, 175429710],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 3049373, 4041114, 2149231, 2149231, 2149231, 2149231, 4041114, 4041114, 4041114, 4041114, 5314235, 3284090, 3378743, 2375815, 2170225]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102844, 98102844, 98102844, 71174971, 119449474, 116068829, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 3420296, 4041114, 2421638, 2421638, 2421638, 2421638, 4041114, 4041114, 4041114, 4041114, 5641651, 3284090, 3378743, 2389356, 2170225]⟩,
⟨48940,95402986018,14358104794,0,61995776,0,61995776,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 118393546, 98102844, 164085930, 164085930, 164085930, 164085930, 98102844, 98102844, 98102844, 98102844, 72354255, 119449474, 116068829, 161133213, 175429710],[3448609, 3448609, 3448609, 3448609, 3448609, 3476044, 3476044, 3207734, 3476044, 3476044, 3313654, 4041114, 2336377, 2336377, 2336377, 2336377, 4041114, 4041114, 4041114, 4041114, 5547776, 3284090, 3378743, 2385547, 2170225]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 3295200, 4041114, 2321165, 2321165, 2321165, 2321165, 4041114, 4041114, 4041114, 4041114, 5531027, 3284090, 3378743, 2384868, 2170225]⟩,
⟨50132,96206970642,13855068352,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 117756164, 117756164, 130751776, 117756164, 117756164, 119047185, 106441085, 164991832, 164991832, 164991832, 164991832, 106441085, 106441085, 106441085, 106441085, 72562912, 120580001, 118802356, 161173683, 176738329],[3403816, 3403816, 3403816, 3403816, 3403816, 3331500, 3331500, 2977415, 3331500, 3331500, 3295353, 3707428, 2321291, 2321291, 2321291, 2321291, 3707428, 3707428, 3707428, 3707428, 5531166, 3252437, 3302208, 2384873, 2154420]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 111030027, 98102844, 153880560, 153880560, 153880560, 153880560, 98102845, 98102845, 98102845, 98102845, 70003644, 119449474, 116068829, 160677291, 175429710],[3987474, 3987474, 3987474, 3987474, 3987474, 3700342, 3700342, 3313074, 3700342, 3700342, 3547874, 4041114, 2506323, 2506323, 2506323, 2506323, 4041114, 4041114, 4041114, 4041114, 5734892, 3284090, 3378743, 2393140, 2170225]⟩]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 106436347240892647 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 ![5000000000000,1490000000000,0,0] 106436347240892647 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 106436347240892647 ≤ 108782610530292487 := by decide +kernel
end p_31_11_1_0_0_v

namespace p_31_11_8_0_0_v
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
![4761345822,29125464182,8786673009,129343683],
![0,22877613444,0,559830788],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,459548014456,0,1686556724],
![4903369256141,0,72006661661,0],
![627254003923,0,0,0],
![43428669681935,866100243298,35723810064,0],
![17337171977006,0,24631396168,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733769020,101858777836,17309857633,537226399]
  | some i => match i.val with
    | 1 => ![440467522993,130328854160,16768606487,407869623]
    | 3 => ![440467522993,130328854160,16768606487,407869623]
    | 4 => ![440467522993,130328854160,16768606487,407869623]
    | 5 => ![1071753231740,96543001690,16738598998,524964625]
    | 7 => ![1122591798520,97342482122,17874258168,500771521]
    | 9 => ![1015266781360,96553444288,16824843553,556419414]
    | 10 => ![1172989269394,97463468764,19346350889,478650829]
    | 12 => ![963748879460,97021247588,17539401817,587397443]
    | 13 => ![1377888055400,96625570442,16738598998,515417565]
    | 15 => ![1108680326260,96543000698,16738598998,515417565]
    | 16 => ![1184404673240,96543000698,16738598998,515417565]
    | 17 => ![1197915231840,96543001690,16738598998,515417565]
    | 18 => ![1177697066580,97842028414,18470730344,477001005]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 115013600, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3409369, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 115013600, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3409369, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 115013600, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3409369, 2411203, 2170225]⟩,
⟨53888,96513436084,15960503100,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 84892811, 91816082, 117656041, 117656041, 117656041, 117656041, 91816083, 91816083, 91816083, 91816083, 66542346, 112203008, 115013600, 160792938, 175429710],[3831854, 3831854, 3831854, 3831854, 3831854, 3476044, 3476044, 3207734, 3476044, 3476044, 4698878, 4330601, 3334303, 3334303, 3334303, 3334303, 4330601, 4330601, 4330601, 4330601, 6047448, 3507091, 3409369, 2391214, 2170225]⟩,
⟨49888,97265474978,13625080471,0,61995776,0,61995776,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 112824639, 116353196, 160946501, 176550301],[3655262, 3655262, 3655262, 3655262, 3655262, 3247077, 3247077, 2983637, 3247077, 3247077, 4555009, 4134135, 3238063, 3238063, 3238063, 3238063, 4134135, 4134135, 4134135, 4134135, 5975586, 3485477, 3370781, 2388657, 2156691]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 111512309, 115086715, 160622315, 175498601],[4061451, 4061451, 4061451, 4061451, 4061451, 3461479, 3461479, 3195063, 3461479, 3461479, 4862771, 4326758, 3450285, 3450285, 3450285, 3450285, 4326758, 4326758, 4326758, 4326758, 6127294, 3531106, 3406826, 2394055, 2169393]⟩,
⟨58946,97352384955,19345304533,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 89831621, 96297731, 124500917, 124500917, 124500917, 124500917, 96297731, 96297731, 96297731, 96297731, 68118931, 113440881, 116523531, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 3227621, 3227621, 2820808, 3227621, 3227621, 4430830, 4117420, 3142658, 3142658, 3142658, 3142658, 4117420, 4117420, 4117420, 4117420, 5904348, 3464051, 3366012, 2386122, 2155169]⟩,
⟨51784,96909606440,14262818099,0,61995776,0,61995776,[92668101, 92668101, 92668101, 92668101, 92668101, 110031567, 110031567, 122174691, 110031567, 110031567, 79623779, 94698049, 110353497, 110353497, 110353497, 110353497, 94698049, 94698049, 94698049, 94698049, 64860345, 110882367, 115900916, 160466700, 176153194],[4287568, 4287568, 4287568, 4287568, 4287568, 3582590, 3582590, 3207788, 3582590, 3582590, 5019814, 4185042, 3571397, 3571397, 3571397, 3571397, 4185042, 4185042, 4185042, 4185042, 6208441, 3553008, 3383444, 2396647, 2161487]⟩,
⟨46746,96513436084,11724112718,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 115343839, 115013600, 161717649, 175429710],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 3968202, 4330601, 2810456, 2810456, 2810456, 2810456, 4330601, 4330601, 4330601, 4330601, 5630909, 3399041, 3409369, 2375815, 2170225]⟩,
⟨49416,96513436084,13604349542,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816082, 91816082, 91816082, 67117425, 112654537, 115013600, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3476044, 3476044, 3207734, 3476044, 3476044, 4591737, 4330601, 3264398, 3264398, 3264398, 3264398, 4330601, 4330601, 4330601, 4330601, 5995250, 3491391, 3409369, 2389356, 2170225]⟩,
⟨48940,96513436084,14127118947,0,61995776,0,61995776,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 113580464, 115013600, 161133213, 175429710],[3448609, 3448609, 3448609, 3448609, 3448609, 3476044, 3476044, 3207734, 3476044, 3476044, 4402703, 4330601, 3121048, 3121048, 3121048, 3121048, 4330601, 4330601, 4330601, 4330601, 5888211, 3459198, 3409369, 2385547, 2170225]⟩,
⟨54848,96513436084,16514960907,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816083, 91816082, 91816083, 68507118, 113745670, 115013600, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 4369412, 4330601, 3095471, 3095471, 3095471, 3095471, 4330601, 4330601, 4330601, 4330601, 5869114, 3453454, 3409369, 2384868, 2170225]⟩,
⟨50132,97731469999,13522562220,0,61995776,0,61995776,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 134822241, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 113498446, 117056583, 161112952, 176688064],[3471034, 3471034, 3471034, 3471034, 3471034, 3142759, 3142759, 2888030, 3142759, 3142759, 4419230, 4059526, 3133746, 3133746, 3133746, 3133746, 4059526, 4059526, 4059526, 4059526, 5897693, 3462049, 3351087, 2385885, 2155027]⟩,
⟨51867,101857997833,17308804068,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 111933760, 115659054, 160726426, 176037871],[3921356, 3921356, 3921356, 3921356, 3921356, 3385001, 3385001, 3095874, 3385001, 3385001, 4762767, 4231160, 3375988, 3375988, 3375988, 3375988, 4231160, 4231160, 4231160, 4231160, 6078574, 3516452, 3390216, 2392322, 2162880]⟩]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 104848291671454217 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 ![5000000000000,1490000000000,0,0] 104848291671454217 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 104848291671454217 ≤ 107223155969870527 := by decide +kernel
end p_31_11_8_0_0_v

namespace p_31_11_9_0_0_v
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
![124568625182,26888450275,8786673009,111269481],
![0,25114627352,0,577904990],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,459917265137,0,1665479813],
![4903369256140,0,72727005916,0],
![696724751399,0,0,0],
![43359198934459,865730992617,35003465809,0],
![17337171977006,0,24631396168,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033467135921,95514676759,16738598998,548604772]
  | some i => match i.val with
    | 1 => ![440467522994,130328854160,16768606487,407869623]
    | 3 => ![440467522994,130328854160,16768606487,407869623]
    | 4 => ![440467522994,130328854160,16768606487,407869623]
    | 5 => ![1118581337681,95514676759,16738598998,518787508]
    | 7 => ![1218734933121,96330038933,17712126298,488151692]
    | 9 => ![1135074084761,96524676977,16824843553,513673100]
    | 10 => ![1172989269395,99809917560,18802650302,500014839]
    | 12 => ![1045070126801,95514676759,17572707298,544539980]
    | 13 => ![1377888055401,95514676759,16738598998,515408956]
    | 15 => ![1108680326261,95514676759,16738598998,522255724]
    | 16 => ![1184404673241,95514676759,16738598998,515408956]
    | 17 => ![1197915231841,95514676759,16763371210,515408956]
    | 18 => ![1206824869395,95965302311,17936655598,500345084]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 115863063, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3384504, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 107343770, 115863063, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3384504, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 115863063, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3676043, 3384504, 2411203, 2170225]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 112775603, 115863063, 160934387, 175429710],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 4564890, 4330601, 3245655, 3245655, 3245655, 3245655, 4330601, 4330601, 4330601, 4330601, 5981255, 3487182, 3384504, 2388858, 2170225]⟩,
⟨49888,96219416782,13851707032,0,61995776,0,61995776,[117185997, 117185997, 117185997, 117185997, 117185997, 119171448, 119171448, 129282665, 119171448, 119171448, 92063340, 95317979, 127593938, 127593938, 127593938, 127593938, 95317979, 95317979, 95317979, 95317979, 68831349, 114000243, 117011090, 161236911, 176511407],[3347464, 3347464, 3347464, 3347464, 3347464, 3291874, 3291874, 3009676, 3291874, 3291874, 4318113, 4158836, 3056058, 3056058, 3056058, 3056058, 4158836, 4158836, 4158836, 4158836, 5839684, 3444602, 3352361, 2383821, 2157161]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 87981922, 92039111, 121937352, 121937352, 121937352, 121937352, 92039111, 92039111, 92039111, 92039111, 67528464, 112977268, 115936178, 160984205, 175498601],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 4524253, 4319337, 3214433, 3214433, 3214433, 3214433, 4319337, 4319337, 4319337, 4319337, 5957942, 3480170, 3382457, 2388029, 2169393]⟩,
⟨58946,99809137557,18801603946,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 89831621, 99144979, 124500917, 124500917, 124500917, 124500917, 99144979, 99144979, 99144979, 99144979, 68118931, 113440881, 118265696, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 4430830, 3997061, 3142658, 3142658, 3142658, 3142658, 3997061, 3997061, 3997061, 3997061, 5904348, 3464051, 3317234, 2386122, 2155169]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816083, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 111876735, 115863063, 160712339, 176356497],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 4776298, 4330601, 3384816, 3384816, 3384816, 3384816, 4330601, 4330601, 4330601, 4330601, 6085166, 3518435, 3384504, 2392556, 2159032]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 115863063, 115863063, 161717649, 175429710],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 3968202, 4330601, 2810456, 2810456, 2810456, 2810456, 4330601, 4330601, 4330601, 4330601, 5630909, 3384504, 3384504, 2375815, 2170225]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 112654537, 115863063, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 4591737, 4330601, 3264398, 3264398, 3264398, 3264398, 4330601, 4330601, 4330601, 4330601, 5995250, 3491391, 3384504, 2389356, 2170225]⟩,
⟨48940,95402986018,14358104794,0,61995776,0,61995776,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 90388526, 91816083, 125272752, 125272752, 125272752, 125272752, 91816083, 91816083, 91816083, 91816083, 68296709, 113580464, 115863063, 161133213, 175429710],[3448609, 3448609, 3448609, 3448609, 3448609, 3476044, 3476044, 3207734, 3476044, 3476044, 4402703, 4330601, 3121048, 3121048, 3121048, 3121048, 4330601, 4330601, 4330601, 4330601, 5888211, 3459198, 3384504, 2385547, 2170225]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 113745670, 115863063, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 4369412, 4330601, 3095471, 3095471, 3095471, 3095471, 4330601, 4330601, 4330601, 4330601, 5869114, 3453454, 3384504, 2384868, 2170225]⟩,
⟨50132,95854193842,13932011939,0,61995776,0,61995776,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 130921564, 118366168, 118366168, 91482303, 94896890, 126788658, 126788658, 126788658, 126788658, 94896890, 94896890, 94896890, 94896890, 68645869, 113854611, 116497530, 161200935, 176760884],[3379527, 3379527, 3379527, 3379527, 3379527, 3314421, 3314421, 2973687, 3314421, 3314421, 4347459, 4176637, 3078605, 3078605, 3078605, 3078605, 4176637, 4176637, 4176637, 4176637, 5856520, 3449666, 3366740, 2384420, 2154148]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644892, 83025006, 91816082, 115067381, 115067381, 115067381, 115067381, 91816083, 91816083, 91816083, 91816083, 65946098, 111734857, 115863063, 160677291, 175429710],[3987474, 3987474, 3987474, 3987474, 3987474, 3700342, 3700342, 3313074, 3700342, 3700342, 4809964, 4330601, 3407499, 3407499, 3407499, 3407499, 4330601, 4330601, 4330601, 4330601, 6101567, 3523368, 3384504, 2393140, 2170225]⟩]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 104065576536546469 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 ![5000000000000,1490000000000,0,0] 104065576536546469 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 104065576536546469 ≤ 106411839825946309 := by decide +kernel
end p_31_11_9_0_0_v

namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![462575582244,0,0,401433755],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2304842643,0,0],
![0,0,0,0],
![0,0,0,4794186],
![0,0,0,0],
![0,0,0,0],
![399529043004,38208307681,0,698562383],
![0,22800460205,7170095121,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,460232534134,70766278066,421703218],
![4903369256141,0,0,1206100697],
![44055923685857,0,2450979868,0],
![0,865942196672,36113294075,0],
![17337171977006,0,24096017519,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1252024204706,100552630350,17290475251,575647540]
  | some i => match i.val with
    | 1 => ![440467522996,127883484004,17320482739,406684106]
    | 3 => ![440467522996,127883484004,17320482739,406684106]
    | 4 => ![440467522996,127883484004,17320482739,406684106]
    | 5 => ![1397627372246,100542554039,17290475251,554985924]
    | 7 => ![1405530436566,101525619457,17290475251,554985924]
    | 9 => ![1297204293966,100596288791,17580438151,559820148]
    | 10 => ![1529516379286,101335295221,18489463149,522161540]
    | 12 => ![1380029905240,101545018645,19155979705,530804636]
    | 13 => ![1821676167166,100623612795,17290475251,554985924]
    | 15 => ![1461173346066,100542555031,17290475251,554985924]
    | 16 => ![1677107893186,103377712479,18381499351,524439268]
    | 17 => ![1577562123906,100623612795,17290475251,554985924]
    | 18 => ![1673960305240,106240297929,23804535783,436745036]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353501, 107343770, 115185646, 159592557, 175429710],[5556600, 5556600, 5556600, 5556600, 5556600, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3403470, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 115185646, 159592557, 175429710],[5556600, 5556600, 5556600, 5556600, 5556600, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3403470, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 115185646, 159592557, 175429710],[5556600, 5556600, 5556600, 5556600, 5556600, 5460238, 5460238, 5933660, 5460238, 5460238, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3403470, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 105402942, 105402942, 104926952, 105402942, 105402942, 87674703, 87986220, 146181556, 146181556, 146181556, 146181556, 87986220, 87986220, 87986220, 87986220, 68055868, 113391366, 115185646, 161086499, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3743524, 3743524, 3760074, 3743524, 3743524, 4539769, 4524036, 2638585, 2638585, 2638585, 2638585, 4524036, 4524036, 4524036, 4524036, 5910072, 3465772, 3403470, 2386325, 2170225]⟩,
⟨49888,101508591849,12705817103,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 114326485, 114326485, 105520256, 114326485, 114326485, 88060243, 87986220, 146824374, 146824374, 146824374, 146824374, 87986220, 87986220, 87986220, 87986220, 68178942, 113487998, 115185646, 161110371, 175429710],[3498768, 3498768, 3498768, 3498768, 3498768, 3433259, 3433259, 3739445, 3433259, 3433259, 4520297, 4524036, 2624469, 2624469, 2624469, 2624469, 4524036, 4524036, 4524036, 4524036, 5898901, 3462413, 3403470, 2385928, 2170225]⟩,
⟨53272,100524198058,15980495750,0,61995776,0,61995776,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 88077439, 138013071, 138013071, 138013071, 138013071, 88077439, 88077439, 88077439, 88077439, 66491934, 112163426, 115527582, 160783161, 175751891],[3801286, 3801286, 3801286, 3801286, 3801286, 3739621, 3739621, 4071347, 3739621, 3739621, 4824801, 4519428, 2817961, 2817961, 2817961, 2817961, 4519428, 4519428, 4519428, 4519428, 6052024, 3508467, 3393897, 2391377, 2166334]⟩,
⟨58946,101224297610,18488416793,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 111781769, 111781769, 114828514, 111781769, 111781769, 94108930, 92203378, 156909456, 156909456, 156909456, 156909456, 92203378, 92203378, 92203378, 92203378, 70109827, 115004053, 116568157, 161484883, 176732343],[3202565, 3202565, 3202565, 3202565, 3202565, 3521737, 3521737, 3415804, 3521737, 3521737, 4214797, 4311040, 2455884, 2455884, 2455884, 2455884, 4311040, 4311040, 4311040, 4311040, 5726440, 3409701, 3364762, 2379691, 2154492]⟩,
⟨51784,101434302075,13253262115,0,61995776,0,61995776,[110402355, 110402355, 110402355, 110402355, 110402355, 112252273, 112252273, 103605814, 112252273, 112252273, 86816201, 94698049, 144750161, 144750161, 144750161, 144750161, 94698049, 94698049, 94698049, 94698049, 67781814, 113176189, 116863456, 161033344, 176622177],[3569698, 3569698, 3569698, 3569698, 3569698, 3505378, 3505378, 3808492, 3505378, 3505378, 4584487, 4185042, 2670017, 2670017, 2670017, 2670017, 4185042, 4185042, 4185042, 4185042, 5934946, 3473254, 3356494, 2387211, 2155823]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 105402942, 105402943, 124225675, 105402943, 105402943, 108362015, 87986221, 165271414, 165271414, 165271414, 165271414, 87986221, 87986221, 87986221, 87986221, 74659751, 115566077, 115185646, 162367381, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3743524, 3743524, 3150364, 3743524, 3743524, 3640639, 4524036, 2316635, 2316635, 2316635, 2316635, 4524036, 4524036, 4524036, 4524036, 5364251, 3392819, 3403470, 2364995, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 105402943, 105402943, 109697666, 105402943, 105402943, 90774805, 87986221, 151350411, 151350411, 151350411, 151350411, 87986221, 87986221, 87986221, 87986221, 69045495, 114168381, 115185646, 161278446, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3743524, 3743524, 3594200, 3743524, 3743524, 4383193, 4524036, 2548457, 2548457, 2548457, 2548457, 4524036, 4524036, 4524036, 4524036, 5820247, 3438756, 3403470, 2383129, 2170225]⟩,
⟨48940,103362081394,12702525272,0,61995776,0,61995776,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 125908971, 124196609, 124196609, 101309227, 91910767, 168914636, 168914636, 168914636, 168914636, 91910767, 91910767, 91910767, 91910767, 72408333, 116808750, 116472231, 161930698, 176641959],[2902383, 2902383, 2902383, 2902383, 2902383, 3151178, 3151178, 3103235, 3151178, 3151178, 3905574, 4325819, 2255966, 2255966, 2255966, 2255966, 4325819, 4325819, 4325819, 4325819, 5543471, 3358026, 3367448, 2372267, 2155584]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 105402942, 105402943, 118435549, 105402943, 105402943, 96452852, 87986220, 160817517, 160817517, 160817517, 160817517, 87986220, 87986220, 87986220, 87986220, 70858062, 115566077, 115185646, 161630010, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3743524, 3743524, 3312478, 3743524, 3743524, 4110863, 4524036, 2390805, 2390805, 2390805, 2390805, 4524036, 4524036, 4524036, 4524036, 5666878, 3392819, 3403470, 2377274, 2170225]⟩,
⟨50132,106215690168,11672082447,0,61995776,0,61995776,[133916775, 133916775, 133916775, 133916775, 133916775, 136160703, 136160703, 125672649, 136160703, 136160703, 101155661, 109445858, 168658592, 168658592, 168658592, 168658592, 109445858, 109445858, 109445858, 109445858, 72359311, 116770259, 122867696, 161921190, 177357003],[2907913, 2907913, 2907913, 2907913, 2907913, 2858638, 2858638, 3109851, 2858638, 2858638, 3912066, 3602955, 2260230, 2260230, 2260230, 2260230, 3602955, 3602955, 3602955, 3602955, 5547373, 3359104, 3188385, 2372426, 2146948]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[100161887, 100161887, 100161887, 100161887, 100161887, 101840214, 101840214, 93995765, 101840214, 101840214, 80571404, 87986220, 134338103, 134338103, 134338103, 134338103, 87986220, 87986220, 87986220, 87986220, 65788326, 111610981, 115185646, 160646690, 175429710],[3954074, 3954074, 3954074, 3954074, 3954074, 3883128, 3883128, 4220512, 3883128, 3883128, 4955888, 4524036, 2898661, 2898661, 2898661, 2898661, 4524036, 4524036, 4524036, 4524036, 6115887, 3527675, 3403470, 2393649, 2170225]⟩]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 105564458541609801 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 ![5000000000000,1490000000000,0,0] 105564458541609801 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 105564458541609801 ≤ 107910721831009641 := by decide +kernel
end p_31_13_9_0_0_v

namespace p_31_15_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![505006765871,6905652090,0,0],
![0,0,0,3718080],
![0,674233397,0,0],
![0,0,0,0],
![0,0,0,0],
![326969415278,45163387442,0,133434363],
![0,15483184741,8338890192,584333958],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2572847332752,306306158490,0,436491395],
![4903369256141,153125143362,69179248878,1206487189],
![599019933801,0,3599354503,0],
![43456903752056,866743428955,60647966148,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![783216084641,96016595188,16121680179,562754303]
  | some i => match i.val with
    | 1 => ![440467522994,133062428696,16151687668,407247638]
    | 3 => ![440467522994,133062428696,16151687668,407247638]
    | 4 => ![440467522994,133062428696,16151687668,407247638]
    | 5 => ![757044136341,95797144868,16146039064,604085823]
    | 7 => ![912142766801,97038422204,17060597979,509915343]
    | 9 => ![749396981401,99745165782,16145922946,588435492]
    | 10 => ![828644137841,104528309725,17758429329,539166519]
    | 12 => ![689076367095,95730156630,16613261079,642294439]
    | 13 => ![985519898381,96322570478,16121680179,536862319]
    | 15 => ![796906739881,96068558562,16121680179,552965839]
    | 16 => ![657279205341,97422822704,16121680179,674279555]
    | 17 => ![835221637921,98172972068,16146452391,536862615]
    | 18 => ![679408367095,95714923700,16591508079,652019658]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,133061648693,16150611956,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353501, 107343770, 114668364, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 5038340, 5038340, 5476996, 5038340, 5038340, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3421372, 2411203, 2170225]⟩,
⟨66736,133061648693,16150611956,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343771, 114668364, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 5038340, 5038340, 5476996, 5038340, 5038340, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3421372, 2411203, 2170225]⟩,
⟨66736,133061648693,16150611956,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343770, 114668364, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 5038340, 5038340, 5476996, 5038340, 5038340, 6343344, 5204292, 3724440, 3724440, 3724440, 3724440, 5204292, 5204292, 5204292, 5204292, 6688871, 3676043, 3421372, 2411203, 2170225]⟩,
⟨53888,95681675624,16145016140,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 94748519, 102655789, 102655789, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 110846351, 112388384, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 3936119, 3936119, 4182909, 3848652, 3848652, 5165288, 4524036, 3010357, 3010357, 3010357, 3010357, 4524036, 4524036, 4524036, 4524036, 6213150, 3554261, 3500645, 2396795, 2170225]⟩,
⟨49888,97021549751,13677926418,0,61995776,0,61995776,[112610160, 112610160, 112610160, 112610160, 112610160, 115271601, 115271601, 106392573, 115271601, 115271601, 85087252, 91363623, 141867454, 141867454, 141867454, 141867454, 91363623, 91363623, 91363623, 91363623, 67229892, 112742842, 115775579, 160926294, 176472952],[3492934, 3492934, 3492934, 3492934, 3492934, 3401064, 3401064, 3709115, 3401064, 3401064, 4687314, 4353454, 2733320, 2733320, 2733320, 2733320, 4353454, 4353454, 4353454, 4353454, 5985042, 3488321, 3386953, 2388993, 2157625]⟩,
⟨53272,99744385779,16144890244,0,61995776,0,61995776,[92518092, 92518092, 92518092, 92518092, 92518092, 102033781, 102033781, 94174423, 102033781, 102033781, 77147660, 87986220, 128629634, 128629634, 128629634, 128629634, 87986220, 87986220, 87986220, 87986220, 64695385, 110752847, 114668364, 160434704, 175429710],[4295145, 4295145, 4295145, 4295145, 4295145, 3874946, 3874946, 4211489, 3874946, 3874946, 5191094, 4524036, 3027060, 3027060, 3027060, 3027060, 4524036, 4524036, 4524036, 4524036, 6225376, 3557512, 3421372, 2397179, 2170225]⟩,
⟨58946,104527529722,17757382973,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 108479767, 108479767, 100123893, 108479767, 108479767, 81013741, 93778059, 135075619, 135075619, 135075619, 135075619, 93778059, 93778059, 93778059, 93778059, 65929531, 111721849, 116567104, 160674078, 176324830],[3863622, 3863622, 3863622, 3863622, 3863622, 3636545, 3636545, 3955680, 3636545, 3636545, 4929581, 4231508, 2882466, 2882466, 2882466, 2882466, 4231508, 4231508, 4231508, 4231508, 6103071, 3523820, 3364792, 2393193, 2159414]⟩,
⟨51784,95614159511,14551859905,0,61995776,0,61995776,[85071075, 85071075, 85071075, 85071075, 85071075, 97127255, 97127256, 89645832, 97127255, 97127255, 74204893, 88097870, 123723108, 123723108, 123723108, 123723108, 88097870, 88097870, 88097870, 88097870, 63755984, 110015266, 111960116, 160252499, 175975911],[4688276, 4688276, 4688276, 4688276, 4688276, 4082355, 4082355, 4440214, 4082355, 4082355, 5400459, 4518397, 3164435, 3164435, 3164435, 3164435, 4518397, 4518397, 4518397, 4518397, 6321815, 3583157, 3515536, 2400214, 2163628]⟩,
⟨46746,96304617643,11769131935,0,61995776,0,61995776,[117673570, 117673570, 117673570, 117673570, 117673570, 108927561, 108927561, 111901370, 108927561, 108927561, 88666975, 87986220, 147835990, 147835990, 147835990, 147835990, 87986220, 87986220, 87986220, 87986220, 68372625, 113640071, 114668364, 161147937, 175429710],[3333812, 3333812, 3333812, 3333812, 3333812, 3620975, 3620975, 3517578, 3620975, 3620975, 4489653, 4524036, 2606981, 2606981, 2606981, 2606981, 4524036, 4524036, 4524036, 4524036, 5881321, 3457125, 3421372, 2385302, 2170225]⟩,
⟨49416,95955012284,13724633526,0,61995776,0,61995776,[98383496, 98383496, 98383496, 98383496, 98383496, 105798246, 105798246, 97741222, 105898250, 105898250, 79465436, 87986220, 132494103, 132494103, 132494103, 132494103, 87986220, 87986220, 87986220, 87986220, 65435275, 111333779, 114122210, 160578212, 175429710],[4029251, 4029251, 4029251, 4029251, 4029251, 3729779, 3729779, 4056401, 3726302, 3726302, 5030767, 4524036, 2939155, 2939155, 2939155, 2939155, 4524036, 4524036, 4524036, 4524036, 6149418, 3537313, 3440362, 2394790, 2170225]⟩,
⟨48940,96041113133,14225367324,0,61995776,0,61995776,[81145504, 81145504, 81145504, 81145504, 81145504, 94540861, 94540861, 87258660, 94540861, 94540861, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 109626463, 114668364, 160156453, 175429710],[4921744, 4921744, 4921744, 4921744, 4921744, 4192981, 4192981, 4560782, 4192981, 4192981, 5523942, 4524036, 3236850, 3236850, 3236850, 3236850, 4524036, 4524036, 4524036, 4524036, 6372652, 3596675, 3421372, 2401813, 2170225]⟩,
⟨54848,98172192065,16145426187,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 108927561, 108927561, 100617711, 108927561, 108927561, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 111802279, 114668364, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3620975, 3620975, 3934806, 3620975, 3620975, 4910496, 4524036, 2870717, 2870717, 2870717, 2870717, 4524036, 4524036, 4524036, 4524036, 6093773, 3521024, 3421372, 2392862, 2170225]⟩,
⟨50132,95598811527,13987712969,0,61995776,0,61995776,[83877498, 83877498, 83877498, 83877498, 83877498, 96340857, 96340858, 88920008, 96340857, 96340857, 73733238, 87986220, 122936710, 122936710, 122936710, 122936710, 87986220, 87986220, 87986220, 87986220, 63605421, 109897050, 111862761, 160223296, 175951741],[4759263, 4759263, 4759263, 4759263, 4759263, 4115597, 4115597, 4476873, 4115597, 4115597, 5438004, 4524036, 3186453, 3186453, 3186453, 3186453, 4524036, 4524036, 4524036, 4524036, 6337272, 3587267, 3518921, 2400700, 2163920]⟩,
⟨45067,95902674047,13496909363,0,61995776,0,61995776,[96693273, 96693273, 96693273, 96693273, 96693273, 104784633, 104784633, 96713385, 104784633, 104784633, 78797527, 87986220, 131380486, 131380486, 131380486, 131380486, 87986220, 87986220, 87986220, 87986220, 65222062, 111166373, 113790219, 160536858, 175429710],[4100700, 4100700, 4100700, 4100700, 4100700, 3765022, 3765022, 4099850, 3765022, 3765022, 5076968, 4524036, 2963609, 2963609, 2963609, 2963609, 4524036, 4524036, 4524036, 4524036, 6171307, 3543134, 3451905, 2395478, 2170225]⟩]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 100192185852807395 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 ![5000000000000,1490000000000,0,0] 100192185852807395 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 100192185852807395 ≤ 102538449142207235 := by decide +kernel
end p_31_15_11_0_0_v

namespace p_31_15_15_0_0_v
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
![570362486472,37454553284,0,0],
![0,13623770104,4043441536,720074792],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,458854039653,0,1471788455],
![4903369256140,0,75586686385,0],
![599019933801,0,0,0],
![43456903752056,867455844967,35679329117,0],
![17337171977006,0,24968637031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![757845301542,90683813879,17609045831,614530342]
  | some i => match i.val with
    | 1 => ![440467522995,126471894021,17639053319,407247638]
    | 3 => ![440467522995,126471894021,17639053319,407247638]
    | 4 => ![440467522995,126471894021,17639053319,407247638]
    | 5 => ![757044136342,90346140647,17609045831,678150694]
    | 7 => ![940694043322,93917703564,18348751331,539169430]
    | 9 => ![729646934982,92689783491,17633288597,634986991]
    | 10 => ![828644137842,96821824019,19463941232,566231075]
    | 12 => ![687904367096,89857100473,19312671442,770279958]
    | 13 => ![1038634833722,91510075496,17609045831,562778598]
    | 15 => ![840442785182,91510075496,17609045831,562778598]
    | 16 => ![664404609722,90958517983,17609045831,688949956]
    | 17 => ![835221637922,91510075496,17633818042,562778894]
    | 18 => ![681565766942,89812239705,20038501086,778739606]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3421372, 2411203, 2170225]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3421372, 2411203, 2170225]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3676043, 3421372, 2411203, 2170225]⟩,
⟨53888,90228769582,17354658001,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 110755370, 110755370, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 4168742, 4168742, 5502460, 3798494, 3798494, 5324960, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6213150, 3557424, 3557424, 2396795, 2170225]⟩,
⟨49888,93904858148,14353151850,0,61995776,0,61995776,[116135011, 116135011, 116135011, 116135011, 116135011, 115173299, 115173299, 86711066, 123475667, 123475667, 84171816, 80546012, 151295887, 151295887, 151295887, 151295887, 80546012, 80546012, 80546012, 80546012, 67674533, 113091957, 115540658, 161012536, 176251605],[3376890, 3376890, 3376890, 3376890, 3376890, 3403816, 3403816, 4590740, 3171363, 3171363, 4741759, 4957398, 2549365, 2549365, 2549365, 2549365, 4957398, 4957398, 4957398, 4957398, 5944684, 3476183, 3393531, 2387557, 2160299]⟩,
⟨53272,92689003488,17632255895,0,61995776,0,61995776,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 110511352, 114668364, 160375047, 175429710],[4418294, 4418294, 4418294, 4418294, 4418294, 4290448, 4290448, 5666190, 3922304, 3922304, 5426653, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6256952, 3565908, 3421372, 2398173, 2170225]⟩,
⟨58946,96821044016,19462894876,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 111721849, 116824352, 160674078, 176324830],[3863622, 3863622, 3863622, 3863622, 3863622, 3825881, 3825881, 5111460, 3531644, 3531644, 5083339, 4724516, 2426881, 2426881, 2426881, 2426881, 4724516, 4724516, 4724516, 4724516, 6103071, 3523820, 3357589, 2393193, 2159414]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 107630676, 107630676, 160248958, 175972981],[4696883, 4696883, 4696883, 4696883, 4696883, 4515840, 4515840, 5939392, 4110947, 4110947, 5588760, 4751101, 2447280, 2447280, 2447280, 2447280, 4751101, 4751101, 4751101, 4751101, 6323689, 3666067, 3666067, 2400273, 2163664]⟩,
⟨46746,91495751294,12805876573,0,61995776,0,61995776,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 114289541, 114668364, 161308376, 175429710],[3038348, 3038348, 3038348, 3038348, 3038348, 3796156, 3796156, 4217067, 3297309, 3297309, 4475364, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5806241, 3434544, 3421372, 2382631, 2170225]⟩,
⟨49416,91495751294,14685154331,0,61995776,0,61995776,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 111866122, 114668364, 160709717, 175429710],[3802046, 3802046, 3802046, 3802046, 3802046, 3796156, 3796156, 5050186, 3487787, 3487787, 5043522, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6086393, 3518804, 3421372, 2392600, 2170225]⟩,
⟨48940,90845650733,15306080741,0,61995776,0,61995776,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 109713590, 114668364, 160177976, 175429710],[4869427, 4869427, 4869427, 4869427, 4869427, 4654664, 4654664, 6099524, 4223399, 4223399, 5680020, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6361260, 3593646, 3421372, 2401455, 2170225]⟩,
⟨54848,91495751294,17632791838,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 111802279, 114668364, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3796156, 3796156, 5077301, 3507195, 3507195, 5061142, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6093773, 3521024, 3421372, 2392862, 2170225]⟩,
⟨50132,89690933115,15276270938,0,61995776,0,61995776,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 107343770, 107343770, 160229813, 175957134],[4743422, 4743422, 4743422, 4743422, 4743422, 4550064, 4550064, 5982584, 4139591, 4139591, 5613376, 4595821, 2458565, 2458565, 2458565, 2458565, 4595821, 4595821, 4595821, 4595821, 6333823, 3676043, 3676043, 2400591, 2163855]⟩,
⟨45067,90568939410,14514754896,0,61995776,0,61995776,[93561094, 93561094, 93561094, 93561094, 93561094, 95625648, 95625648, 72983684, 103928017, 103928017, 75251496, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64826954, 110856150, 112913132, 160460223, 175429710],[4242466, 4242466, 4242466, 4242466, 4242466, 4145831, 4145831, 5497671, 3794872, 3794872, 5322256, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6211869, 3553920, 3482400, 2396754, 2170225]⟩]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 98603603027208599 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 ![5000000000000,1490000000000,0,0] 98603603027208599 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 98603603027208599 ≤ 100949866316608439 := by decide +kernel
end p_31_15_15_0_0_v

namespace p_31_15_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136637451661,0,0,0],
![0,0,0,146685459],
![77660354760,22920858880,0,0],
![0,0,0,0],
![0,0,0,0],
![1116180037232,18239197317,5791161372,609384763],
![0,57413876722,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814000,260327847338,0,274082747],
![5632854796916,178226805424,75026560584,1272260431],
![0,0,0,0],
![43065895001329,863180481207,34491735081,0],
![17337171977006,0,24968637031,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750448096902,91082956353,17609045832,618531167]
  | some i => match i.val with
    | 1 => ![440467522995,126471894021,17639053319,407247638]
    | 3 => ![440467522995,126471894021,17639053319,407247638]
    | 4 => ![440467522995,126471894021,17639053319,407247638]
    | 5 => ![757044136342,91082955361,17609045832,614119583]
    | 7 => ![932904201522,93739678058,18550009332,536418848]
    | 9 => ![729646934982,92689783491,17633288597,634986991]
    | 10 => ![828644137842,96821824019,19463941232,566231075]
    | 12 => ![687904367096,89844436957,19312737026,668345007]
    | 13 => ![1038634833722,91510075496,17609045832,562764512]
    | 15 => ![840442785182,91510075496,17609045832,562764512]
    | 16 => ![664404609722,91137372983,17609045832,688949956]
    | 17 => ![835221637922,91510075496,17633818042,562764512]
    | 18 => ![681565766942,89844838223,20476371054,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 119449474, 116068829, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3284090, 3378743, 2411203, 2170225]⟩,
⟨53888,91040126006,17174671277,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68872021, 119449474, 116068829, 160457803, 175429710],[4247463, 4247463, 4247463, 4247463, 4247463, 4149452, 4149452, 5502460, 3798494, 3798494, 3883127, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5835993, 3284090, 3378743, 2396795, 2170225]⟩,
⟨49888,93726725779,14391743896,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 110419630, 87556723, 164464656, 164464656, 164464656, 164464656, 87556723, 87556723, 87556723, 87556723, 71610764, 120591420, 117178455, 160989006, 176475225],[3403816, 3403816, 3403816, 3403816, 3403816, 3432771, 3432771, 4625522, 3194680, 3194680, 3569097, 4545728, 2330070, 2330070, 2330070, 2330070, 4545728, 4545728, 4545728, 4545728, 5606960, 3252117, 3347675, 2387949, 2157598]⟩,
⟨53272,92689003488,17632255895,0,61995776,0,61995776,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68445357, 119449474, 116068829, 160375047, 175429710],[4418294, 4418294, 4418294, 4418294, 4418294, 4290448, 4290448, 5666190, 3922304, 3922304, 3939626, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5874719, 3284090, 3378743, 2398173, 2170225]⟩,
⟨58946,96821044016,19462894876,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 121668258, 118224817, 160674078, 176324830],[3863622, 3863622, 3863622, 3863622, 3863622, 3825881, 3825881, 5111460, 3531644, 3531644, 3745946, 4384521, 2230248, 2230248, 2230248, 2230248, 4384521, 4384521, 4384521, 4384521, 5736211, 3221968, 3318378, 2393193, 2159414]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 119513075, 118078274, 160248958, 175972981],[4696883, 4696883, 4696883, 4696883, 4696883, 4515840, 4515840, 5939392, 4110947, 4110947, 4025711, 4414517, 2244214, 2244214, 2244214, 2244214, 4414517, 4414517, 4414517, 4414517, 5933725, 3282309, 3322481, 2400273, 2163664]⟩,
⟨46746,91495751294,12805876573,0,61995776,0,61995776,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 119449474, 116068829, 161308376, 175429710],[3038348, 3038348, 3038348, 3038348, 3038348, 3796156, 3796156, 4217067, 3297309, 3297309, 3392493, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5475886, 3284090, 3378743, 2382631, 2170225]⟩,
⟨49416,91495751294,14685154331,0,61995776,0,61995776,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70170826, 119449474, 116068829, 160709717, 175429710],[3802046, 3802046, 3802046, 3802046, 3802046, 3796156, 3796156, 5050186, 3487787, 3487787, 3725933, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5721584, 3284090, 3378743, 2392600, 2170225]⟩,
⟨48940,91040126006,15265627742,0,61995776,0,61995776,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 119449474, 116068829, 160177976, 175429710],[4869427, 4869427, 4869427, 4869427, 4869427, 4654664, 4654664, 6099524, 4223399, 4223399, 4074173, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5966942, 3284090, 3378743, 2401455, 2170225]⟩,
⟨54848,91495751294,17632791838,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 119449474, 116068829, 160693946, 175429710],[3829294, 3829294, 3829294, 3829294, 3829294, 3796156, 3796156, 5077301, 3507195, 3507195, 3734789, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5728057, 3284090, 3378743, 2392862, 2170225]⟩,
⟨50132,89690933115,15276270938,0,61995776,0,61995776,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 119449474, 119449475, 160229813, 175957134],[4743422, 4743422, 4743422, 4743422, 4743422, 4550064, 4550064, 5982584, 4139591, 4139591, 4038782, 4428816, 2145423, 2145423, 2145423, 2145423, 4428816, 4428816, 4428816, 4428816, 5942684, 3284090, 3284090, 2400591, 2163855]⟩,
⟨45067,91040126006,14424837567,0,61995776,0,61995776,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68769300, 119449474, 116068829, 160437879, 175429710],[4288591, 4288591, 4288591, 4288591, 4288591, 4179260, 4179260, 5541879, 3828301, 3828301, 3896729, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5845316, 3284090, 3378743, 2397127, 2170225]⟩]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 100825350035725690 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 ![5000000000000,1490000000000,0,0] 100825350035725690 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 100825350035725690 ≤ 103171613325125530 := by decide +kernel
end p_31_15_7_0_0_v

namespace p_31_16_0_0_0_v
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
![1194246649030,93484406040,11483853369,0],
![0,0,0,555976064],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,222915558851,0,1573465966],
![4478572147332,167282380597,72754242144,0],
![0,0,0,144203848],
![42317568607083,690695879201,27979937696,0],
![16790647291951,203221237921,23242526214,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973649068,119573284664,18399307206,474388466]
  | some i => match i.val with
    | 1 => ![440467429085,127883484004,17320482739,406659964]
    | 3 => ![415725206354,128038227364,17320482739,431059782]
    | 4 => ![415725206354,128038227364,17320482739,431059782]
    | 5 => ![1397627369328,104828180805,17290475777,504685810]
    | 7 => ![1405530433648,104828180805,17290475777,504685810]
    | 9 => ![1295880051048,105067834314,17596282277,521390295]
    | 10 => ![1529516376368,105194399275,17617437609,496277042]
    | 12 => ![1366583085197,105117442313,18737263419,494173575]
    | 13 => ![1821676164248,104828180805,17290475777,504685810]
    | 15 => ![1461173343148,104828180805,17290475777,504685810]
    | 16 => ![1564901085197,107513182089,19492300137,443029426]
    | 17 => ![1577562120988,104828180805,17290475777,504685810]
    | 18 => ![1729232294088,106953321955,22460178459,441005074]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 154422962, 169722927],[5498091, 5498091, 5498091, 5498091, 5498091, 4544801, 4544801, 4077593, 4544801, 4544801, 3228079, 4324815, 2265836, 2265836, 2265836, 2265836, 4324815, 4324815, 4324815, 4324815, 5970682, 3178695, 3276330, 2497291, 2242506]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999002, 70999001, 70999002, 70999002, 70999002, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,104736788818,14136281002,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 123213798, 119726616, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 2661672, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343292, 3178695, 3276330, 2472875, 2242506]⟩,
⟨49888,104736788818,12006434241,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204921, 115173299, 115173299, 145515745, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75070465, 123213798, 119726616, 155913024, 169722927],[3498768, 3498768, 3498768, 3498768, 3498768, 3403816, 3403816, 3094948, 3403816, 3403816, 2653206, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5334778, 3178695, 3276330, 2472477, 2242506]⟩,
⟨53272,104736788818,15092427246,0,61995776,0,61995776,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 123213799, 120087237, 155581814, 170062712],[3805764, 3805764, 3805764, 3805764, 3805764, 3461479, 3461479, 3099499, 3461479, 3461479, 2770674, 3771325, 1942777, 1942777, 1942777, 1942777, 3771325, 3771325, 3771325, 3771325, 5467490, 3178695, 3266234, 2477993, 2236848]⟩,
⟨58946,105164611572,17616391253,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 123578294, 120080795, 156287536, 170056643],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3033568, 3308044, 3308044, 2544893, 3772008, 1916374, 1916374, 1916374, 1916374, 3772008, 3772008, 3772008, 3772008, 5201214, 3168490, 3266414, 2466241, 2236949]⟩,
⟨51784,105026300271,12451810798,0,61995776,0,61995776,[109326599, 109326599, 109326599, 109326599, 109326599, 117488077, 117488077, 131350433, 117488077, 117488077, 143615690, 108708804, 199042219, 199042219, 199042219, 199042219, 108708804, 108708804, 108708804, 108708804, 74463922, 123501734, 121433125, 155795379, 170920664],[3607101, 3607101, 3607101, 3607101, 3607101, 3339006, 3339006, 2964269, 3339006, 3339006, 2694930, 3628582, 1885040, 1885040, 1885040, 1885040, 3628582, 3628582, 3628582, 3628582, 5379839, 3170633, 3228551, 2474436, 2224684]⟩,
⟨46746,104736788818,9951238149,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 165817517, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 81551274, 123213798, 119726616, 157170034, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2307541, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4897612, 3178695, 3276330, 2451545, 2242506]⟩,
⟨49416,104736788818,11833046761,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213798, 119726616, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 2600415, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5274837, 3178695, 3276330, 2469678, 2242506]⟩,
⟨48940,107423929380,11857616142,0,61995776,0,61995776,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 125886315, 122323495, 156394419, 171416459],[3123307, 3123307, 3123307, 3123307, 3123307, 2956499, 2956499, 2724282, 2956499, 2956499, 2516146, 3534150, 1785668, 1785668, 1785668, 1785668, 3534150, 3534150, 3534150, 3534150, 5163096, 3103869, 3203622, 2464461, 2218696]⟩,
⟨54848,104736788818,14682976947,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 123213798, 119726616, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2505860, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5149457, 3178695, 3276330, 2463824, 2242506]⟩,
⟨50132,106863652937,11530756317,0,61995776,0,61995776,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 223562123, 223562123, 122100584, 122100584, 122100584, 122100584, 80111611, 125329088, 125823355, 156890798, 171827287],[2810813, 2810813, 2810813, 2810813, 2810813, 2973933, 2973933, 2428126, 2973933, 2973933, 2382643, 3209863, 1668204, 1668204, 1668204, 1668204, 3209863, 3209863, 3209863, 3209863, 4986070, 3119470, 3105632, 2456195, 2213734]⟩,
⟨57995,119572504661,18398219937,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136476, 134103638, 124136476, 124136475, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 124527056, 121002705, 156056331, 170925287],[3374010, 3374010, 3374010, 3374010, 3374010, 3152862, 3152862, 2903810, 3152862, 3152862, 2607076, 3674231, 1852576, 1852576, 1852576, 1852576, 3674231, 3674231, 3674231, 3674231, 5283670, 3141926, 3240602, 2470091, 2224628]⟩]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 111502241123959898 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 ![5000000000000,1490000000000,0,0] 111502241123959898 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 111502241123959898 ≤ 113948936153217572 := by decide +kernel
end p_31_16_0_0_0_v

namespace p_31_17_0_0_0_v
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
![1270118630860,93400359322,11483853369,0],
![0,0,0,558759517],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,218690428700,0,1568292042],
![4478572147332,171507510747,72754242144,0],
![0,0,0,149377773],
![42317568607083,690120457135,27979937696,0],
![16790647291951,203796659987,23242526214,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406219038448,100603050656,17565122724,500980835]
  | some i => match i.val with
    | 1 => ![440467756696,128038227365,17320482739,406668675]
    | 3 => ![440467756696,128038227365,17320482739,406668675]
    | 4 => ![440467756696,128038227365,17320482739,406668675]
    | 5 => ![1397627369328,100645775151,17290475777,503388055]
    | 7 => ![1413258036168,100662562894,18065796977,499008735]
    | 9 => ![1371752050788,100842007211,17290475777,512299579]
    | 10 => ![1529516376368,101549218768,18437614117,470529748]
    | 12 => ![1400678285197,100843385988,19087280507,502533355]
    | 13 => ![1821676164248,100603050656,17290475777,501902356]
    | 15 => ![1461173343148,100603053656,17290475777,501902356]
    | 16 => ![1603035885197,102827604986,19114671649,450818836]
    | 17 => ![1577562120988,100603050656,17290475777,501902356]
    | 18 => ![1749596787868,103347339242,22669235899,429473599]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204920, 115264388, 115264388, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 123213799, 119726616, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3401266, 3401266, 3094948, 3401266, 3401266, 2661672, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343292, 3178695, 3276330, 2472875, 2242506]⟩,
⟨49888,100571182145,12908905169,0,61995776,0,61995776,[113060591, 113060591, 113060591, 113060591, 113060591, 116321209, 116321209, 129158460, 116321209, 116321209, 145892737, 106292262, 199657087, 199657087, 199657087, 199657087, 106292262, 106292262, 106292262, 106292262, 75190810, 123272998, 120640910, 155936366, 170584395],[3477273, 3477273, 3477273, 3477273, 3477273, 3371676, 3371676, 3012404, 3371676, 3371676, 2644927, 3712603, 1877613, 1877613, 1877613, 1877613, 3712603, 3712603, 3712603, 3712603, 5326454, 3177038, 3250732, 2472089, 2228746]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 123213799, 119726616, 155810993, 169722927],[3592723, 3592723, 3592723, 3592723, 3592723, 3461479, 3461479, 3099499, 3461479, 3461479, 2689392, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5373431, 3178695, 3276330, 2474176, 2242506]⟩,
⟨58946,101458581418,18436567761,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 151564432, 107533987, 201989516, 201989516, 201989516, 201989516, 107533987, 107533987, 107533987, 107533987, 77001350, 124155568, 121047984, 156287536, 170967950],[3202565, 3202565, 3202565, 3202565, 3202565, 3173023, 3173023, 2897655, 3173023, 3173023, 2544893, 3669429, 1849443, 1849443, 1849443, 1849443, 3669429, 3669429, 3669429, 3669429, 5201214, 3152327, 3239334, 2466241, 2224113]⟩,
⟨51784,100752192454,13405455302,0,61995776,0,61995776,[112054214, 112054214, 112054214, 112054214, 112054214, 115470654, 115470654, 128214037, 115470654, 115470654, 145279032, 109967858, 201347505, 201347505, 201347505, 201347505, 109967858, 109967858, 109967858, 109967858, 74994901, 123453023, 121845881, 155898367, 171005902],[3512264, 3512264, 3512264, 3512264, 3512264, 3395491, 3395491, 3038696, 3395491, 3395491, 2658404, 3584805, 1857197, 1857197, 1857197, 1857197, 3584805, 3584805, 3584805, 3584805, 5340005, 3171997, 3216994, 2472721, 2223655]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115845292, 115845292, 126204920, 115845292, 115845292, 165817517, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 81551274, 123213798, 119726616, 157170034, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3385001, 3385001, 3094948, 3385001, 3385001, 2307541, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4897612, 3178695, 3276330, 2451545, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204921, 115845292, 115845292, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213799, 119726616, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3385001, 3385001, 3094948, 3385001, 3385001, 2600415, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5274837, 3178695, 3276330, 2469678, 2242506]⟩,
⟨48940,102738004640,12832340112,0,61995776,0,61995776,[128242810, 128242810, 128242810, 128242810, 128242810, 129152700, 129152700, 139522624, 129152700, 129152700, 155151091, 110066378, 206746303, 206746303, 206746303, 206746303, 110066378, 110066378, 110066378, 110066378, 78146297, 125428028, 121878179, 156509608, 171511796],[3037891, 3037891, 3037891, 3037891, 3037891, 3012530, 3012530, 2784812, 3012530, 3012530, 2485166, 3581380, 1806679, 1806679, 1806679, 1806679, 3581380, 3581380, 3581380, 3581380, 5122015, 3116700, 3216090, 2462543, 2217545]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115845292, 115845292, 126204920, 115845292, 115845292, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 123213798, 119726616, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3385001, 3385001, 3094948, 3385001, 3385001, 2505860, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5149457, 3178695, 3276330, 2463824, 2242506]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 134193185, 134193185, 154409122, 134193185, 134193185, 162301109, 122852590, 224939022, 224939022, 224939022, 224939022, 122852590, 122852590, 122852590, 122852590, 80428753, 125945345, 126069885, 156952311, 171878198],[2775038, 2775038, 2775038, 2775038, 2775038, 2901844, 2901844, 2497521, 2901844, 2901844, 2366099, 3188808, 1656865, 1656865, 1656865, 1656865, 3188808, 3188808, 3188808, 3188808, 4964372, 3102216, 3098729, 2455170, 2213119]⟩,
⟨51867,100511658668,17564069159,0,61995776,0,61995776,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845292, 145549346, 104405257, 196112578, 196112578, 196112578, 196112578, 104405257, 104405257, 104405257, 104405257, 75081191, 123213798, 120022292, 155915104, 170001520],[3496852, 3496852, 3496852, 3496852, 3496852, 3385001, 3385001, 3043706, 3385001, 3385001, 2652468, 3778213, 1920423, 1920423, 1920423, 1920423, 3778213, 3778213, 3778213, 3778213, 5334036, 3178695, 3268052, 2472443, 2237867]⟩]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 109495894721445425 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 ![5000000000000,1490000000000,0,0] 109495894721445425 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 109495894721445425 ≤ 111870759019861735 := by decide +kernel
end p_31_17_0_0_0_v

namespace p_31_17_17_0_0_v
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
![1270118630860,93517476918,3512199751,549163647],
![0,0,7971653618,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,219477995866,72754242144,432367248],
![4478572147332,170719943581,0,1142589325],
![0,0,0,142713242],
![40230093928486,893917117122,45046693585,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312513229665,100654103227,17290475802,547651303]
  | some i => match i.val with
    | 1 => ![440467767739,127883484004,17320482739,406653781]
    | 3 => ![440467767739,127883484004,17320482739,406653781]
    | 4 => ![440467767739,127883484004,17320482739,406653781]
    | 5 => ![1397627431425,100603050656,17290475802,518037687]
    | 7 => ![1446253524225,100700336264,18034291602,502031275]
    | 9 => ![1414120178505,100603050656,17290475802,512299579]
    | 10 => ![1529516438465,101403926068,18469799459,479225042]
    | 12 => ![1399937607979,100762526286,18644714373,517234047]
    | 13 => ![1577561852025,100603050656,17290475802,511498226]
    | 15 => ![1461173405245,100603050656,17290475802,511498226]
    | 16 => ![1624330807979,102570483876,18903798513,466319330]
    | 17 => ![1577561852025,100603050656,17290475802,511498226]
    | 18 => ![1749596849965,103347339242,22234273781,432109588]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 143063266, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74287575, 123213798, 119726616, 149455748, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3500250, 3500250, 3134166, 3500250, 3500250, 2707061, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5393877, 3178695, 3276330, 2580008, 2356776]⟩,
⟨49888,100609040920,12900703136,0,61995776,0,61995776,[115700233, 115700233, 115700233, 115700233, 115700233, 115687498, 115687498, 128454812, 115687498, 115687498, 145435493, 106178934, 199444213, 199444213, 199444213, 199444213, 106178934, 106178934, 106178934, 106178934, 75044847, 123310651, 120603757, 149602628, 163687422],[3389063, 3389063, 3389063, 3389063, 3389063, 3389419, 3389419, 3031955, 3389419, 3389419, 2654968, 3716543, 1880184, 1880184, 1880184, 1880184, 3716543, 3716543, 3716543, 3716543, 5336550, 3175983, 3251772, 2577562, 2343013]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 123213798, 119726616, 149505566, 162860960],[3474875, 3474875, 3474875, 3474875, 3474875, 3461479, 3461479, 3099499, 3461479, 3461479, 2689392, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5373431, 3178695, 3276330, 2579178, 2356776]⟩,
⟨58946,101313149496,18468753103,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 149497494, 107649762, 202206984, 202206984, 202206984, 202206984, 107649762, 107649762, 107649762, 107649762, 76341534, 124010928, 121085939, 149854132, 164141744],[3202565, 3202565, 3202565, 3202565, 3202565, 3231797, 3231797, 2892496, 3231797, 3231797, 2579313, 3665404, 1846816, 1846816, 1846816, 1846816, 3665404, 3665404, 3665404, 3665404, 5246855, 3156377, 3238272, 2573374, 2335447]⟩,
⟨51784,100671277533,13423509144,0,61995776,0,61995776,[111994953, 111994953, 111994953, 111994953, 111994953, 112555923, 112555923, 124977635, 112555923, 112555923, 143175956, 108375951, 198432774, 198432774, 198432774, 198432774, 108375951, 108375951, 108375951, 108375951, 74323549, 123372549, 121324006, 149462726, 164036163],[3514325, 3514325, 3514325, 3514325, 3514325, 3494820, 3494820, 3129310, 3494820, 3494820, 2704586, 3640155, 1892400, 1892400, 1892400, 1892400, 3640155, 3640155, 3640155, 3640155, 5391014, 3174250, 3231606, 2579892, 2337206]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 123213798, 119726616, 149999258, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3449864, 3449864, 3094948, 3449864, 3449864, 2540280, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5195098, 3178695, 3276330, 2570957, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 146163368, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75277202, 123213798, 119726616, 149647695, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3449864, 3449864, 3094948, 3449864, 3449864, 2638984, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5320478, 3178695, 3276330, 2576812, 2356776]⟩,
⟨48940,102480689670,12885864461,0,61995776,0,61995776,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 154123034, 109307839, 202924354, 202924354, 205321482, 205321482, 109307839, 109307839, 109307839, 109307839, 77818117, 125172114, 121629507, 150140528, 164597146],[2995101, 2995101, 2995101, 2995101, 2995101, 3052308, 3052308, 2818612, 3052308, 3052308, 2502285, 3607754, 1838152, 1838152, 1818412, 1818412, 3607754, 3607754, 3607754, 3607754, 5144716, 3123865, 3223053, 2568605, 2327864]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 123213798, 119726616, 149999258, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3449864, 3449864, 3094948, 3449864, 3449864, 2540280, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5195098, 3178695, 3276330, 2570957, 2356776]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 133646799, 133646799, 151228333, 133646799, 133646799, 160234170, 121288036, 222074376, 222074376, 222074376, 222074376, 121288036, 121288036, 121288036, 121288036, 79768937, 125945345, 125556977, 150518907, 164910311],[2775038, 2775038, 2775038, 2775038, 2775038, 2913842, 2913842, 2550490, 2913842, 2913842, 2400519, 3232613, 1680455, 1680455, 1680455, 1680455, 3232613, 3232613, 3232613, 3232613, 5009773, 3102216, 3113090, 2562304, 2322649]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 138910946, 103503336, 192521743, 192521743, 192521743, 192521743, 103503336, 103503336, 103503336, 103503336, 72962056, 123213798, 119726616, 149198652, 162860960],[3757498, 3757498, 3757498, 3757498, 3757498, 3700342, 3700342, 3313074, 3700342, 3700342, 2798244, 3812824, 1963792, 1963792, 1963792, 1963792, 3812824, 3812824, 3812824, 3812824, 5499393, 3178695, 3276330, 2584289, 2356776]⟩]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 107099950541690367 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 ![5000000000000,1490000000000,0,0] 107099950541690367 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 107099950541690367 ≤ 109446213831090207 := by decide +kernel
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
![1126766079790,93536278812,4437200263,0],
![0,0,7598529358,545290561],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,222333120306,0,466240464],
![4478572147332,167864819141,72754242144,1103380521],
![0,0,0,148048830],
![42317568607083,691228747822,51222463910,0],
![16790647291951,202688369300,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733634688,101858777836,17309857633,537226399]
  | some i => match i.val with
    | 1 => ![440467756696,130328854160,16768606487,407869623]
    | 3 => ![440467756696,130328854160,16768606487,407869623]
    | 4 => ![440467756696,130328854160,16768606487,407869623]
    | 5 => ![1071753428468,96604828073,16738599525,524964625]
    | 7 => ![1122748303097,97984922181,17870206093,500699870]
    | 9 => ![1015266647028,96823734601,16824843553,556419414]
    | 10 => ![1172989103097,99484474213,18874673728,477688528]
    | 12 => ![1012486303097,96844886001,20204708367,557967788]
    | 13 => ![1377888252128,96604831073,16738599525,515371312]
    | 15 => ![1108680191928,96604828073,16738599525,515371312]
    | 16 => ![1127289405588,97294399085,17304181125,499536608]
    | 17 => ![1197915428568,96604828073,16738599525,515371312]
    | 18 => ![1177697103097,97821917151,21503270271,476389350]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,96513436084,15960503100,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095931, 113095931, 139630090, 103503336, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 123213798, 119726616, 155548606, 169722927],[3831854, 3831854, 3831854, 3831854, 3831854, 3476044, 3476044, 3207734, 3476044, 3476044, 2782452, 3812824, 1951754, 1951754, 1951754, 1951754, 3812824, 3812824, 3812824, 3812824, 5481119, 3178695, 3276330, 2478546, 2242506]⟩,
⟨49888,97894661246,13488768438,0,61995776,0,61995776,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 124587507, 121061445, 155702640, 170843909],[3654739, 3654739, 3654739, 3654739, 3654739, 3247841, 3247841, 2984285, 3247841, 3247841, 2727821, 3668001, 1910111, 1910111, 1910111, 1910111, 3668001, 3668001, 3668001, 3668001, 5417901, 3140233, 3238957, 2475981, 2225611]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 123224202, 119799731, 155377982, 169791817],[4061451, 4061451, 4061451, 4061451, 4061451, 3461479, 3461479, 3195063, 3461479, 3461479, 2842966, 3808484, 1997882, 1997882, 1997882, 1997882, 3808484, 3808484, 3808484, 3808484, 5551145, 3178404, 3274283, 2481387, 2241359]⟩,
⟨58946,99483694210,18873627372,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125773819, 122214182, 155854398, 170969511],[3486773, 3486773, 3486773, 3486773, 3486773, 3151671, 3151671, 2827600, 3151671, 3151671, 2673998, 3603495, 1869084, 1869084, 1869084, 1869084, 3603495, 3603495, 3603495, 3603495, 5355686, 3107019, 3206683, 2473454, 2224094]⟩,
⟨51784,96513436084,14351212144,0,61995776,0,61995776,[97354388, 97354388, 97354388, 97354388, 97354388, 113095931, 113095931, 125833654, 113095931, 113095931, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 123213798, 123814400, 155369583, 170568254],[4072753, 4072753, 4072753, 4072753, 4072753, 3476044, 3476044, 3105343, 3476044, 3476044, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5554592, 3178695, 3161879, 2481527, 2228941]⟩,
⟨46746,96513436084,11724112718,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213799, 119726616, 156473317, 169722927],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 2494926, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5134958, 3178695, 3276330, 2463147, 2242506]⟩,
⟨49416,96513436084,13604349542,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095931, 122176627, 113095931, 113095931, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3476044, 3476044, 3207734, 3476044, 3476044, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3178695, 3276330, 2476688, 2242506]⟩,
⟨48940,97203578286,13983561766,0,61995776,0,61995776,[108393164, 108393164, 108393164, 108393164, 108393164, 116917434, 116917434, 126304965, 116917434, 116917434, 142339429, 105537805, 197273402, 197273402, 197273402, 197273402, 105537805, 105537805, 105537805, 105537805, 74056509, 123900185, 120393576, 155716358, 170351351],[3639556, 3639556, 3639556, 3639556, 3639556, 3354983, 3354983, 3092147, 3354983, 3354983, 2722956, 3738835, 1906403, 1906403, 1906403, 1906403, 3738835, 3738835, 3738835, 3738835, 5412271, 3159477, 3257657, 2475752, 2232041]⟩,
⟨54848,96513436084,16514960907,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3178695, 3276330, 2472200, 2242506]⟩,
⟨50132,97731469999,13522562220,0,61995776,0,61995776,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 124425204, 125345723, 155868619, 170981281],[3471034, 3471034, 3471034, 3471034, 3471034, 3142759, 3142759, 2813046, 3142759, 3142759, 2668954, 3597450, 1865239, 1865239, 1865239, 1865239, 3597450, 3597450, 3597450, 3597450, 5350614, 3144778, 3119005, 2473217, 2223952]⟩,
⟨51867,101857997833,17308804068,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 123878052, 120372070, 155482093, 170331088],[3921356, 3921356, 3921356, 3921356, 3921356, 3385001, 3385001, 3095874, 3385001, 3385001, 2806041, 3761748, 1969736, 1969736, 1969736, 1969736, 3761748, 3761748, 3761748, 3761748, 5508416, 3160097, 3258259, 2479653, 2232379]⟩]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 107027783905150536 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 ![5000000000000,1490000000000,0,0] 107027783905150536 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 107027783905150536 ≤ 109402648203566846 := by decide +kernel
end p_31_19_0_0_0_v

namespace p_31_19_16_0_0_v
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
![1126766079790,93536278812,3393299413,545290561],
![0,0,8642430208,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,390197939447,72754242144,1569620984],
![4478572147332,0,0,0],
![40230093928486,0,0,148048830],
![0,707060402179,45046693585,0],
![16133335159506,186856714943,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733650664,101858777836,17309857633,537226399]
  | some i => match i.val with
    | 1 => ![440467767737,130328854160,16768606487,407869623]
    | 3 => ![440467767737,130328854160,16768606487,407869623]
    | 4 => ![440467767737,130328854160,16768606487,407869623]
    | 5 => ![1071753444444,96604831073,16738599550,524964625]
    | 7 => ![1122748314138,97984922181,17870206093,500699870]
    | 9 => ![1015266663004,96837761364,16824843553,556419414]
    | 10 => ![1172989114138,99484474213,18874673728,477688528]
    | 12 => ![1012486314138,96858912764,17499393850,557967788]
    | 13 => ![1377888268104,96604831073,16738599550,515371313]
    | 15 => ![1108680207904,96604828073,16738599550,515371313]
    | 16 => ![1127289421564,97294399085,17304181150,499536609]
    | 17 => ![1197915444544,96604828073,16738599550,515371313]
    | 18 => ![1177697114138,97821917151,21503254137,476389351]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,96513436084,15960503100,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 139630090, 103503337, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 123213799, 119726616, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3476044, 3476044, 3207734, 3476044, 3476044, 2782452, 3812824, 1951754, 1951754, 1951754, 1951754, 3812824, 3812824, 3812824, 3812824, 5481119, 3178695, 3276330, 2583548, 2356776]⟩,
⟨49888,97894661246,13488768438,0,61995776,0,61995776,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 124587507, 121061445, 149397213, 163981942],[3654739, 3654739, 3654739, 3654739, 3654739, 3247841, 3247841, 2984285, 3247841, 3247841, 2727821, 3668001, 1910111, 1910111, 1910111, 1910111, 3668001, 3668001, 3668001, 3668001, 5417901, 3140233, 3238957, 2580983, 2338109]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 123224202, 119799731, 149072555, 162929850],[4061451, 4061451, 4061451, 4061451, 4061451, 3461479, 3461479, 3195063, 3461479, 3461479, 2842966, 3808484, 1997882, 1997882, 1997882, 1997882, 3808484, 3808484, 3808484, 3808484, 5551145, 3178404, 3274283, 2586389, 2355629]⟩,
⟨58946,99483694210,18873627372,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125773819, 122214182, 149548971, 164107544],[3486773, 3486773, 3486773, 3486773, 3486773, 3151671, 3151671, 2827600, 3151671, 3151671, 2673998, 3603495, 1869084, 1869084, 1869084, 1869084, 3603495, 3603495, 3603495, 3603495, 5355686, 3107019, 3206683, 2578456, 2336017]⟩,
⟨51784,96513436084,14351212144,0,61995776,0,61995776,[97354388, 97354388, 97354388, 97354388, 97354388, 113095932, 113095932, 125833654, 113095932, 113095932, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 123213798, 120623779, 149064156, 163706287],[4072753, 4072753, 4072753, 4072753, 4072753, 3476044, 3476044, 3105343, 3476044, 3476044, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5554592, 3178695, 3251211, 2586529, 2342699]⟩,
⟨46746,96513436084,11724112718,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 146945236, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213799, 119726616, 150167890, 162860960],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 2621815, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5134958, 3178695, 3276330, 2568149, 2356776]⟩,
⟨49416,96513436084,13604349542,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095932, 122176627, 113095932, 113095932, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3476044, 3476044, 3207734, 3476044, 3476044, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3178695, 3276330, 2581690, 2356776]⟩,
⟨48940,97203578286,13983561766,0,61995776,0,61995776,[108393164, 108393164, 108393164, 108393164, 108393164, 116917434, 116917434, 126304965, 116917434, 116917434, 142339429, 105537805, 197273402, 197273402, 197273402, 197273402, 105537805, 105537805, 105537805, 105537805, 74056509, 123900185, 120393576, 149410931, 163489384],[3639556, 3639556, 3639556, 3639556, 3639556, 3354983, 3354983, 3092147, 3354983, 3354983, 2722956, 3738835, 1906403, 1906403, 1906403, 1906403, 3738835, 3738835, 3738835, 3738835, 5412271, 3159477, 3257657, 2580754, 2346311]⟩,
⟨54848,96513436084,16514960907,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3178695, 3276330, 2577202, 2356776]⟩,
⟨50132,97731469999,13522562220,0,61995776,0,61995776,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 124425204, 125345723, 149563192, 164119314],[3471034, 3471034, 3471034, 3471034, 3471034, 3142759, 3142759, 2813046, 3142759, 3142759, 2668954, 3597450, 1865239, 1865239, 1865239, 1865239, 3597450, 3597450, 3597450, 3597450, 5350614, 3144778, 3119005, 2578219, 2335821]⟩,
⟨51867,101857997833,17308804068,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 123878052, 120372070, 149176666, 163469121],[3921356, 3921356, 3921356, 3921356, 3921356, 3385001, 3385001, 3095874, 3385001, 3385001, 2806041, 3761748, 1969736, 1969736, 1969736, 1969736, 3761748, 3761748, 3761748, 3761748, 5508416, 3160097, 3258259, 2584655, 2346648]⟩]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 105021689090169214 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 ![5000000000000,1490000000000,0,0] 105021689090169214 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 105021689090169214 ≤ 107396553388585524 := by decide +kernel
end p_31_19_16_0_0_v

namespace p_31_19_17_0_0_v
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
![1246573359150,93536278812,12035729621,545290561],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941657,390197939447,72754242144,1572212222],
![4478572147332,0,0,0],
![40230093928486,0,0,145457592],
![0,706901280116,45046693585,0],
![16133335159506,187015837006,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033467017564,95748441460,16738599550,547651303]
  | some i => match i.val with
    | 1 => ![440467767737,130328854160,16768606487,407869623]
    | 3 => ![440467767737,130328854160,16768606487,407869623]
    | 4 => ![440467767737,130328854160,16768606487,407869623]
    | 5 => ![1118581219324,95494378006,16738599550,518037687]
    | 7 => ![1209786314138,96963221296,17943318850,489705159]
    | 9 => ![1135073966404,96524676977,16824843553,513635457]
    | 10 => ![1172989114138,99809917560,18802650302,500014839]
    | 12 => ![1045070314138,95660246420,17572707850,543614307]
    | 13 => ![1377888268104,95494378006,16738599550,515371313]
    | 15 => ![1108680207904,95494378006,16738599550,521482535]
    | 16 => ![1156495865824,95831307000,17014964350,507634161]
    | 17 => ![1197915444544,95494378006,16763371210,515371313]
    | 18 => ![1206824714138,95945250982,18733307929,491392985]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2603537, 2356776]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213798, 119726616, 149384627, 162860960],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 2732285, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5423066, 3178695, 3276330, 2581192, 2356776]⟩,
⟨49888,96873025009,13710104026,0,61995776,0,61995776,[116325562, 116325562, 116325562, 116325562, 116325562, 118566410, 118566410, 130970203, 118566410, 118566410, 146364063, 107836862, 202558429, 202558429, 202558429, 202558429, 107836862, 107836862, 107836862, 107836862, 75341268, 124675837, 121147276, 149660121, 164199537],[3371554, 3371554, 3371554, 3371554, 3371554, 3308814, 3308814, 2972619, 3308814, 3308814, 2634577, 3658898, 1842572, 1842572, 1842572, 1842572, 3658898, 3658898, 3658898, 3658898, 5316046, 3137760, 3236554, 2576605, 2334485]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 123289043, 119799731, 149434445, 162929850],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 2714616, 3803397, 1935825, 1935825, 1935825, 1935825, 3803397, 3803397, 3803397, 3803397, 5402620, 3176588, 3274283, 2580363, 2355629]⟩,
⟨58946,99809137557,18801603946,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125686412, 122129249, 149548971, 164107544],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 2673998, 3603495, 1869084, 1869084, 1869084, 1869084, 3603495, 3603495, 3603495, 3603495, 5355686, 3109466, 3209061, 2578456, 2336017]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 120710234, 149162579, 163787747],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 2811038, 3767736, 1973544, 1973544, 1973544, 1973544, 3767736, 3767736, 3767736, 3767736, 5514198, 3178695, 3248791, 2584890, 2341342]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77959187, 123213798, 119726616, 150167890, 162860960],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 2494926, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5134958, 3178695, 3276330, 2568149, 2356776]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3178695, 3276330, 2581690, 2356776]⟩,
⟨48940,95740216321,14287957176,0,61995776,0,61995776,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 123549194, 120052518, 149499152, 163168032],[3541913, 3541913, 3541913, 3541913, 3541913, 3411119, 3411119, 3151254, 3411119, 3411119, 2691667, 3775007, 1918331, 1918331, 1918331, 1918331, 3775007, 3775007, 3775007, 3775007, 5376064, 3169304, 3267206, 2579285, 2351662]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3178695, 3276330, 2577202, 2356776]⟩,
⟨50132,95854193842,13932011939,0,61995776,0,61995776,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 123662551, 122079277, 149651175, 164192133],[3379527, 3379527, 3379527, 3379527, 3379527, 3314421, 3314421, 2962541, 3314421, 3314421, 2637750, 3560051, 1841453, 1841453, 1841453, 1841453, 3560051, 3560051, 3560051, 3560051, 5319236, 3166131, 3210460, 2576754, 2334608]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503337, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 123213798, 119726616, 149127531, 162860960],[3987474, 3987474, 3987474, 3987474, 3987474, 3700342, 3700342, 3313074, 3700342, 3700342, 2823468, 3812824, 1983020, 1983020, 1983020, 1983020, 3812824, 3812824, 3812824, 3812824, 5528582, 3178695, 3276330, 2585474, 2356776]⟩]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 104231419810163920 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 ![5000000000000,1490000000000,0,0] 104231419810163920 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 104231419810163920 ≤ 106577683099563760 := by decide +kernel
end p_31_19_17_0_0_v

namespace p_31_19_1_0_0_v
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
![1246573359150,14508526471,4437200263,0],
![0,79027752341,7598529358,545290561],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,220987772932,0,443885658],
![4478572147332,169210166515,72754242144,1128326565],
![0,0,0,145457592],
![42317568607083,691069625759,51222463910,0],
![16790647291951,202847491364,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033467001588,95734414697,16738599525,547770847]
  | some i => match i.val with
    | 1 => ![440467756696,130328854160,16768606487,407869623]
    | 3 => ![440467756696,130328854160,16768606487,407869623]
    | 4 => ![440467756696,130328854160,16768606487,407869623]
    | 5 => ![1118581203348,95494378006,16738599525,518437399]
    | 7 => ![1208577215868,97001356070,17974232797,490044079]
    | 9 => ![1135073950428,96524676977,16824843553,513635456]
    | 10 => ![1172989103097,99809917560,18802650302,500014839]
    | 12 => ![1045070303097,95646219657,17572707825,543772095]
    | 13 => ![1377888252128,95494378006,16738599525,515371312]
    | 15 => ![1108680191928,95494378006,16738599525,521849571]
    | 16 => ![1156495849848,95831307000,17014964325,507634160]
    | 17 => ![1197915428568,95494381006,16763371210,515371312]
    | 18 => ![1206824915288,95945250982,21182803439,491392984]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 123213798, 119726616, 155690054, 169722927],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 2732285, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5423066, 3178695, 3276330, 2476190, 2242506]⟩,
⟨49888,96911148031,13701844745,0,61995776,0,61995776,[116209287, 116209287, 116209287, 116209287, 116209287, 118484647, 118484647, 131198250, 118484647, 118484647, 146305069, 107949244, 202769526, 202769526, 202769526, 202769526, 107949244, 107949244, 107949244, 107949244, 75322436, 124713753, 121184118, 155961896, 171058481],[3374810, 3374810, 3374810, 3374810, 3374810, 3311104, 3311104, 2967611, 3311104, 3311104, 2635872, 3654991, 1840022, 1840022, 1840022, 1840022, 3654991, 3654991, 3654991, 3654991, 5317349, 3136699, 3235523, 2471663, 2223020]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 123289043, 119799731, 155739872, 169791817],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 2714616, 3803397, 1935825, 1935825, 1935825, 1935825, 3803397, 3803397, 3803397, 3803397, 5402620, 3176588, 3274283, 2475361, 2241359]⟩,
⟨58946,99809137557,18801603946,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125686412, 122129249, 155854398, 170969511],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 2673998, 3603495, 1869084, 1869084, 1869084, 1869084, 3603495, 3603495, 3603495, 3603495, 5355686, 3109466, 3209061, 2473454, 2224094]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 120710234, 155468006, 170649714],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 2811038, 3767736, 1973544, 1973544, 1973544, 1973544, 3767736, 3767736, 3767736, 3767736, 5514198, 3178695, 3248791, 2479888, 2227957]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213798, 119726616, 156473317, 169722927],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 2494926, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5134958, 3178695, 3276330, 2463147, 2242506]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 3178695, 3276330, 2476688, 2242506]⟩,
⟨48940,95740216321,14287957176,0,61995776,0,61995776,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 123549194, 120052518, 155804579, 170029999],[3541913, 3541913, 3541913, 3541913, 3541913, 3411119, 3411119, 3151254, 3411119, 3411119, 2691667, 3775007, 1918331, 1918331, 1918331, 1918331, 3775007, 3775007, 3775007, 3775007, 5376064, 3169304, 3267206, 2474283, 2237392]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213799, 119726616, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 3178695, 3276330, 2472200, 2242506]⟩,
⟨50132,95854193842,13932011939,0,61995776,0,61995776,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 123662551, 124967814, 155956603, 171054100],[3379527, 3379527, 3379527, 3379527, 3379527, 3314421, 3314421, 2962541, 3314421, 3314421, 2637750, 3560051, 1841453, 1841453, 1841453, 1841453, 3560051, 3560051, 3560051, 3560051, 5319236, 3166131, 3129585, 2471752, 2223073]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503337, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 123213798, 119726616, 155432958, 169722927],[3987474, 3987474, 3987474, 3987474, 3987474, 3700342, 3700342, 3313074, 3700342, 3700342, 2823468, 3812824, 1983020, 1983020, 1983020, 1983020, 3812824, 3812824, 3812824, 3812824, 5528582, 3178695, 3276330, 2480472, 2242506]⟩]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 106237613387615644 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 ![5000000000000,1490000000000,0,0] 106237613387615644 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 106237613387615644 ≤ 108583876677015484 := by decide +kernel
end p_31_19_1_0_0_v

namespace p_31_19_3_0_0_v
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
![1266613974570,93759346532,11844415009,535135912],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1716224845837,390197939447,0,1717669814],
![4478572147332,0,72754242144,0],
![0,0,0,0],
![42317568607083,692149596992,51222463910,0],
![16790647291951,201767520130,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![781655333468,92019197164,16929914137,562912392]
  | some i => match i.val with
    | 1 => ![440467756696,129481136869,16959921098,407247638]
    | 3 => ![440467756696,129481136869,16959921098,407247638]
    | 4 => ![440467756696,129481136869,16959921098,407247638]
    | 5 => ![757044002008,92059937814,16954272495,581903058]
    | 7 => ![934804351588,93746726860,18346468969,485855674]
    | 9 => ![778447362068,95911276094,16954156376,565206046]
    | 10 => ![828644200797,100363959084,18680036123,529316841]
    | 12 => ![700305400797,92161513162,17446759837,630998789]
    | 13 => ![1032863661468,92122732375,16929914137,525525962]
    | 15 => ![835221503588,92122732375,16929914137,525525962]
    | 16 => ![687308861488,92259924342,16929914137,644072425]
    | 17 => ![835221503588,94544998931,16954685821,525525962]
    | 18 => ![687309000797,92259924342,17417517937,644072425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 3096029, 4151115, 2177124, 2177124, 2177124, 2177124, 4151115, 4151115, 4151115, 4151115, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 3096029, 4151115, 2177124, 2177124, 2177124, 2177124, 4151115, 4151115, 4151115, 4151115, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,129480356866,16958845386,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 3096029, 4151115, 2177124, 2177124, 2177124, 2177124, 4151115, 4151115, 4151115, 4151115, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,92038265867,16953249571,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120569943, 108586317, 108586318, 140140775, 103503337, 194226208, 194226208, 194226208, 194226208, 103503337, 103503337, 103503337, 103503337, 71463753, 123213798, 119726616, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3252719, 3632840, 3632840, 2771237, 3812824, 1943206, 1943206, 1943206, 1943206, 3812824, 3812824, 3812824, 3812824, 5618663, 3178695, 3276330, 2484127, 2242506]⟩,
⟨49888,93656733649,14406907560,0,61995776,0,61995776,[115407864, 115407864, 115407864, 115407864, 115407864, 120605262, 120605262, 133915303, 120605262, 120605262, 148812851, 108600042, 203991969, 202924354, 203991969, 203991969, 108600042, 108600042, 108600042, 108600042, 74232086, 124933318, 121397469, 155750413, 170883447],[3397249, 3397249, 3397249, 3397249, 3397249, 3251730, 3251730, 2907946, 3251730, 3251730, 2590714, 3632363, 1829360, 1838152, 1829360, 1829360, 3632363, 3632363, 3632363, 3632363, 5398294, 3130551, 3229549, 2475185, 2225134]⟩,
⟨53272,95910496091,16953123674,0,61995776,0,61995776,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 141184939, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71797074, 123213798, 119726616, 155278121, 169722927],[4125587, 4125587, 4125587, 4125587, 4125587, 3582524, 3582524, 3207729, 3582524, 3582524, 2748308, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5592129, 3178695, 3276330, 2483050, 2242506]⟩,
⟨58946,100363179081,18678989767,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 143633798, 108722511, 199067315, 199067315, 199067315, 199067315, 108722511, 108722511, 108722511, 108722511, 72578809, 125305430, 121759050, 155429745, 170618047],[3863622, 3863622, 3863622, 3863622, 3863622, 3464519, 3464519, 3102217, 3464519, 3464519, 2694532, 3628105, 1884736, 1884736, 1884736, 1884736, 3628105, 3628105, 3628105, 3628105, 5529901, 3120133, 3219426, 2480525, 2228339]⟩,
⟨51784,91942472332,15371091531,0,61995776,0,61995776,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 137372771, 103983274, 190389930, 190389930, 190389930, 190389930, 103983274, 103983274, 103983274, 103983274, 70580140, 123228386, 120336104, 155042085, 170297200],[4605826, 4605826, 4605826, 4605826, 4605826, 3766225, 3766225, 3371982, 3766225, 3766225, 2832021, 3792885, 1989540, 1989540, 1989540, 1989540, 3792885, 3792885, 3792885, 3792885, 5689001, 3178287, 3259266, 2486981, 2232943]⟩,
⟨46746,92101577153,12675266432,0,61995776,0,61995776,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 153596703, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75759205, 123213798, 119726616, 156046611, 169722927],[3168636, 3168636, 3168636, 3168636, 3168636, 3544685, 3544685, 3168636, 3544685, 3544685, 2511050, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5287136, 3178695, 3276330, 2470253, 2242506]⟩,
⟨49416,92101577153,14554659986,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 111121767, 111121767, 123573084, 111121767, 111121767, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 123213798, 119726616, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3544685, 3544685, 3168636, 3544685, 3544685, 2687486, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5521746, 3178695, 3276330, 2480194, 2242506]⟩,
⟨48940,91927805175,15080980695,0,61995776,0,61995776,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 123213798, 119726616, 155002828, 169722927],[4701254, 4701254, 4701254, 4701254, 4701254, 3797270, 3797270, 3399301, 3797270, 3797270, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5705113, 3178695, 3276330, 2487634, 2242506]⟩,
⟨54848,94544218928,16953659617,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 123213798, 119726616, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3449056, 3449056, 3168636, 3449056, 3449056, 2687486, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5521746, 3178695, 3276330, 2480194, 2242506]⟩,
⟨50132,91927805175,14788390329,0,61995776,0,61995776,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 123213798, 120301620, 155002828, 170264709],[4701254, 4701254, 4701254, 4701254, 4701254, 3797270, 3797270, 3399301, 3797270, 3797270, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5705113, 3178695, 3260231, 2487634, 2233484]⟩,
⟨45067,91989787613,14243612048,0,61995776,0,61995776,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 141341439, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71847033, 123213798, 119726616, 155287811, 169722927],[4108845, 4108845, 4108845, 4108845, 4108845, 3700342, 3700342, 3200986, 3700342, 3700342, 2744871, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5588152, 3178695, 3276330, 2482889, 2242506]⟩]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 103839863627759323 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 ![5000000000000,1490000000000,0,0] 103839863627759323 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 103839863627759323 ≤ 106186126917159163 := by decide +kernel
end p_31_19_3_0_0_v

namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528500,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307133295920,11972925445,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270118630861,15512150372,11483853369,0],
![0,77888208950,0,558759517],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,218690428700,76038346880,1625757273],
![6100235842149,207755554344,0,0],
![42432093660913,0,0,0],
![0,640704953138,28833804249,0],
![17337171977006,216964120387,24240660151,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406219172781,100612887081,17565122724,500980835]
  | some i => match i.val with
    | 1 => ![440467522995,128038226373,17320482739,406668675]
    | 3 => ![440467522995,128038227365,17320482739,406668675]
    | 4 => ![440467522995,128038226373,17320482739,406668675]
    | 5 => ![1397627503661,100634102631,17290475251,503388055]
    | 7 => ![1417390792481,101189132169,17959015951,497850783]
    | 9 => ![1371751854061,100830331691,17290475251,512299579]
    | 10 => ![1529516179641,101558529339,18437614117,470492802]
    | 12 => ![1400678451495,100853092541,20629758701,502533355]
    | 13 => ![1748007503141,100612884081,17290475251,501865410]
    | 15 => ![1461173477481,100612884081,17290475251,501865410]
    | 16 => ![1603035667021,102323710571,19114682893,450781890]
    | 17 => ![1577561924261,100612884081,17290475251,501865410]
    | 18 => ![1749596851495,103356770473,22669249581,429473599]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204921, 115264388, 115264388, 145130205, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74947391, 127199362, 123599381, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3401266, 3401266, 3094948, 3401266, 3401266, 2661672, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343292, 3067106, 3167899, 2385543, 2170225]⟩,
⟨49888,101088647609,12796797240,0,61995776,0,61995776,[113391236, 113391236, 113391236, 113391236, 113391236, 116600659, 116600659, 129468749, 116600659, 116600659, 146094369, 105908158, 198935593, 198935593, 198935593, 198935593, 105908158, 105908158, 105908158, 105908158, 75255176, 128010698, 124387754, 161193182, 176172533],[3465777, 3465777, 3465777, 3465777, 3465777, 3363852, 3363852, 3005590, 3363852, 3363852, 2640499, 3725958, 1886327, 1886327, 1886327, 1886327, 3725958, 3725958, 3725958, 3725958, 5322001, 3044390, 3145826, 2384549, 2161254]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 127199362, 123599381, 161055325, 175429710],[3592723, 3592723, 3592723, 3592723, 3592723, 3461479, 3461479, 3099499, 3461479, 3461479, 2689392, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5373431, 3067106, 3167899, 2386844, 2170225]⟩,
⟨58946,101458581418,18436567761,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 151564432, 107533987, 201989516, 201989516, 201989516, 201989516, 107533987, 107533987, 107533987, 107533987, 77001350, 128530882, 124920750, 161531868, 176674733],[3202565, 3202565, 3202565, 3202565, 3202565, 3173023, 3173023, 2897655, 3173023, 3173023, 2544893, 3669429, 1849443, 1849443, 1849443, 1849443, 3669429, 3669429, 3669429, 3669429, 5201214, 3029825, 3130903, 2378909, 2155188]⟩,
⟨51784,100752192454,13405455302,0,61995776,0,61995776,[112054214, 112054214, 112054214, 112054214, 112054214, 115470654, 115470654, 128214037, 115470654, 115470654, 145279032, 109967858, 201347505, 201347505, 201347505, 201347505, 109967858, 109967858, 109967858, 109967858, 74994901, 127537590, 127537590, 161142700, 176712686],[3512264, 3512264, 3512264, 3512264, 3512264, 3395491, 3395491, 3038696, 3395491, 3395491, 2658404, 3584805, 1857197, 1857197, 1857197, 1857197, 3584805, 3584805, 3584805, 3584805, 5340005, 3057636, 3057636, 2385389, 2154730]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 162223586, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80404006, 127199362, 123599381, 162191843, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3385001, 3385001, 3094948, 3385001, 3385001, 2367390, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4965844, 3067106, 3167899, 2367918, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115845291, 115845291, 126204921, 115845291, 115845291, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 127199362, 123599381, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3385001, 3385001, 3094948, 3385001, 3385001, 2600415, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5274837, 3067106, 3167899, 2382346, 2170225]⟩,
⟨48940,102224506589,12939153364,0,61995776,0,61995776,[128242810, 128242810, 128242810, 128242810, 128242810, 129152700, 129152700, 139522624, 129152700, 129152700, 155151091, 110066378, 206746303, 206746303, 206746303, 206746303, 110066378, 110066378, 110066378, 110066378, 78146297, 129413592, 125750944, 161753941, 177218579],[3037891, 3037891, 3037891, 3037891, 3037891, 3012530, 3012530, 2784812, 3012530, 3012530, 2485166, 3581380, 1806679, 1806679, 1806679, 1806679, 3581380, 3581380, 3581380, 3581380, 5122015, 3006801, 3107659, 2375211, 2148620]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 127199362, 123599381, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3385001, 3385001, 3094948, 3385001, 3385001, 2505860, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5149457, 3067106, 3167899, 2376492, 2170225]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 134193185, 134193185, 154409122, 134193185, 134193185, 162301109, 122852590, 224939022, 224939022, 224939022, 224939022, 122852590, 122852590, 122852590, 122852590, 80428753, 130271509, 129942650, 162196643, 177584982],[2775038, 2775038, 2775038, 2775038, 2775038, 2901844, 2901844, 2497521, 2901844, 2901844, 2366099, 3188808, 1656865, 1656865, 1656865, 1656865, 3188808, 3188808, 3188808, 3188808, 4964372, 2987962, 2995183, 2367839, 2144194]⟩,
⟨51867,100511658668,17564069159,0,61995776,0,61995776,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845291, 145549346, 104405257, 196112578, 196112578, 196112578, 196112578, 104405257, 104405257, 104405257, 104405257, 75081191, 127199363, 123895057, 161159437, 175708303],[3496852, 3496852, 3496852, 3496852, 3496852, 3385001, 3385001, 3043706, 3385001, 3385001, 2652468, 3778213, 1920423, 1920423, 1920423, 1920423, 3778213, 3778213, 3778213, 3778213, 5334036, 3067106, 3159621, 2385111, 2166860]⟩]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 111526383484447917 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 ![5000000000000,1490000000000,0,0] 111526383484447917 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 111526383484447917 ≤ 113901247782864227 := by decide +kernel
end p_31_1_0_0_0_v

namespace p_31_1_1_0_0_v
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
![1270118630861,15856472050,11483853369,549163647],
![0,77661004868,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,426445983044,76038346880,1625757273],
![6100235842148,0,0,0],
![42432093660913,0,0,0],
![0,857669073525,28911709855,0],
![17337171977006,0,24162754545,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312513348021,100612884081,17290475251,547651303]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406653781]
    | 3 => ![440467522995,127883484004,17320482739,406653781]
    | 4 => ![440467522995,127883484004,17320482739,406653781]
    | 5 => ![1397627549781,100612887081,17290475251,518037687]
    | 7 => ![1449945292641,101171768275,17938904551,500600327]
    | 9 => ![1414119965801,100612884081,17290475251,512299579]
    | 10 => ![1529516225761,101413313071,18469799459,479187248]
    | 12 => ![1399937363235,100772231211,18644744189,517234047]
    | 13 => ![1821676013641,100612884081,17290475251,511461280]
    | 15 => ![1461173523601,100612884081,17290475251,511461280]
    | 16 => ![1624330563235,102133154252,18903809037,466281536]
    | 17 => ![1577561970381,100612884081,17290475251,511461280]
    | 18 => ![1749596963235,103356770473,22234303597,431249303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 127199362, 123599381, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 3067106, 3167899, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 143063266, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74287575, 127199363, 123599381, 161005508, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3500250, 3500250, 3134166, 3500250, 3500250, 2707061, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5393877, 3067106, 3167899, 2387674, 2170225]⟩,
⟨49888,101071290407,12800557646,0,61995776,0,61995776,[115995596, 115995596, 115995596, 115995596, 115995596, 115937129, 115937129, 128731992, 115937129, 115937129, 145615610, 105835815, 198799706, 198799706, 198799706, 198799706, 105835815, 105835815, 105835815, 105835815, 75102344, 127986291, 124364037, 161163539, 176150187],[3380793, 3380793, 3380793, 3380793, 3380793, 3382430, 3382430, 3024195, 3382430, 3382430, 2651013, 3728473, 1887969, 1887969, 1887969, 1887969, 3728473, 3728473, 3728473, 3728473, 5332573, 3045073, 3146490, 2385042, 2161523]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74544422, 127199362, 123599381, 161055325, 175429710],[3474875, 3474875, 3474875, 3474875, 3474875, 3461479, 3461479, 3099499, 3461479, 3461479, 2689392, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5373431, 3067106, 3167899, 2386844, 2170225]⟩,
⟨58946,101313149496,18468753103,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 149497494, 107649762, 202206984, 202206984, 202206984, 202206984, 107649762, 107649762, 107649762, 107649762, 76341534, 128326382, 124958704, 161403891, 176710495],[3202565, 3202565, 3202565, 3202565, 3202565, 3231797, 3231797, 2892496, 3231797, 3231797, 2579313, 3665404, 1846816, 1846816, 1846816, 1846816, 3665404, 3665404, 3665404, 3665404, 5246855, 3035551, 3129840, 2381040, 2154756]⟩,
⟨51784,100671277533,13423509144,0,61995776,0,61995776,[111994953, 111994953, 111994953, 111994953, 111994953, 112555923, 112555923, 124977635, 112555923, 112555923, 143175956, 108375951, 198432774, 198432774, 198432774, 198432774, 108375951, 108375951, 108375951, 108375951, 74323549, 127423811, 125196771, 161012485, 176604913],[3514325, 3514325, 3514325, 3514325, 3514325, 3494820, 3494820, 3129310, 3494820, 3494820, 2704586, 3640155, 1892400, 1892400, 1892400, 1892400, 3640155, 3640155, 3640155, 3640155, 5391014, 3060821, 3123175, 2387558, 2156031]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 163750578, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80891458, 127199362, 123599381, 162286389, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3449864, 3449864, 3094948, 3449864, 3449864, 2341961, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4936853, 3067106, 3167899, 2366344, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 146163368, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75277202, 127199362, 123599381, 161197455, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3449864, 3449864, 3094948, 3449864, 3449864, 2638984, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5320478, 3067106, 3167899, 2384478, 2170225]⟩,
⟨48940,102114942152,12961943974,0,61995776,0,61995776,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 154123034, 109307839, 205321482, 202924354, 205321482, 205321482, 109307839, 109307839, 109307839, 109307839, 77818117, 129157678, 125502272, 161690287, 177165896],[2995101, 2995101, 2995101, 2995101, 2995101, 3052308, 3052308, 2818612, 3052308, 3052308, 2502285, 3607754, 1818412, 1838152, 1818412, 1818412, 3607754, 3607754, 3607754, 3607754, 5144716, 3012421, 3114621, 2376271, 2149256]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 127199362, 123599381, 161549018, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3449864, 3449864, 3094948, 3449864, 3449864, 2540280, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5195098, 3067106, 3167899, 2378623, 2170225]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 133646799, 133646799, 151228333, 133646799, 133646799, 160234170, 121288036, 222074376, 222074376, 222074376, 222074376, 121288036, 121288036, 121288036, 121288036, 79768937, 130271509, 129429742, 162068666, 177479062],[2775038, 2775038, 2775038, 2775038, 2775038, 2913842, 2913842, 2550490, 2913842, 2913842, 2400519, 3232613, 1680455, 1680455, 1680455, 1680455, 3232613, 3232613, 3232613, 3232613, 5009773, 2987962, 3006446, 2369970, 2145474]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 138910946, 103503336, 192521743, 192521743, 192521743, 192521743, 103503336, 103503336, 103503336, 103503336, 72962056, 127199362, 123599381, 160748412, 175429710],[3757498, 3757498, 3757498, 3757498, 3757498, 3700342, 3700342, 3313074, 3700342, 3700342, 2798244, 3812824, 1963792, 1963792, 1963792, 1963792, 3812824, 3812824, 3812824, 3812824, 5499393, 3067106, 3167899, 2391955, 2170225]⟩]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 111136852083260327 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 ![5000000000000,1490000000000,0,0] 111136852083260327 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 111136852083260327 ≤ 113483115372660167 := by decide +kernel
end p_31_1_1_0_0_v

namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![478652370733,0,0,386033663],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,346348660,0,0],
![0,0,0,0],
![0,0,0,5191781],
![0,0,0,0],
![0,0,0,0],
![1497439715917,103651599420,10419151733,545516792],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1901900098776,220065765387,0,425846398],
![4478572147332,169549016764,73818943780,1108447034],
![0,0,0,138387396],
![42317568607083,893917117122,51222463910,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973848712,125306518749,17317182946,554942287]
  | some i => match i.val with
    | 1 => ![440467364379,127883484004,17320482739,406677979]
    | 3 => ![424390968208,128038226373,17320482739,422465050]
    | 4 => ![424390968208,128038227365,17320482739,422465050]
    | 5 => ![1397627568972,102561544639,17290475777,554942287]
    | 7 => ![1405530302232,102561544639,17290475777,554942287]
    | 9 => ![1297204159632,102574088805,17580437777,553464595]
    | 10 => ![1529516244952,103141043739,18085392031,533431919]
    | 12 => ![1372225738941,103255274061,20704141755,522457883]
    | 13 => ![1654686389292,102561544639,17290475777,554942287]
    | 15 => ![1461173542792,102561547639,17290475777,554942287]
    | 16 => ![1594678538941,106453439376,19197430089,501542031]
    | 17 => ![1577561989572,102561544639,17290475777,554942287]
    | 18 => ![1705542171192,106371294153,22462334923,446761595]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[73529549, 73529549, 73529549, 73529549, 73529549, 74761620, 74761620, 69002955, 74761620, 74761620, 117892432, 89237780, 187224499, 187224499, 187224499, 187224499, 89237780, 89237780, 89237780, 89237780, 67253149, 123213798, 119726616, 154396786, 169722927],[5454219, 5454219, 5454219, 5454219, 5454219, 5356142, 5356142, 5824108, 5356142, 5356142, 3327685, 4460823, 2027771, 2027771, 2027771, 2027771, 4460823, 4460823, 4460823, 4460823, 5982931, 3178695, 3276330, 2497727, 2242506]⟩,
⟨66736,127882704001,17319407027,130984629,2972302,96672027,4101598,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5556600, 5556600, 5556600, 5556600, 5556600, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,130984629,2972302,96672027,4101598,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5556600, 5556600, 5556600, 5556600, 5556600, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,102470152651,14639098760,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 105402943, 105402943, 104926952, 105402943, 105402943, 141236546, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74705146, 123213798, 119726616, 155842167, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3743524, 3743524, 3760074, 3743524, 3743524, 2747175, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5360637, 3178695, 3276330, 2473657, 2242506]⟩,
⟨49888,102470152651,12497496746,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 105402943, 105402943, 105520256, 105402943, 105402943, 141622086, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 74828220, 123213798, 119726616, 155866038, 169722927],[3498768, 3498768, 3498768, 3498768, 3498768, 3743524, 3743524, 3739445, 3743524, 3743524, 2738708, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5351535, 3178695, 3276330, 2473260, 2242506]⟩,
⟨53272,102482692041,15567619940,0,61995776,0,61995776,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515182, 97387662, 105515183, 105515183, 136337368, 100716505, 189183704, 189183704, 189183704, 189183704, 100716505, 100716505, 100716505, 100716505, 73141212, 123226270, 120068552, 155538828, 170045107],[3801286, 3801286, 3801286, 3801286, 3801286, 3739621, 3739621, 4071347, 3739621, 3739621, 2854758, 3930630, 2004108, 2004108, 2004108, 2004108, 3930630, 3930630, 3930630, 3930630, 5485131, 3178346, 3266757, 2478709, 2237141]⟩,
⟨58946,103050123799,18084345675,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 110594260, 110594260, 114828514, 110594260, 110594260, 147670774, 102437139, 192415707, 192415707, 192415707, 192415707, 102437139, 102437139, 102437139, 102437139, 76759105, 123790613, 120632628, 156240550, 170576592],[3202565, 3202565, 3202565, 3202565, 3202565, 3563026, 3563026, 3415804, 3563026, 3563026, 2609733, 3857895, 1965073, 1965073, 1965073, 1965073, 3857895, 3857895, 3857895, 3857895, 5217971, 3162545, 3250964, 2467023, 2228840]⟩,
⟨51784,103164435678,12867232451,0,61995776,0,61995776,[109778010, 109778010, 109778010, 109778010, 109778010, 111617465, 111617465, 103019904, 111617465, 111617465, 139997309, 105969898, 202924354, 210292054, 210292054, 210292054, 105969898, 105969898, 105969898, 105969898, 74309552, 123904303, 123752557, 155765438, 170895883],[3591406, 3591406, 3591406, 3591406, 3591406, 3527450, 3527450, 3833260, 3527450, 3527450, 2774388, 3723811, 1838152, 1777480, 1777480, 1777480, 3723811, 3723811, 3723811, 3723811, 5392128, 3159362, 3163611, 2474935, 2224984]⟩,
⟨46746,102470152651,10439902779,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 105402943, 105402943, 124225675, 105402943, 105402943, 153777232, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 78708432, 123213798, 119726616, 156618639, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3743524, 3743524, 3150364, 3743524, 3743524, 2508044, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5083131, 3178695, 3276330, 2460727, 2242506]⟩,
⟨49416,102470152651,12321278152,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 105402942, 105402942, 109697666, 105402942, 105402942, 144336649, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75694773, 123213799, 119726616, 156034114, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3743524, 3743524, 3594200, 3743524, 3743524, 2679098, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5291593, 3178695, 3276330, 2470461, 2242506]⟩,
⟨48940,106438556322,12062584594,0,61995776,0,61995776,[127574225, 127574225, 127574225, 127574225, 127574225, 129711877, 129711877, 119720557, 129711877, 129711877, 150849719, 106534207, 200111551, 200111551, 200111551, 200111551, 106534207, 106534207, 106534207, 106534207, 77773900, 125528463, 121975771, 156437379, 171452015],[3056610, 3056610, 3056610, 3056610, 3056610, 3000251, 3000251, 3276500, 3000251, 3000251, 2556795, 3704191, 1872124, 1872124, 1872124, 1872124, 3704191, 3704191, 3704191, 3704191, 5147775, 3113888, 3213358, 2463745, 2218267]⟩,
⟨54848,102470152651,15187934139,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 105402942, 105402943, 118435549, 105402943, 105402943, 150014695, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77507340, 123213798, 119726616, 156385677, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3743524, 3743524, 3312478, 3743524, 3743524, 2570700, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5166214, 3178695, 3276330, 2464606, 2242506]⟩,
⟨50132,106282945399,11657413515,0,61995776,0,61995776,[136443323, 136443323, 136443323, 136443323, 136443323, 129133696, 129133696, 128043659, 129133696, 129133696, 156258233, 118278481, 202924354, 202924354, 202924354, 222171740, 118278481, 118278481, 118278481, 118278481, 79500426, 127005842, 125825898, 156772254, 171729174],[2852432, 2852432, 2852432, 2852432, 2852432, 3012947, 3012947, 3043467, 3012947, 3012947, 2466729, 3316876, 1838152, 1838152, 1838152, 1679653, 3316876, 3316876, 3316876, 3316876, 5028347, 3072524, 3105560, 2458169, 2214919]⟩,
⟨57995,125305738746,17316095677,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 116824825, 116824825, 109082072, 116824825, 116824825, 143936624, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75567075, 123213798, 119726616, 156009346, 169722927],[3374010, 3374010, 3374010, 3374010, 3374010, 3357576, 3357576, 3615603, 3357576, 3357576, 2687882, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5300426, 3178695, 3276330, 2470873, 2242506]⟩]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 109897017200248399 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 ![5000000000000,1490000000000,0,0] 109897017200248399 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 109897017200248399 ≤ 112343712229506073 := by decide +kernel
end p_31_20_0_0_0_v

namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![462575582244,0,0,401433755],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3396381413,0,0],
![0,0,0,0],
![0,0,0,4794186],
![0,0,0,0],
![0,0,0,0],
![1497439715916,103219887900,2841423161,0],
![0,0,7577728572,596170865],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1901900098777,218315996582,73818943780,1672680827],
![4478572147332,171457603473,0,0],
![0,0,0,0],
![42317568607083,893917117122,51222463910,0],
![16790647291951,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1357721596572,99784405502,17720337349,541472599]
  | some i => match i.val with
    | 1 => ![440467756697,127883484004,17320482739,406684106]
    | 3 => ![440467756697,127883484004,17320482739,406684106]
    | 4 => ![440467756697,127883484004,17320482739,406684106]
    | 5 => ![1397627568972,99895262567,17290475777,534157403]
    | 7 => ![1405530302232,100434080687,17290475777,508123019]
    | 9 => ![1297204159632,99835049173,17580437777,553464595]
    | 10 => ![1529516244952,101884015986,18346984226,475851266]
    | 12 => ![1414330208092,100587798294,19613722299,504439743]
    | 13 => ![1821676032832,100528541191,17290475777,504685810]
    | 15 => ![1461173542792,100528541191,17290475777,504685810]
    | 16 => ![1614171738941,103106422425,19004397377,456689858]
    | 17 => ![1577561989572,100528541191,17290475777,504685810]
    | 18 => ![1749596938941,103346684352,22914595371,445612111]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5556600, 5556600, 5556600, 5556600, 5556600, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5556600, 5556600, 5556600, 5556600, 5556600, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[72243406, 72243406, 72243406, 72243406, 72243406, 73453927, 73453927, 67795989, 73453927, 73453927, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213799, 119726616, 154348225, 169722927],[5556600, 5556600, 5556600, 5556600, 5556600, 5460238, 5460238, 5933660, 5460238, 5460238, 3349644, 4490808, 2027771, 2027771, 2027771, 2027771, 4490808, 4490808, 4490808, 4490808, 6005656, 3178695, 3276330, 2498535, 2242506]⟩,
⟨53888,99851831418,15219932345,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 109267190, 109267190, 104926952, 109267190, 109267190, 141236546, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74705146, 123213798, 119726616, 155842167, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3609167, 3609167, 3760074, 3609167, 3609167, 2747175, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5360637, 3178695, 3276330, 2473657, 2242506]⟩,
⟨49888,100417053079,12942296945,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 114326485, 114326485, 105520256, 114326485, 114326485, 141622086, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74828220, 123213798, 119726616, 155866038, 169722927],[3498768, 3498768, 3498768, 3498768, 3498768, 3433259, 3433259, 3739445, 3433259, 3433259, 2738708, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5351535, 3178695, 3276330, 2473260, 2242506]⟩,
⟨53272,99693013515,16155720180,0,61995776,0,61995776,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515182, 97387662, 105515182, 105515182, 136337368, 100716505, 189183704, 189183704, 189183704, 189183704, 100716505, 100716505, 100716505, 100716505, 73141212, 123213798, 120068552, 155538828, 170045107],[3801286, 3801286, 3801286, 3801286, 3801286, 3739621, 3739621, 4071347, 3739621, 3739621, 2854758, 3930630, 2004108, 2004108, 2004108, 2004108, 3930630, 3930630, 3930630, 3930630, 5485131, 3178695, 3266757, 2478709, 2237141]⟩,
⟨58946,101868099498,18345937870,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 122132022, 122132022, 114828514, 122132022, 122132022, 147670774, 103378118, 194183222, 194183222, 194183222, 194183222, 103378118, 103378118, 103378118, 103378118, 76759105, 124463666, 120941110, 156240550, 170867250],[3202565, 3202565, 3202565, 3202565, 3202565, 3208983, 3208983, 3415804, 3208983, 3208983, 2609733, 3818118, 1943725, 1943725, 1943725, 1943725, 3818118, 3818118, 3818118, 3818118, 5217971, 3143701, 3242327, 2467023, 2225329]⟩,
⟨51784,100497020819,13462389529,0,61995776,0,61995776,[113146379, 113146379, 113146379, 113146379, 113146379, 115042276, 115042276, 106180911, 115042276, 115042276, 142051393, 107524722, 202924354, 202924354, 202924354, 202924354, 107524722, 107524722, 107524722, 107524722, 74965265, 124013430, 122466685, 155892619, 171001144],[3474290, 3474290, 3474290, 3474290, 3474290, 3408372, 3408372, 3716474, 3408372, 3408372, 2729281, 3669751, 1838152, 1838152, 1838152, 1838152, 3669751, 3669751, 3669751, 3669751, 5342055, 3156307, 3199613, 2472817, 2223712]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 146945236, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81309029, 123213799, 119726616, 157123048, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2621815, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 4912019, 3178695, 3276330, 2452327, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 109697666, 115173299, 115173299, 144336649, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75694773, 123213799, 119726616, 156034114, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3594200, 3403816, 3403816, 2679098, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5291593, 3178695, 3276330, 2470461, 2242506]⟩,
⟨48940,103091377032,12758834762,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 121184024, 128407599, 128407599, 151800708, 105839843, 198807273, 198807273, 198807273, 198807273, 105839843, 105839843, 105839843, 105839843, 78077478, 125294200, 121748137, 156496260, 171500748],[3012947, 3012947, 3012947, 3012947, 3012947, 3033277, 3033277, 3235525, 3033277, 3033277, 2540958, 3728333, 1887877, 1887877, 1887877, 1887877, 3728333, 3728333, 3728333, 3728333, 5126776, 3120447, 3219731, 2462765, 2217678]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 118435549, 115173299, 115173299, 146945236, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77507340, 123213798, 119726616, 156385677, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3312478, 3403816, 3403816, 2621815, 3974721, 2027771, 2027771, 2027771, 2027771, 3974721, 3974721, 3974721, 3974721, 5166214, 3178695, 3276330, 2464606, 2242506]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 129227473, 129227473, 131351067, 129227473, 129227473, 158407451, 119905315, 202924354, 225227551, 225227551, 225227551, 119905315, 119905315, 119905315, 119905315, 80186508, 126759535, 126359224, 156905325, 171839311],[2775038, 2775038, 2775038, 2775038, 2775038, 3010888, 3010888, 2964255, 3010888, 3010888, 2430939, 3271327, 1838152, 1654489, 1654489, 1654489, 3271327, 3271327, 3271327, 3271327, 4980889, 3079420, 3090628, 2455953, 2213589]⟩,
⟨51867,99693013515,17719283784,0,61995776,0,61995776,[108617687, 108617687, 108617687, 108617687, 108617687, 107845611, 107845611, 101931013, 107845611, 107845611, 139289726, 101133721, 189967395, 189967395, 189967395, 189967395, 101133721, 101133721, 101133721, 101133721, 74083675, 123213798, 120205329, 155721627, 170173981],[3631750, 3631750, 3631750, 3631750, 3631750, 3658594, 3658594, 3879290, 3658594, 3658594, 2789926, 3912993, 1994643, 1994643, 1994643, 1994643, 3912993, 3912993, 3912993, 3912993, 5410108, 3178695, 3262927, 2475665, 2234995]⟩]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 107928764857891879 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 ![5000000000000,1490000000000,0,0] 107928764857891879 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 107928764857891879 ≤ 110303629156308189 := by decide +kernel
end p_31_21_0_0_0_v

namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![458688137715,0,0,357981781],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383005277751,8148700770,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![646288829662,14164455407,9982516593,619415076],
![0,61189001296,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,253089767801,67869671208,438942631],
![4092688924308,147446826267,0,1411098594],
![42869872125291,0,0,0],
![0,698488173918,34365845408,0],
![16790647291951,203221237921,23242526214,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973649067,119573284664,18399307206,467140171]
  | some i => match i.val with
    | 1 => ![440467486572,127904466054,17320482739,406664618]
    | 3 => ![428800147481,128922026334,17320482739,418091979]
    | 4 => ![428800147481,128922025342,17320482739,418091979]
    | 5 => ![1397627369327,104349441073,17290475777,504765083]
    | 7 => ![1405530433647,104349441073,17290475777,504765083]
    | 9 => ![1295880051047,104582882121,17596282277,521390295]
    | 10 => ![1529516376367,104776934215,17724761721,490590763]
    | 12 => ![1366802685196,104741516289,19073158379,494517647]
    | 13 => ![1821676164247,104349441073,17290475777,504765083]
    | 15 => ![1461173343147,104349441073,17290475777,504765083]
    | 16 => ![1614171885196,106439545105,19004397377,448925683]
    | 17 => ![1577562120987,104349441073,17290475777,504765083]
    | 18 => ![1684651885196,108378785667,23070939899,411248139]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[71932410, 71932410, 71932410, 71932410, 71932410, 86691035, 86691035, 96258289, 86691035, 86691035, 94079873, 86137629, 130388725, 130388725, 130388725, 130388725, 86137629, 86137629, 86137629, 86137629, 64592751, 115463910, 112196064, 154383468, 169722927],[5581356, 5581356, 5581356, 5581356, 5581356, 4591931, 4591931, 4119088, 4591931, 4591931, 4216264, 4624844, 2985388, 2985388, 2985388, 2985388, 4624844, 4624844, 4624844, 4624844, 6235912, 3395679, 3507332, 2497948, 2242506]⟩,
⟨66736,127882704001,17319407027,132345487,2942418,97676396,4059141,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411047, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,132345487,2942418,97676396,4059141,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3395679, 3507332, 2498535, 2242506]⟩,
⟨53888,104251836625,14243860056,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 118397947, 98102845, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 3313531, 4041114, 2336275, 2336275, 2336275, 2336275, 4041114, 4041114, 4041114, 4041114, 5547664, 3395679, 3507332, 2472875, 2242506]⟩,
⟨49888,104251836625,12111498230,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 118783487, 98102844, 164626363, 164626363, 164626363, 164626363, 98102844, 98102844, 98102844, 98102844, 72478733, 115463910, 112196064, 155913024, 169722927],[3498768, 3498768, 3498768, 3498768, 3498768, 3403816, 3403816, 3094948, 3403816, 3403816, 3302737, 4041114, 2327377, 2327377, 2327377, 2327377, 4041114, 4041114, 4041114, 4041114, 5537867, 3395679, 3507332, 2472477, 2242506]⟩,
⟨53272,104251836625,15194661427,0,61995776,0,61995776,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 113434172, 98102844, 157212552, 157212552, 157212552, 157212552, 98102844, 98102844, 98102844, 98102844, 70771104, 115463910, 112556686, 155581814, 170062712],[3805764, 3805764, 3805764, 3805764, 3805764, 3461479, 3461479, 3099499, 3461479, 3461479, 3464284, 4041114, 2450837, 2450837, 2450837, 2450837, 4041114, 4041114, 4041114, 4041114, 5673800, 3395679, 3494794, 2477993, 2236848]⟩,
⟨58946,104679659379,17723715365,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 129180603, 118593940, 118593941, 124832175, 99569278, 173009460, 173009460, 173009460, 173009460, 99569278, 99569278, 99569278, 99569278, 74409618, 115889405, 112676805, 156287536, 170175892],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3011917, 3308044, 3308044, 3133383, 3979125, 2199456, 2199456, 2199456, 2199456, 3979125, 3979125, 3979125, 3979125, 5384162, 3383766, 3490617, 2466241, 2234963]⟩,
⟨51784,104644166231,12537073043,0,61995776,0,61995776,[109344155, 109344155, 109344155, 109344155, 109344155, 118310156, 118310156, 131366908, 118310156, 118310156, 116894138, 104516568, 162007846, 162007846, 162007846, 162007846, 104516568, 104516568, 104516568, 104516568, 71875608, 115854105, 114298676, 155796042, 170921213],[3606491, 3606491, 3606491, 3606491, 3606491, 3315989, 3315989, 2963907, 3315989, 3315989, 3355635, 3774342, 2370982, 2370982, 2370982, 2370982, 3774342, 3774342, 3774342, 3774342, 5585878, 3384755, 3434226, 2474425, 2224678]⟩,
⟨46746,104251836625,10055789108,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 139085259, 98102845, 184274262, 184274262, 184274262, 184274262, 98102845, 98102845, 98102845, 98102845, 78959542, 115463910, 112196064, 157170034, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2794416, 4041114, 2063403, 2063403, 2063403, 2063403, 4041114, 4041114, 4041114, 4041114, 5065761, 3395679, 3507332, 2451545, 2242506]⟩,
⟨49416,104251836625,11937505027,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 121498049, 98102844, 168388574, 168388574, 168388574, 168388574, 98102844, 98102844, 98102844, 98102844, 73345286, 115463910, 112196064, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 3226733, 4041114, 2264727, 2264727, 2264727, 2264727, 4041114, 4041114, 4041114, 4041114, 5468887, 3395679, 3507332, 2469678, 2242506]⟩,
⟨48940,106343621562,12082332070,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 138717698, 128407599, 128407599, 128962109, 104269213, 178733286, 178733286, 178733286, 178733286, 104269213, 104269213, 104269213, 104269213, 75727992, 117544312, 114217586, 156543246, 171539636],[3012947, 3012947, 3012947, 3012947, 3012947, 3033277, 3033277, 2802487, 3033277, 3033277, 3017752, 3782943, 2130325, 2130325, 2130325, 2130325, 3782943, 3782943, 3782943, 3782943, 5289295, 3337431, 3437045, 2461982, 2217208]⟩,
⟨54848,104251836625,14791013738,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3067757, 4041114, 2160221, 2160221, 2160221, 2160221, 4041114, 4041114, 4041114, 4041114, 5328733, 3395679, 3507332, 2463824, 2242506]⟩,
⟨50132,108284406509,11220878014,0,61995776,0,61995776,[134772103, 134772103, 134772103, 134772103, 134772103, 139800985, 139800985, 155229472, 139800985, 139800985, 132400497, 118897078, 183498674, 183498674, 183498674, 183498674, 118897078, 118897078, 118897078, 118897078, 76825607, 119474535, 119013041, 156756138, 171715836],[2889131, 2889131, 2889131, 2889131, 2889131, 2778699, 2778699, 2483860, 2778699, 2778699, 2941210, 3299556, 2072770, 2072770, 2072770, 2072770, 3299556, 3299556, 3299556, 3299556, 5213371, 3283388, 3296309, 2458437, 2215080]⟩,
⟨57995,119572504661,18398219937,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 121098024, 101995378, 167834165, 167834165, 167834165, 167834165, 101995378, 101995378, 101995378, 101995378, 73217589, 116777168, 113472154, 156056331, 170925287],[3374010, 3374010, 3374010, 3374010, 3374010, 3152862, 3152862, 2903810, 3152862, 3152862, 3237933, 3876569, 2273959, 2273959, 2273959, 2273959, 3876569, 3876569, 3876569, 3876569, 5479052, 3358910, 3462963, 2470091, 2224628]⟩]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 109760524509622486 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 ![5000000000000,1490000000000,0,0] 109760524509622486 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 109760524509622486 ≤ 112207219538880160 := by decide +kernel
end p_31_24_0_0_0_v

namespace p_31_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![458688137715,0,0,357981781],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383005277751,8148700770,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72241915062,25084917845,8234796757,699859973],
![0,26866287010,0,0],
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
  | none => ![1452973649068,119573284664,18399307206,467238858]
  | some i => match i.val with
    | 1 => ![440467486573,127883484004,17320482739,406664618]
    | 3 => ![428800147482,127883484004,17320482739,418091979]
    | 4 => ![428800147482,127883484004,17320482739,418091979]
    | 5 => ![1397627369328,104360958734,17290475776,504863770]
    | 7 => ![1405530433648,104360958734,17290475776,504863770]
    | 9 => ![1295880051048,104360958734,17596282276,521390295]
    | 10 => ![1529516376368,104787925024,17724761721,490689450]
    | 12 => ![1366710685197,104756353688,18368726176,494124966]
    | 13 => ![1821676164248,104360958734,17290475776,504863770]
    | 15 => ![1461173343148,104360958734,17290475776,504863770]
    | 16 => ![1620689969308,106986955112,18940179376,450732911]
    | 17 => ![1577562120988,104360958734,17290475776,504863770]
    | 18 => ![1684651885197,108385785946,21402812317,411248139]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[71932410, 71932410, 71932410, 71932410, 71932410, 86691035, 86691035, 96258289, 86691035, 86691035, 66074852, 80019043, 91575546, 91575546, 91575546, 91575546, 80019043, 80019043, 80019043, 80019043, 60535205, 103521926, 103936882, 154383468, 169722927],[5581356, 5581356, 5581356, 5581356, 5581356, 4591931, 4591931, 4119088, 4591931, 4591931, 6089881, 4992473, 4342750, 4342750, 4342750, 4342750, 4992473, 4992473, 4992473, 4992473, 6667923, 3812039, 3794498, 2497948, 2242506]⟩,
⟨66736,127882704001,17319407027,132345487,2942418,97676396,4059141,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,132345487,2942418,97676396,4059141,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3818959, 3794498, 2498535, 2242506]⟩,
⟨53888,104251836625,14243860056,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103936882, 103936882, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3794498, 3794498, 2472875, 2242506]⟩,
⟨49888,104251836625,12111498230,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204921, 115173299, 115173299, 90778466, 91816083, 125813185, 125813185, 125813185, 125813185, 91816083, 91816083, 91816083, 91816083, 68421187, 103936882, 103936882, 155913024, 169722927],[3498768, 3498768, 3498768, 3498768, 3498768, 3403816, 3403816, 3094948, 3403816, 3403816, 4383008, 4330601, 3105916, 3105916, 3105916, 3105916, 4330601, 4330601, 4330601, 4330601, 5876913, 3794498, 3794498, 2472477, 2242506]⟩,
⟨53272,104251836625,15194661427,0,61995776,0,61995776,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816082, 91816082, 91816082, 91816082, 66713558, 103936882, 104297503, 155581814, 170062712],[3805764, 3805764, 3805764, 3805764, 3805764, 3461479, 3461479, 3099499, 3461479, 3461479, 4666980, 4330601, 3313491, 3313491, 3313491, 3313491, 4330601, 4330601, 4330601, 4330601, 6031908, 3794498, 3781959, 2477993, 2236848]⟩,
⟨58946,104679659379,17723715365,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 129180603, 118593941, 118593941, 96827154, 93282516, 134196281, 134196281, 134196281, 134196281, 93282516, 93282516, 93282516, 93282516, 70352072, 104754687, 104417623, 156287536, 170175892],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3011917, 3308044, 3308044, 4095040, 4256536, 2901776, 2901776, 2901776, 2901776, 4256536, 4256536, 4256536, 4256536, 5707156, 3766063, 3777783, 2466241, 2234963]⟩,
⟨51784,104648006980,12536216090,0,61995776,0,61995776,[109336797, 109336797, 109336797, 109336797, 109336797, 118303938, 118303938, 131360003, 118303938, 118303938, 88884631, 94698049, 123188449, 123188449, 123188449, 123188449, 94698049, 94698049, 94698049, 94698049, 67816630, 104694182, 105208403, 155795764, 170920983],[3606747, 3606747, 3606747, 3606747, 3606747, 3316163, 3316163, 2964059, 3316163, 3316163, 4478660, 4185042, 3179405, 3179405, 3179405, 3179405, 4185042, 4185042, 4185042, 4185042, 5931786, 3768167, 3750288, 2474430, 2224680]⟩,
⟨46746,104251836625,10055789108,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 103936882, 103936882, 157170034, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3546129, 4330601, 2505164, 2505164, 2505164, 2505164, 4330601, 4330601, 4330601, 4330601, 5346432, 3794498, 3794498, 2451545, 2242506]⟩,
⟨49416,104251836625,11937505027,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816082, 91816082, 91816082, 69287740, 103936882, 103936882, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3794498, 3794498, 2469678, 2242506]⟩,
⟨48940,106882869611,11970162535,0,61995776,0,61995776,[129655151, 129655151, 129655151, 129655151, 129655151, 127971475, 127971475, 138246557, 127971475, 127971475, 101275080, 97750270, 140360824, 140360824, 140360824, 140360824, 97750270, 97750270, 97750270, 97750270, 71771956, 108966238, 105882287, 156562935, 171555931],[3001497, 3001497, 3001497, 3001497, 3001497, 3045488, 3045488, 2812833, 3045488, 3045488, 3907017, 4056018, 2766405, 2766405, 2766405, 2766405, 4056018, 4056018, 4056018, 4056018, 5594129, 3619631, 3726857, 2461655, 2217012]⟩,
⟨54848,104251836625,14791013738,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3794498, 3794498, 2463824, 2242506]⟩,
⟨50132,108284406509,11220878014,0,61995776,0,61995776,[134772103, 134772103, 134772103, 134772103, 134772103, 139800985, 139800985, 155229472, 139800985, 139800985, 104395477, 106609855, 144685495, 144685495, 144685495, 144685495, 106609855, 106609855, 106609855, 106609855, 72768061, 111645348, 108786727, 156756138, 171715836],[2889131, 2889131, 2889131, 2889131, 2889131, 2778699, 2778699, 2483860, 2778699, 2778699, 3778553, 3701560, 2671437, 2671437, 2671437, 2671437, 3701560, 3701560, 3701560, 3701560, 5514836, 3526480, 3625872, 2458437, 2215080]⟩,
⟨57995,119572504661,18398219937,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 108277427, 105212972, 156056331, 170925287],[3374010, 3374010, 3374010, 3374010, 3374010, 3152862, 3152862, 2903810, 3152862, 3152862, 4266108, 4142323, 3016103, 3016103, 3016103, 3016103, 4142323, 4142323, 4142323, 4142323, 5809850, 3643580, 3750129, 2470091, 2224628]⟩]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 107401822966442517 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 ![5000000000000,1490000000000,0,0] 107401822966442517 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 107401822966442517 ≤ 109848517995700191 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80
