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
  | none => ![1369350557525,100512438671,17740112906,496114447]
  | some i => match i.val with
    | 1 => ![440467767738,125891136711,17770119844,406356315]
    | 3 => ![440467767738,125891136711,17770119844,406356315]
    | 4 => ![440467767738,125891136711,17770119844,406356315]
    | 5 => ![1473006767765,100512438671,17740112906,472277271]
    | 7 => ![1532815405245,100853954058,18083119106,458523483]
    | 9 => ![1493092177965,100516355454,17756724206,467957569]
    | 10 => ![1584576636245,101019110665,18535045415,446621069]
    | 12 => ![1439666708345,101709827415,21077093589,479944263]
    | 13 => ![1821138538785,100512438671,17740112906,468126737]
    | 15 => ![1461173359125,100512438671,17740112906,474998547]
    | 16 => ![1654230998125,101613937117,18846419906,439010719]
    | 17 => ![1577562136965,100512438671,17740112906,468126737]
    | 18 => ![1749596803845,103258931590,22553006193,416666419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 90219103, 90219103, 121998984, 90219103, 90219103, 79277319, 95481128, 90219103, 90219103, 90219103, 90219103, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 103358207, 100432974, 149811416, 162860960],[3327796, 3327796, 3327796, 3327796, 3327796, 3191058, 3191058, 2912298, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5779201, 3817419, 3941025, 2573047, 2355825]⟩,
⟨49888,100853174055,12847812147,0,0,0,0,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 103774476, 100837463, 149992074, 163242078],[3193886, 3193886, 3193886, 3193886, 3193886, 3098127, 3098127, 2857340, 3098127, 3098127, 3555836, 4098130, 3098127, 3098127, 3098127, 3098127, 4098130, 4098130, 4098130, 4098130, 5700766, 3799830, 3923933, 2570040, 2349481]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 103378366, 100452563, 149872086, 162879417],[3282825, 3282825, 3282825, 3282825, 3282825, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4149667, 3159849, 3159849, 3159849, 3159849, 4149667, 4149667, 4149667, 4149667, 5750821, 3816567, 3940197, 2572037, 2355518]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 104290628, 101339006, 150148424, 163714643],[3077995, 3077995, 3077995, 3077995, 3077995, 3017701, 3017701, 2789196, 3017701, 3017701, 3468073, 4072917, 3017701, 3017701, 3017701, 3017701, 4072917, 4072917, 4072917, 4072917, 5636624, 3780673, 3902741, 2567437, 2341615]⟩,
⟨51784,101709047412,13191960577,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 120875261, 120875261, 158023658, 120875261, 120875261, 106215494, 99807087, 120875261, 120875261, 120875261, 120875261, 99807087, 99807087, 99807087, 99807087, 68952808, 106238303, 104368504, 149710709, 164241406],[3402443, 3402443, 3402443, 3402443, 3402443, 3242862, 3242862, 2436347, 3242862, 3242862, 3713774, 3967472, 3242862, 3242862, 3242862, 3242862, 3967472, 3967472, 3967472, 3967472, 5826309, 3712981, 3777966, 2574723, 2332847]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729132, 123729133, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481129, 95481129, 74893624, 103358207, 100432974, 150862983, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3132301, 4150265, 2728123, 2728123, 2728123, 2728123, 4150265, 4150265, 4150265, 4150265, 5344854, 3817419, 3941025, 2555543, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3209445, 3209445, 2912298, 3209445, 3209445, 3677308, 4150265, 3209445, 3209445, 3209445, 3209445, 4150265, 4150265, 4150265, 4150265, 5795921, 3817419, 3941025, 2573642, 2355825]⟩,
⟨48940,101613157114,13066320790,0,0,0,0,[132338444, 132338444, 132338444, 132338444, 132338444, 131204183, 131204183, 141738825, 131204183, 131204183, 116683067, 99460652, 132787559, 132787559, 132787559, 132787559, 99460652, 99460652, 99460652, 99460652, 72294306, 104700813, 101737582, 150358822, 164090190],[2941386, 2941386, 2941386, 2941386, 2941386, 2966284, 2966284, 2735041, 2966284, 2966284, 3360189, 3982111, 2931528, 2931528, 2931528, 2931528, 3982111, 3982111, 3982111, 3982111, 5550309, 3766417, 3885899, 2563935, 2335364]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3479967, 4150265, 3028600, 3028600, 3028600, 3028600, 4150265, 4150265, 4150265, 4150265, 5645317, 3817419, 3941025, 2567790, 2355825]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 168796599, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 109199496, 106108944, 150646884, 165016231],[2773919, 2773919, 2773919, 2773919, 2773919, 2815309, 2815309, 2257021, 2815309, 2815309, 3229981, 3758016, 2815309, 2815309, 2815309, 2815309, 3758016, 3758016, 3758016, 3758016, 5432132, 3610064, 3717477, 2559140, 2319949]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 103358206, 100432974, 149498312, 162860960],[3597952, 3597952, 3597952, 3597952, 3597952, 3352120, 3352120, 2912298, 3352120, 3352120, 3841636, 4150265, 3352120, 3352120, 3352120, 3352120, 4150265, 4150265, 4150265, 4150265, 5925664, 3817419, 3941025, 2578259, 2355825]⟩]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 105200633039726276 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 ![5000000000000,1490000000000,0,0] 105200633039726276 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 105200633039726276 ≤ 107546875301321218 := by decide +kernel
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
  | none => ![1459688870108,100597679274,18101627580,464506477]
  | some i => match i.val with
    | 1 => ![440467756696,125891136711,17770119844,406356315]
    | 3 => ![440467756696,125891136711,17770119844,406356315]
    | 4 => ![440467756696,125891136711,17770119844,406356315]
    | 5 => ![1397627369328,100512438671,17740112880,482148837]
    | 7 => ![1471733826088,101651719200,18200598780,456299129]
    | 9 => ![1417713110588,100516355454,17756724180,474497935]
    | 10 => ![1529516376368,101019110665,18535045415,446621069]
    | 12 => ![1354948285197,102324114844,19559365837,498406824]
    | 13 => ![1821138522808,100512438671,17740112880,468126454]
    | 15 => ![1461173343148,100512438671,17740112880,468126454]
    | 16 => ![1614171728968,103050330043,19243107480,430303139]
    | 17 => ![1577562120988,100512438671,17740112880,468126454]
    | 18 => ![1749596787868,103258931590,22780404797,403070695]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 103936882, 103936882, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5885710, 3792967, 3792967, 2471878, 2241602]⟩,
⟨49888,101650939197,12674977815,0,0,0,0,[117738667, 117738667, 117738667, 117738667, 117738667, 126840528, 126840528, 137024804, 126840528, 126840528, 111457293, 97137555, 126840528, 126840528, 126840528, 126840528, 97137555, 97137555, 97137555, 97137555, 69452202, 106114675, 104479908, 156112998, 170234578],[3330646, 3330646, 3330646, 3330646, 3330646, 3075912, 3075912, 2838517, 3075912, 3075912, 3531594, 4080273, 3075912, 3075912, 3075912, 3075912, 4080273, 4080273, 4080273, 4080273, 5781000, 3717278, 3774094, 2468152, 2233085]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 103944369, 103956471, 155949823, 169741384],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4149667, 3159849, 3159849, 3159849, 3159849, 4149667, 4149667, 4149667, 4149667, 5857329, 3792707, 3792287, 2470868, 2241294]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 104905411, 104842913, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3433621, 4072917, 2991651, 2991651, 2991651, 2991651, 4072917, 4072917, 4072917, 4072917, 5704855, 3759306, 3761478, 2465246, 2227941]⟩,
⟨51784,102323334841,13054899966,0,0,0,0,[108395822, 108395822, 108395822, 108395822, 108395822, 120356764, 120356764, 146945236, 120356764, 120356764, 105759881, 102026401, 120356764, 120356764, 120356764, 120356764, 102026401, 102026401, 102026401, 102026401, 67633452, 107399995, 106082619, 155760235, 170891577],[3637996, 3637996, 3637996, 3637996, 3637996, 3257373, 3257373, 2620757, 3257373, 3257373, 3729609, 3873695, 3257373, 3257373, 3257373, 3257373, 3873695, 3873695, 3873695, 3873695, 5946014, 3672606, 3718392, 2474024, 2224138]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729133, 133663588, 123729133, 123729133, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 103936882, 103936882, 157168410, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3029381, 4150265, 2636261, 2636261, 2636261, 2636261, 4150265, 4150265, 4150265, 4150265, 5344854, 3792967, 3792967, 2450583, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3549500, 4150265, 3092320, 3092320, 3092320, 3092320, 4150265, 4150265, 4150265, 4150265, 5795921, 3792967, 3792967, 2468682, 2241602]⟩,
⟨48940,103049550040,12767535237,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 133884505, 133884505, 144634356, 133884505, 133884505, 118406159, 100887586, 134748471, 134748471, 134748471, 134748471, 100887586, 100887586, 100887586, 100887586, 71670446, 108788193, 105709281, 156543246, 171392921],[3011732, 3011732, 3011732, 3011732, 3011732, 2907449, 2907449, 2671483, 2907449, 2907449, 3311965, 3921815, 2888484, 2888484, 2888484, 2888484, 3921815, 3921815, 3921815, 3921815, 5599950, 3624359, 3731367, 2460990, 2218086]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3361950, 4150265, 2933099, 2933099, 2933099, 2933099, 4150265, 4150265, 4150265, 4150265, 5645317, 3792967, 3792967, 2462830, 2241602]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 109186945, 109881014, 156952311, 171878198],[2773919, 2773919, 2773919, 2773919, 2773919, 2723446, 2723446, 2229391, 2723446, 2723446, 3127061, 3758016, 2723446, 2723446, 2723446, 2723446, 3758016, 3758016, 3758016, 3758016, 5432132, 3610500, 3586378, 2454180, 2212227]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 104099823, 104363196, 156076615, 170124610],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 3552017, 4137253, 3094627, 3094627, 3094627, 3094627, 4137253, 4137253, 4137253, 4137253, 5798019, 3787304, 3778151, 2468757, 2234915]⟩]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 107768052571669318 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 ![5000000000000,1490000000000,0,0] 107768052571669318 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 107768052571669318 ≤ 110142895842280730 := by decide +kernel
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
  | none => ![1369350541548,100512438671,17740112880,496115013]
  | some i => match i.val with
    | 1 => ![440467756696,125891136711,17770119844,406356315]
    | 3 => ![440467756696,125891136711,17770119844,406356315]
    | 4 => ![440467756696,125891136711,17770119844,406356315]
    | 5 => ![1473006751788,100512438671,17740112880,472277271]
    | 7 => ![1532815389268,102085647906,18083119080,458523483]
    | 9 => ![1493092493048,100516355454,17756724180,467957569]
    | 10 => ![1584576620268,101019110665,18535045415,446621069]
    | 12 => ![1424957485197,102324114844,19559365837,483326951]
    | 13 => ![1821138522808,100512438671,17740112880,468126452]
    | 15 => ![1461173343148,100512438671,17740112880,474998547]
    | 16 => ![1688534426168,102582825155,18506731980,446667795]
    | 17 => ![1577562120988,100512438671,17740112880,468126452]
    | 18 => ![1749596787868,103258931590,23271318781,416666419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,125890356708,17769044132,135946601,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,125890356708,17769044132,135946601,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481129, 122726252, 122726252, 122726252, 122726252, 95481129, 95481129, 95481129, 95481129, 69472026, 103936882, 103936882, 156116843, 169722927],[3327796, 3327796, 3327796, 3327796, 3327796, 3191058, 3191058, 2912298, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5779201, 3792967, 3792967, 2468087, 2241602]⟩,
⟨49888,102084867903,12580967969,0,0,0,0,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 106944153, 104341370, 156297501, 170104045],[3193886, 3193886, 3193886, 3193886, 3193886, 3098127, 3098127, 2857340, 3098127, 3098127, 3555836, 4098130, 3098127, 3098127, 3098127, 3098127, 4098130, 4098130, 4098130, 4098130, 5700766, 3688449, 3778909, 2465080, 2235258]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 103944369, 103956471, 156177514, 169741384],[3282825, 3282825, 3282825, 3282825, 3282825, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4149667, 3159849, 3159849, 3159849, 3159849, 4149667, 4149667, 4149667, 4149667, 5750821, 3792707, 3792287, 2467078, 2241294]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 104905411, 104842913, 156453851, 170576610],[3077995, 3077995, 3077995, 3077995, 3077995, 3017701, 3017701, 2789196, 3017701, 3017701, 3468073, 4072917, 3017701, 3017701, 3017701, 3017701, 4072917, 4072917, 4072917, 4072917, 5636624, 3759306, 3761478, 2462478, 2227941]⟩,
⟨51784,102323334841,13054899966,0,0,0,0,[113996536, 113996536, 113996536, 113996536, 113996536, 120058608, 120058608, 146945236, 120058608, 120058608, 105497885, 102026401, 120058608, 120058608, 120058608, 120058608, 102026401, 102026401, 102026401, 102026401, 68723730, 107399995, 106082619, 155971704, 171066600],[3443342, 3443342, 3443342, 3443342, 3443342, 3265718, 3265718, 2620757, 3265718, 3265718, 3738714, 3873695, 3265718, 3265718, 3265718, 3265718, 3873695, 3873695, 3873695, 3873695, 5847094, 3672606, 3718392, 2470503, 2222025]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481128, 95481128, 74893624, 103936882, 103936882, 157168410, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3132301, 4150265, 2728123, 2728123, 2728123, 2728123, 4150265, 4150265, 4150265, 4150265, 5344854, 3792967, 3792967, 2450583, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3209445, 3209445, 2912298, 3209445, 3209445, 3677308, 4150265, 3209445, 3209445, 3209445, 3209445, 4150265, 4150265, 4150265, 4150265, 5795921, 3792967, 3792967, 2468682, 2241602]⟩,
⟨48940,102582045152,12864781404,0,0,0,0,[135082705, 135082705, 135082705, 135082705, 135082705, 128908993, 128908993, 139259350, 128908993, 128908993, 118356560, 98238752, 134692026, 134692026, 134692026, 134692026, 98238752, 98238752, 98238752, 98238752, 72828525, 107894533, 104840914, 156767866, 170574726],[2881148, 2881148, 2881148, 2881148, 2881148, 3018021, 3018021, 2789468, 3018021, 3018021, 3313353, 4033742, 2889723, 2889723, 2889723, 2889723, 4033742, 4033742, 4033742, 4033742, 5507800, 3655418, 3761548, 2457251, 2227964]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481129, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3479967, 4150265, 3028600, 3028600, 3028600, 3028600, 4150265, 4150265, 4150265, 4150265, 5645317, 3792967, 3792967, 2462830, 2241602]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 174039783, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 109186945, 110459922, 156952311, 171878198],[2773919, 2773919, 2773919, 2773919, 2773919, 2815309, 2815309, 2186130, 2815309, 2815309, 3229981, 3758016, 2815309, 2815309, 2815309, 2815309, 3758016, 3758016, 3758016, 3758016, 5432132, 3610500, 3566258, 2454180, 2212227]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 103936882, 103936882, 155803739, 169722927],[3597952, 3597952, 3597952, 3597952, 3597952, 3352120, 3352120, 2912298, 3352120, 3352120, 3841636, 4150265, 3352120, 3352120, 3352120, 3352120, 4150265, 4150265, 4150265, 4150265, 5925664, 3792967, 3792967, 2473299, 2241602]⟩]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 107288206264413522 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 ![5000000000000,1490000000000,0,0] 107288206264413522 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 107288206264413522 ≤ 109634448526008464 := by decide +kernel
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
  | none => ![1128983514140,113046568489,19631197935,499809420]
  | some i => match i.val with
    | 1 => ![440467767739,123556834866,18296929967,407526438]
    | 3 => ![440467767739,123556834866,18296929967,407526438]
    | 4 => ![440467767739,123556834866,18296929967,407526438]
    | 5 => ![1071753444446,91823254502,18266923031,556328620]
    | 7 => ![1138194869026,93230365682,19679848118,496611612]
    | 9 => ![1001533963146,91837873729,18328924031,563839060]
    | 10 => ![1172989114140,93680703137,20159098436,477499388]
    | 12 => ![1015637119146,91919037967,21154418770,555988960]
    | 13 => ![1376060816906,91823254502,18266923031,556328620]
    | 15 => ![1108680207906,91823254502,18266923031,556328620]
    | 16 => ![1111891489906,91823254502,18266923031,556328620]
    | 17 => ![1197915444546,91823254502,18266923031,556328620]
    | 18 => ![1190130899706,94127123613,22382631566,469648584]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 4207684, 4150265, 3678870, 3678870, 3678870, 3678870, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 4207684, 4150265, 3678870, 3678870, 3678870, 3678870, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 4207684, 4150265, 3678870, 3678870, 3678870, 3678870, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 113603304, 95481128, 129282729, 129282729, 129282729, 129282729, 95481128, 95481128, 95481128, 95481128, 66542346, 103358206, 100432974, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3171574, 3171574, 2919571, 3171574, 3171574, 3457009, 4150265, 3008461, 3008461, 3008461, 3008461, 4150265, 4150265, 4150265, 4150265, 6045009, 3817419, 3941025, 2582506, 2355825]⟩,
⟨49888,93229585679,14499448373,0,0,0,0,[109441754, 109441754, 109441754, 109441754, 109441754, 132971458, 132971458, 143647998, 132971458, 132971458, 116844663, 100564777, 132971458, 132971458, 132971458, 132971458, 100564777, 100564777, 100564777, 100564777, 67577065, 105073321, 102099548, 149443872, 164020558],[3601644, 3601644, 3601644, 3601644, 3601644, 2927491, 2927491, 2693134, 2927491, 2927491, 3355667, 3935456, 2927491, 2927491, 2927491, 2927491, 3935456, 3935456, 3935456, 3935456, 5951130, 3753470, 3870604, 2579165, 2336523]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841372, 123841372, 110177639, 95533945, 125384257, 125384257, 125384257, 125384257, 95533945, 95533945, 95533945, 95533945, 65448792, 103433451, 100506090, 149031074, 162929850],[4115609, 4115609, 4115609, 4115609, 4115609, 3159849, 3159849, 2909637, 3159849, 3159849, 3576069, 4148034, 3116668, 3116668, 3116668, 3116668, 4148034, 4148034, 4148034, 4148034, 6145551, 3814240, 3937936, 2586037, 2354679]⟩,
⟨58946,93679923134,20158052080,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 134903189, 134903189, 146949484, 134903189, 134903189, 118542114, 102191769, 134903189, 134903189, 134903189, 134903189, 102191769, 102191769, 102191769, 102191769, 68118931, 105622233, 102632925, 149548971, 164107544],[3485367, 3485367, 3485367, 3485367, 3485367, 2885088, 2885088, 2620687, 2885088, 2885088, 3308160, 3866707, 2885088, 2885088, 2885088, 2885088, 3866707, 3866707, 3866707, 3866707, 5901967, 3734393, 3848066, 2577416, 2335075]⟩,
⟨51784,91918257964,15376494272,0,0,0,0,[97657353, 97657353, 97657353, 97657353, 97657353, 126167229, 126167229, 154411430, 126167229, 126167229, 110865651, 95827178, 126167229, 126167229, 126167229, 126167229, 95827178, 95827178, 95827178, 95827178, 65668422, 104132527, 103838451, 149073674, 163714164],[4058309, 4058309, 4058309, 4058309, 4058309, 3094755, 3094755, 2496476, 3094755, 3094755, 3552157, 4135643, 3094755, 3094755, 3094755, 3094755, 4135643, 4135643, 4135643, 4135643, 6124300, 3786168, 3797127, 2585328, 2341623]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 128449016, 95481128, 146177434, 146177434, 146177434, 146177434, 95481128, 95481128, 95481128, 95481128, 71281451, 103358206, 100432974, 150162370, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3030895, 4150265, 2637611, 2637611, 2637611, 2637611, 4150265, 4150265, 4150265, 4150265, 5630903, 3817419, 3941025, 2567205, 2355825]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 115404796, 95481128, 131332862, 131332862, 131332862, 131332862, 95481128, 95481129, 95481129, 95481129, 67117425, 103358207, 100432974, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3171574, 3171574, 2919571, 3171574, 3171574, 3395964, 4150265, 2963459, 2963459, 2963459, 2963459, 4150265, 4150265, 4150265, 4150265, 5992833, 3817419, 3941025, 2580649, 2355825]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 123422441, 123422441, 133332273, 123422441, 123422441, 115561450, 95481128, 131511137, 131511137, 131511137, 131511137, 95481128, 95481128, 95481128, 95481128, 67167433, 103358206, 100432974, 149364420, 162860960],[3689546, 3689546, 3689546, 3689546, 3689546, 3171574, 3171574, 2919571, 3171574, 3171574, 3391580, 4150265, 2959546, 2959546, 2959546, 2959546, 4150265, 4150265, 4150265, 4150265, 5988295, 3817419, 3941025, 2580488, 2355825]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 119758147, 95481128, 136287059, 136287059, 136287059, 136287059, 95481128, 95481128, 95481128, 95481128, 68507118, 103358206, 100432974, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3274127, 4150265, 2854711, 2854711, 2854711, 2854711, 4150265, 4150265, 4150265, 4150265, 5866747, 3817419, 3941025, 2576162, 2355825]⟩,
⟨50132,94126343610,14308870606,0,0,0,0,[114435602, 114435602, 114435602, 114435602, 114435602, 135854869, 135854869, 163376341, 135854869, 135854869, 119378374, 103804608, 135854869, 135854869, 135854869, 135854869, 103804608, 103804608, 103804608, 103804608, 68385886, 108353398, 105286792, 149600750, 164150398],[3428082, 3428082, 3428082, 3428082, 3428082, 2864198, 2864198, 2347246, 2864198, 2864198, 3284755, 3798557, 2864198, 2864198, 2864198, 2864198, 3798557, 3798557, 3798557, 3798557, 5877746, 3639470, 3746051, 2576554, 2334362]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 116395289, 100292523, 132460061, 132460061, 132460061, 132460061, 100292523, 100292523, 100292523, 100292523, 67433614, 104981468, 102010295, 149416048, 163997530],[3632427, 3632427, 3632427, 3632427, 3632427, 2938716, 2938716, 2705261, 2938716, 2938716, 3368243, 3946960, 2938716, 2938716, 2938716, 2938716, 3946960, 3946960, 3946960, 3946960, 5964145, 3756663, 3874375, 2579628, 2336906]⟩]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 105633758339696522 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 ![5000000000000,1490000000000,0,0] 105633758339696522 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 105633758339696522 ≤ 108080432341149298 := by decide +kernel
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
  | none => ![1049733634688,94538693319,18697741226,537009665]
  | some i => match i.val with
    | 1 => ![440467756696,123556834866,18296929967,407526438]
    | 3 => ![440467756696,123556834866,18296929967,407526438]
    | 4 => ![440467756696,123556834866,18296929967,407526438]
    | 5 => ![1071753428468,91823254502,18266923006,548162989]
    | 7 => ![1149943903097,93324514892,19496900342,505403437]
    | 9 => ![1007757875168,91837873729,18328924006,560374604]
    | 10 => ![1172989103097,92923328028,20326712094,477499149]
    | 12 => ![1002265103097,91894985132,21445062536,563432170]
    | 13 => ![1376060800928,91823254502,18266923006,548162989]
    | 15 => ![1108680191928,91823254502,18266923006,548162989]
    | 16 => ![1111891473928,91823254502,18266923006,548162989]
    | 17 => ![1197915428568,91823254502,18266923006,548162989]
    | 18 => ![1201219903097,93693518664,22260624840,464876252]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 115463911, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 115463910, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 116244660, 101767891, 132288643, 132288643, 132288643, 132288643, 101767891, 101767891, 101767891, 101767891, 70599892, 115463910, 112196064, 155548606, 169722927],[3830309, 3830309, 3830309, 3830309, 3830309, 3171574, 3171574, 2919571, 3171574, 3171574, 3372459, 3884618, 2942479, 2942479, 2942479, 2942479, 3884618, 3884618, 3884618, 3884618, 5685135, 3394310, 3505918, 2477546, 2241602]⟩,
⟨49888,93323734889,14479051122,0,0,0,0,[110571478, 110571478, 110571478, 110571478, 110571478, 131735323, 131735323, 142312611, 131735323, 131735323, 120059203, 106193453, 136629666, 136629666, 136629666, 136629666, 106193453, 106193453, 106193453, 106193453, 71817585, 116957001, 113646897, 155784788, 170911898],[3562381, 3562381, 3562381, 3562381, 3562381, 2954625, 2954625, 2722447, 2954625, 2954625, 3265701, 3714540, 2847191, 2847191, 2847191, 2847191, 3714540, 3714540, 3714540, 3714540, 5588242, 3352523, 3455494, 2473615, 2223893]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841372, 133784840, 123841372, 123841372, 113122632, 101990919, 128735716, 128735716, 128735716, 128735716, 101990919, 101990919, 101990919, 101990919, 69603266, 115478450, 112269179, 155355301, 169791817],[4090321, 4090321, 4090321, 4090321, 4090321, 3159849, 3159849, 2909637, 3159849, 3159849, 3473715, 3875194, 3022871, 3022871, 3022871, 3022871, 3875194, 3875194, 3875194, 3875194, 5767294, 3393903, 3503377, 2480764, 2240455]⟩,
⟨58946,92922548025,20325665738,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 148172941, 133014760, 133014760, 121183470, 108613412, 137909103, 137909103, 137909103, 137909103, 108613412, 108613412, 108613412, 108613412, 72176477, 116557997, 114593672, 155854398, 170969511],[3485367, 3485367, 3485367, 3485367, 3485367, 2926540, 2926540, 2600321, 2926540, 2926540, 3234236, 3630434, 2819106, 2819106, 2819106, 2819106, 3630434, 3630434, 3630434, 3630434, 5559685, 3363690, 3422588, 2472456, 2223197]⟩,
⟨51784,91894205129,15381860972,0,0,0,0,[96371576, 96371576, 96371576, 96371576, 96371576, 123536401, 123536401, 156532799, 123536401, 123536401, 112854648, 103327433, 128430744, 128430744, 128430744, 128430744, 103327433, 103327433, 103327433, 103327433, 69517719, 115535251, 115944262, 155338709, 170542701],[4112639, 4112639, 4112639, 4112639, 4112639, 3168384, 3168384, 2461164, 3168384, 3168384, 3483029, 3818720, 3031406, 3031406, 3031406, 3031406, 3818720, 3818720, 3818720, 3818720, 5775055, 3392313, 3380866, 2481040, 2228350]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422441, 123422441, 131090373, 101767891, 149183348, 149183348, 149183348, 149183348, 101767891, 101767891, 101767891, 101767891, 75338997, 115463910, 112196064, 156467797, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2968782, 3884618, 2583502, 2583502, 2583502, 2583502, 3884618, 3884618, 3884618, 3884618, 5314059, 3394310, 3505918, 2462246, 2241602]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767890, 101767890, 101767891, 101767890, 71174971, 115463910, 112196064, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3171574, 3171574, 2919571, 3171574, 3171574, 3322041, 3884618, 2897477, 2897477, 2897477, 2897477, 3884618, 3884618, 3884618, 3884618, 5639376, 3394310, 3505918, 2475690, 2241602]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 123422442, 123422442, 133332273, 123422442, 123422442, 118202806, 101767890, 134517051, 134517051, 134517051, 134517051, 101767890, 101767890, 101767890, 101767890, 71224979, 115463910, 112196064, 155669847, 169722927],[3689546, 3689546, 3689546, 3689546, 3689546, 3171574, 3171574, 2919571, 3171574, 3171574, 3317656, 3884618, 2893564, 2893564, 2893564, 2893564, 3884618, 3884618, 3884618, 3884618, 5635396, 3394310, 3505918, 2475528, 2241602]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767891, 101767891, 101767890, 72564664, 115463910, 112196064, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 3200203, 3884618, 2788730, 2788730, 2788730, 2788730, 3884618, 3884618, 3884618, 3884618, 5528796, 3394310, 3505918, 2471203, 2241602]⟩,
⟨50132,93692738661,14403443492,0,0,0,0,[115501859, 115501859, 115501859, 115501859, 115501859, 134582089, 134582089, 162485809, 134582089, 134582089, 122560714, 112214111, 139476433, 139476433, 139476433, 139476433, 112214111, 112214111, 112214111, 112214111, 72616126, 117323996, 116906010, 155939672, 171040088],[3393248, 3393248, 3393248, 3393248, 3393248, 2892137, 2892137, 2362070, 2892137, 2892137, 3195691, 3505291, 2784702, 2784702, 2784702, 2784702, 3505291, 3505291, 3505291, 3505291, 5524701, 3342252, 3353950, 2471037, 2222345]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 115170427, 103231579, 131066145, 131066145, 131066145, 131066145, 103231579, 103231579, 103231579, 103231579, 70256971, 115957728, 112675905, 155482093, 170175044],[3919774, 3919774, 3919774, 3919774, 3919774, 3094627, 3094627, 2854375, 3094627, 3094627, 3402543, 3822770, 2969314, 2969314, 2969314, 2969314, 3822770, 3822770, 3822770, 3822770, 5712422, 3380489, 3489241, 2478653, 2234076]⟩]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 107325682277247222 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 ![5000000000000,1490000000000,0,0] 107325682277247222 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 107325682277247222 ≤ 109700525547858634 := by decide +kernel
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
  | none => ![750177155489,89519860517,17813677444,587535230]
  | some i => match i.val with
    | 1 => ![440467756697,125565171267,17843684407,406863627]
    | 3 => ![440467756697,125565171267,17843684407,406863627]
    | 4 => ![440467756697,125565171267,17843684407,406863627]
    | 5 => ![766179602709,89519860517,17813677444,587535230]
    | 7 => ![965938227169,92009625000,19240538151,537933166]
    | 9 => ![792245611809,91719107214,17837919685,587535230]
    | 10 => ![828644200798,96561997825,19521443015,529107182]
    | 12 => ![688317400798,89519860517,18303550144,642798599]
    | 13 => ![1024314368029,89519860517,17813677444,587535230]
    | 15 => ![829278976589,89519860517,17813677444,587535230]
    | 16 => ![634772619029,91354155429,17813677444,699343842]
    | 17 => ![835221503589,90577989622,17838449130,587535230]
    | 18 => ![670342200798,89519860517,20735970641,660872872]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353501, 103358207, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3853579, 3853579, 2992192, 3853579, 3853579, 4416961, 4150265, 3853579, 3853579, 3853579, 3853579, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3853579, 3853579, 2992192, 3853579, 3853579, 4416961, 4150265, 3853579, 3853579, 3853579, 3853579, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3853579, 3853579, 2992192, 3853579, 3853579, 4416961, 4150265, 3853579, 3853579, 3853579, 3853579, 4150265, 4150265, 4150265, 4150265, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,89519080514,17512091413,0,0,0,0,[94590002, 94590002, 94590002, 94590002, 94590002, 118912827, 118912827, 130023911, 118912827, 118912827, 104491065, 95481128, 118912827, 118912827, 118912827, 118912827, 95481128, 95481129, 95481129, 95481129, 64956746, 103936882, 103936882, 155241065, 169722927],[4188809, 4188809, 4188809, 4188809, 4188809, 3297785, 3297785, 2992192, 3297785, 3297785, 3773707, 4150265, 3297785, 3297785, 3297785, 3297785, 4150265, 4150265, 4150265, 4150265, 6196045, 3792967, 3792967, 2482666, 2241602]⟩,
⟨49888,92008844997,14763919568,0,0,0,0,[119251580, 119251580, 119251580, 119251580, 119251580, 130003144, 130003144, 140441353, 130003144, 130003144, 114236347, 100614904, 130003144, 130003144, 130003144, 130003144, 100614904, 100614904, 100614904, 100614904, 68067672, 108696196, 105619888, 155844456, 170961282],[3288304, 3288304, 3288304, 3288304, 3288304, 2992647, 2992647, 2763522, 2992647, 2992647, 3435007, 3933338, 2992647, 2992647, 2992647, 2992647, 3933338, 3933338, 3933338, 3933338, 5906617, 3627556, 3734474, 2472622, 2223297]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[97808022, 97808022, 97808022, 97808022, 97808022, 120359971, 120359971, 130023911, 120359971, 120359971, 105762699, 95481129, 120359971, 120359971, 120359971, 120359971, 95481129, 95481129, 95481129, 95481129, 65362682, 106964169, 103936882, 155319800, 169722927],[4051942, 4051942, 4051942, 4051942, 4051942, 3257283, 3257283, 2992192, 3257283, 3257283, 3729511, 4150265, 3257283, 3257283, 3257283, 3257283, 4150265, 4150265, 4150265, 4150265, 6154388, 3687753, 3792967, 2481355, 2241602]⟩,
⟨58946,96561217822,19520396659,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 142295065, 122380763, 122380763, 107538409, 101528424, 122380763, 122380763, 122380763, 122380763, 101528424, 101528424, 101528424, 101528424, 65929531, 108382314, 105919368, 155429745, 170618047],[3862064, 3862064, 3862064, 3862064, 3862064, 3200727, 3200727, 2722832, 3200727, 3200727, 3667796, 3894737, 3200727, 3200727, 3200727, 3200727, 3894737, 3894737, 3894737, 3894737, 6100610, 3638465, 3724066, 2479525, 2227441]⟩,
⟨51784,89519080514,15911801870,0,0,0,0,[84977376, 84977376, 84977376, 84977376, 84977376, 114590027, 114590027, 133599626, 114590027, 114590027, 100692535, 95481129, 114590027, 114590027, 114590027, 114590027, 95481129, 95481129, 95481129, 95481129, 63744164, 103936882, 104514562, 155005874, 170267230],[4691956, 4691956, 4691956, 4691956, 4691956, 3422715, 3422715, 2913702, 3422715, 3422715, 3930057, 4150265, 3422715, 3422715, 3422715, 3422715, 4150265, 4150265, 4150265, 4150265, 6320479, 3792967, 3772890, 2486581, 2232541]⟩,
⟨46746,89519080514,13232027496,0,0,0,0,[126458483, 126458483, 126458483, 126458483, 126458483, 119115948, 119115948, 130023911, 119115948, 119115948, 117084230, 95481128, 133244090, 133244090, 133244090, 133244090, 95481128, 95481128, 95481128, 95481128, 68976784, 103936882, 103936882, 156020787, 169722927],[3086604, 3086604, 3086604, 3086604, 3086604, 3292100, 3292100, 2992192, 3292100, 3292100, 3348962, 4150265, 2921507, 2921507, 2921507, 2921507, 4150265, 4150265, 4150265, 4150265, 5824134, 3792967, 3792967, 2469686, 2241602]⟩,
⟨49416,89519080514,15110927439,0,0,0,0,[102380079, 102380079, 102380079, 102380079, 102380079, 119115948, 119115948, 130023911, 119115948, 119115948, 107569395, 95481128, 122416026, 122416026, 122416026, 122416026, 95481128, 95481128, 95481128, 95481128, 65939422, 103936882, 103936882, 155431663, 169722927],[3858750, 3858750, 3858750, 3858750, 3858750, 3292100, 3292100, 2992192, 3292100, 3292100, 3666719, 4150265, 3199740, 3199740, 3199740, 3199740, 4150265, 4150265, 4150265, 4150265, 6099712, 3792967, 3792967, 2479493, 2241602]⟩,
⟨48940,90421509606,15394306768,0,0,0,0,[78366912, 78366912, 78366912, 78366912, 78366912, 111617301, 111617301, 130023911, 111617301, 111617301, 98080341, 95481128, 111617301, 111617301, 111617301, 111617301, 95481128, 95481128, 95481128, 95481128, 62910290, 105661922, 103936882, 154844137, 169722927],[5104695, 5104695, 5104695, 5104695, 5104695, 3526033, 3526033, 2992192, 3526033, 3526033, 4040436, 4150265, 3526033, 3526033, 3526033, 3526033, 4150265, 4150265, 4150265, 4150265, 6406051, 3733013, 3792967, 2489273, 2241602]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 107859302, 95481128, 122745945, 122745945, 122745945, 122745945, 95481128, 95481128, 95481128, 95481128, 66031967, 105959550, 103936882, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3257283, 3257283, 2992192, 3257283, 3257283, 3656643, 4150265, 3190507, 3190507, 3190507, 3190507, 4150265, 4150265, 4150265, 4150265, 6091316, 3722669, 3792967, 2479194, 2241602]⟩,
⟨50132,89519080514,15313753436,0,0,0,0,[82758200, 82758200, 82758200, 82758200, 82758200, 113592063, 113592063, 151356945, 113592063, 113592063, 99815604, 95481128, 113592063, 113592063, 113592063, 113592063, 95481128, 95481128, 95481128, 95481128, 63464227, 103936882, 107383374, 154951578, 170222292],[4823885, 4823885, 4823885, 4823885, 4823885, 3457400, 3457400, 2547320, 3457400, 3457400, 3967112, 4150265, 3457400, 3457400, 3457400, 3457400, 4150265, 4150265, 4150265, 4150265, 6349206, 3792967, 3673184, 2487484, 2233289]⟩,
⟨45067,89519080514,14715101231,0,0,0,0,[92614411, 92614411, 92614411, 92614411, 92614411, 118024404, 118024404, 130023911, 118024404, 118024404, 103710389, 95481128, 118024404, 118024404, 118024404, 118024404, 95481128, 95481128, 95481128, 95481128, 64707535, 103936882, 103936882, 155192728, 169722927],[4288550, 4288550, 4288550, 4288550, 4288550, 3322649, 3322649, 2992192, 3322649, 3322649, 3802538, 4150265, 3322649, 3322649, 3322649, 3322649, 4150265, 4150265, 4150265, 4150265, 6221618, 3792967, 3792967, 2483470, 2241602]⟩]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 101716117916616984 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 ![5000000000000,1490000000000,0,0] 101716117916616984 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 101716117916616984 ≤ 104062360178211926 := by decide +kernel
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
  | none => ![749892790925,89877077517,17813677469,587778713]
  | some i => match i.val with
    | 1 => ![440467767738,125565171267,17843684407,406863627]
    | 3 => ![440467767738,125565171267,17843684407,406863627]
    | 4 => ![440467767738,125565171267,17843684407,406863627]
    | 5 => ![757044017985,89877077517,17813677469,587778713]
    | 7 => ![958535811839,91635954691,19254775941,537681417]
    | 9 => ![783110027085,91719107214,17837919685,587778713]
    | 10 => ![828644211839,96530411247,19528433398,529107289]
    | 12 => ![679181811839,89877077517,19467793049,651984449]
    | 13 => ![1042990471785,89877077517,17813677469,587778713]
    | 15 => ![844091279085,89877077517,17813677469,587778713]
    | 16 => ![661206451765,89877077517,17813677469,670058722]
    | 17 => ![835221519565,90577989622,17838449130,587778713]
    | 18 => ![661206611839,89877077517,20836464201,670058722]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3832148, 3832148, 2992192, 3832148, 3832148, 3881050, 4256263, 3381828, 3381828, 3381828, 3381828, 4256263, 4256263, 4256263, 4256263, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3832148, 3832148, 2992192, 3832148, 3832148, 3881050, 4256263, 3381828, 3381828, 3381828, 3381828, 4256263, 4256263, 4256263, 4256263, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3832148, 3832148, 2992192, 3832148, 3832148, 3881050, 4256263, 3381828, 3381828, 3381828, 3381828, 4256263, 4256263, 4256263, 4256263, 6252044, 3394310, 3505918, 2602487, 2355825]⟩,
⟨53888,89876297514,17432848412,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912827, 130023911, 118912827, 118912827, 115826770, 101767890, 131813076, 131813076, 131813076, 131813076, 101767891, 101767890, 101767890, 101767890, 68872021, 115463910, 112196064, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2992192, 3297785, 3297785, 3384155, 3884618, 2952918, 2952918, 2952918, 2952918, 3884618, 3884618, 3884618, 3884618, 5833639, 3394310, 3505918, 2588085, 2355825]⟩,
⟨49888,91635174688,14844874545,0,0,0,0,[118337663, 118337663, 118337663, 118337663, 118337663, 130099346, 130099346, 140545279, 130099346, 130099346, 125656586, 106952881, 142999595, 142999595, 142999595, 142999595, 106952881, 106952881, 106952881, 106952881, 72009932, 117213216, 113895860, 149516668, 164080809],[3313882, 3313882, 3313882, 3313882, 3313882, 2990536, 2990536, 2761241, 2990536, 2990536, 3109047, 3688146, 2707367, 2707367, 2707367, 2707367, 3688146, 3688146, 3688146, 3688146, 5572937, 3345352, 3446841, 2577953, 2335520]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[96680180, 96680180, 96680180, 96680180, 96680180, 120359971, 120359971, 130023911, 120359971, 120359971, 117098404, 101767890, 133260220, 133260220, 133260220, 133260220, 101767890, 101767890, 101767890, 101767890, 69277957, 115463910, 112196064, 148986778, 162860960],[4099599, 4099599, 4099599, 4099599, 4099599, 3257283, 3257283, 2992192, 3257283, 3257283, 3348565, 3884618, 2921152, 2921152, 2921152, 2921152, 3884618, 3884618, 3884618, 3884618, 5796809, 3394310, 3505918, 2586774, 2355825]⟩,
⟨58946,96529631244,19527387042,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122887954, 122887954, 142346089, 122887954, 122887954, 119319793, 107840331, 135788203, 135788203, 135788203, 135788203, 107840331, 107840331, 107840331, 107840331, 69987077, 117512622, 114186793, 149124318, 163756080],[3862064, 3862064, 3862064, 3862064, 3862064, 3186533, 3186533, 2721712, 3186533, 3186533, 3286395, 3657302, 2865662, 2865662, 2865662, 2865662, 3657302, 3657302, 3657302, 3657302, 5733898, 3336972, 3436730, 2584485, 2340925]⟩,
⟨51784,89876297514,15832099148,0,0,0,0,[83849534, 83849534, 83849534, 83849534, 83849534, 114590027, 114590027, 142100291, 114590027, 114590027, 112028240, 101767890, 127490276, 127490276, 127490276, 127490276, 101767891, 101767891, 101767891, 101767891, 67659439, 115463910, 114147083, 148672852, 163382424],[4759006, 4759006, 4759006, 4759006, 4759006, 3422715, 3422715, 2727107, 3422715, 3422715, 3511751, 3884618, 3057727, 3057727, 3057727, 3057727, 3884618, 3884618, 3884618, 3884618, 5943656, 3394310, 3438110, 2592000, 2347145]⟩,
⟨46746,89876297514,13155014998,0,0,0,0,[128764178, 128764178, 128764178, 128764178, 128764178, 119115948, 119115948, 130023911, 119115948, 119115948, 129776733, 101767890, 147688401, 147688401, 147688401, 147688401, 101767890, 101767890, 101767890, 101767890, 73325181, 115463910, 112196064, 149771773, 162860960],[3022074, 3022074, 3022074, 3022074, 3022074, 3292100, 3292100, 2992192, 3292100, 3292100, 2997617, 3884618, 2608387, 2608387, 2608387, 2608387, 3884618, 3884618, 3884618, 3884618, 5468281, 3394310, 3505918, 2573707, 2355825]⟩,
⟨49416,89876297514,15033983218,0,0,0,0,[104208733, 104208733, 104208733, 104208733, 104208733, 119115948, 119115948, 130023911, 119115948, 119115948, 120073391, 101767890, 136645812, 136645812, 136645812, 136645812, 101767890, 101767890, 101767890, 101767890, 70227643, 115463910, 112196064, 149170978, 162860960],[3783519, 3783519, 3783519, 3783519, 3783519, 3292100, 3292100, 2992192, 3292100, 3292100, 3265304, 3884618, 2846836, 2846836, 2846836, 2846836, 3884618, 3884618, 3884618, 3884618, 5714755, 3394310, 3505918, 2583708, 2355825]⟩,
⟨48940,89876297514,15507716890,0,0,0,0,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 130023911, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 112196064, 148618556, 162860960],[4890935, 4890935, 4890935, 4890935, 4890935, 3457400, 3457400, 2992192, 3457400, 3457400, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5969055, 3394310, 3505918, 2592903, 2355825]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 119640685, 101767890, 136153385, 136153385, 136153385, 136153385, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3257283, 3257283, 2992192, 3257283, 3257283, 3277414, 3884618, 2857646, 2857646, 2857646, 2857646, 3884618, 3884618, 3884618, 3884618, 5725747, 3394310, 3505918, 2584154, 2355825]⟩,
⟨50132,89876297514,15235841404,0,0,0,0,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 152090592, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 115761082, 148618556, 163337486],[4890935, 4890935, 4890935, 4890935, 4890935, 3457400, 3457400, 2535108, 3457400, 3457400, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5969055, 3394310, 3385993, 2592903, 2347893]⟩,
⟨45067,89876297514,14646932911,0,0,0,0,[92579285, 92579285, 92579285, 92579285, 92579285, 118515798, 118515798, 130023911, 118515798, 118515798, 115477893, 101767890, 131416047, 131416047, 131416047, 131416047, 101767890, 101767890, 101767890, 101767890, 68760651, 115463910, 112196064, 148886442, 162860960],[4290323, 4290323, 4290323, 4290323, 4290323, 3308896, 3308896, 2992192, 3308896, 3308896, 3393919, 3884618, 2961633, 2961633, 2961633, 2961633, 3884618, 3884618, 3884618, 3884618, 5843744, 3394310, 3505918, 2588444, 2355825]⟩]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 101807309918334332 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 ![5000000000000,1490000000000,0,0] 101807309918334332 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 101807309918334332 ≤ 104153552179929274 := by decide +kernel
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
  | none => ![749892774948,89877077517,17813677445,587778713]
  | some i => match i.val with
    | 1 => ![440467756696,125565171267,17843684407,406863627]
    | 3 => ![440467756696,125565171267,17843684407,406863627]
    | 4 => ![440467756696,125565171267,17843684407,406863627]
    | 5 => ![757044002008,89877077517,17813677445,587778713]
    | 7 => ![958535800797,91635954691,19254775941,537681417]
    | 9 => ![783110011108,91719107214,17837919685,587778713]
    | 10 => ![828644200797,96530411247,19528433398,529107289]
    | 12 => ![679181800797,89877077517,19467809183,651984449]
    | 13 => ![1042990455808,89877077517,17813677445,587778713]
    | 15 => ![844091263108,89877077517,17813677445,587778713]
    | 16 => ![661206435788,89877077517,17813677445,670058722]
    | 17 => ![835221503588,90577989622,17838449130,587778713]
    | 18 => ![661206600797,89877077517,20836480335,670058722]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411047, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3832148, 3832148, 2992192, 3832148, 3832148, 3881050, 4256263, 3381828, 3381828, 3381828, 3381828, 4256263, 4256263, 4256263, 4256263, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3832148, 3832148, 2992192, 3832148, 3832148, 3881050, 4256263, 3381828, 3381828, 3381828, 3381828, 4256263, 4256263, 4256263, 4256263, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,125564391264,17842608695,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411047, 115463910, 112196064, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 3832148, 3832148, 2992192, 3832148, 3832148, 3881050, 4256263, 3381828, 3381828, 3381828, 3381828, 4256263, 4256263, 4256263, 4256263, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,89876297514,17432848412,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912827, 130023911, 118912827, 118912827, 115826770, 101767890, 131813076, 131813076, 131813076, 131813076, 101767891, 101767891, 101767891, 101767891, 68872021, 115463910, 112196064, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3297785, 3297785, 2992192, 3297785, 3297785, 3384155, 3884618, 2952918, 2952918, 2952918, 2952918, 3884618, 3884618, 3884618, 3884618, 5833639, 3394310, 3505918, 2483125, 2241602]⟩,
⟨49888,91635174688,14844874545,0,0,0,0,[118337663, 118337663, 118337663, 118337663, 118337663, 130099346, 130099346, 140545279, 130099346, 130099346, 125656586, 106952881, 142999595, 142999595, 142999595, 142999595, 106952881, 106952881, 106952881, 106952881, 72009932, 117213216, 113895860, 155822096, 170942776],[3313882, 3313882, 3313882, 3313882, 3313882, 2990536, 2990536, 2761241, 2990536, 2990536, 3109047, 3688146, 2707367, 2707367, 2707367, 2707367, 3688146, 3688146, 3688146, 3688146, 5572937, 3345352, 3446841, 2472994, 2223520]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[96680180, 96680180, 96680180, 96680180, 96680180, 120359971, 120359971, 130023911, 120359971, 120359971, 117098404, 101767890, 133260220, 133260220, 133260220, 133260220, 101767890, 101767890, 101767890, 101767890, 69277957, 115463910, 112196064, 155292205, 169722927],[4099599, 4099599, 4099599, 4099599, 4099599, 3257283, 3257283, 2992192, 3257283, 3257283, 3348565, 3884618, 2921152, 2921152, 2921152, 2921152, 3884618, 3884618, 3884618, 3884618, 5796809, 3394310, 3505918, 2481814, 2241602]⟩,
⟨58946,96529631244,19527387042,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122887954, 122887954, 142346089, 122887954, 122887954, 119319793, 107840331, 135788203, 135788203, 135788203, 135788203, 107840331, 107840331, 107840331, 107840331, 69987077, 117512622, 114186793, 155429745, 170618047],[3862064, 3862064, 3862064, 3862064, 3862064, 3186533, 3186533, 2721712, 3186533, 3186533, 3286395, 3657302, 2865662, 2865662, 2865662, 2865662, 3657302, 3657302, 3657302, 3657302, 5733898, 3336972, 3436730, 2479525, 2227441]⟩,
⟨51784,89876297514,15832099148,0,0,0,0,[83849534, 83849534, 83849534, 83849534, 83849534, 114590027, 114590027, 142100291, 114590027, 114590027, 112028240, 101767890, 127490276, 127490276, 127490276, 127490276, 101767891, 101767891, 101767891, 101767891, 67659439, 115463910, 114147083, 154978279, 170244391],[4759006, 4759006, 4759006, 4759006, 4759006, 3422715, 3422715, 2727107, 3422715, 3422715, 3511751, 3884618, 3057727, 3057727, 3057727, 3057727, 3884618, 3884618, 3884618, 3884618, 5943656, 3394310, 3438110, 2487040, 2232921]⟩,
⟨46746,89876297514,13155014998,0,0,0,0,[128764178, 128764178, 128764178, 128764178, 128764178, 119115948, 119115948, 130023911, 119115948, 119115948, 129776733, 101767890, 147688401, 147688401, 147688401, 147688401, 101767890, 101767890, 101767890, 101767890, 73325181, 115463910, 112196064, 156077200, 169722927],[3022074, 3022074, 3022074, 3022074, 3022074, 3292100, 3292100, 2992192, 3292100, 3292100, 2997617, 3884618, 2608387, 2608387, 2608387, 2608387, 3884618, 3884618, 3884618, 3884618, 5468281, 3394310, 3505918, 2468747, 2241602]⟩,
⟨49416,89876297514,15033983218,0,0,0,0,[104208733, 104208733, 104208733, 104208733, 104208733, 119115948, 119115948, 130023911, 119115948, 119115948, 120073391, 101767890, 136645812, 136645812, 136645812, 136645812, 101767891, 101767890, 101767890, 101767890, 70227643, 115463910, 112196064, 155476405, 169722927],[3783519, 3783519, 3783519, 3783519, 3783519, 3292100, 3292100, 2992192, 3292100, 3292100, 3265304, 3884618, 2846836, 2846836, 2846836, 2846836, 3884618, 3884618, 3884618, 3884618, 5714755, 3394310, 3505918, 2478748, 2241602]⟩,
⟨48940,89876297514,15507716890,0,0,0,0,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 130023911, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 112196064, 154923983, 169722927],[4890935, 4890935, 4890935, 4890935, 4890935, 3457400, 3457400, 2992192, 3457400, 3457400, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5969055, 3394310, 3505918, 2487944, 2241602]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 119640685, 101767890, 136153385, 136153385, 136153385, 136153385, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3257283, 3257283, 2992192, 3257283, 3257283, 3277414, 3884618, 2857646, 2857646, 2857646, 2857646, 3884618, 3884618, 3884618, 3884618, 5725747, 3394310, 3505918, 2479194, 2241602]⟩,
⟨50132,89876297514,15235841404,0,0,0,0,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 152090592, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67379502, 115463910, 115761082, 154923983, 170199453],[4890935, 4890935, 4890935, 4890935, 4890935, 3457400, 3457400, 2535108, 3457400, 3457400, 3542228, 3884618, 3085657, 3085657, 3085657, 3085657, 3884618, 3884618, 3884618, 3884618, 5969055, 3394310, 3385993, 2487944, 2233670]⟩,
⟨45067,89876297514,14646932911,0,0,0,0,[92579285, 92579285, 92579285, 92579285, 92579285, 118515798, 118515798, 130023911, 118515798, 118515798, 115477893, 101767890, 131416047, 131416047, 131416047, 131416047, 101767890, 101767890, 101767890, 101767890, 68760651, 115463910, 112196064, 155191869, 169722927],[4290323, 4290323, 4290323, 4290323, 4290323, 3308896, 3308896, 2992192, 3308896, 3308896, 3393919, 3884618, 2961633, 2961633, 2961633, 2961633, 3884618, 3884618, 3884618, 3884618, 5843744, 3394310, 3505918, 2483485, 2241602]⟩]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 103850192370494175 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 ![5000000000000,1490000000000,0,0] 103850192370494175 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 103850192370494175 ≤ 106196434632089117 := by decide +kernel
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
  | none => ![1128983669396,113046568489,19631197935,497790700]
  | some i => match i.val with
    | 1 => ![440467522995,123556834866,18296929967,407526438]
    | 3 => ![440467522995,123556834866,18296929967,407526438]
    | 4 => ![440467522995,123556834866,18296929967,407526438]
    | 5 => ![1071753231742,91823254502,18266922480,535225660]
    | 7 => ![1138480469396,93036605303,19672478890,495879308]
    | 9 => ![1001534081502,91837873729,18328924380,563839060]
    | 10 => ![1172989269396,92790378088,20356135065,477499756]
    | 12 => ![1001534081502,91823254502,21319389434,563839060]
    | 13 => ![1376060935262,91823254502,18266922480,535225660]
    | 15 => ![1108680326262,91823254502,18266922480,535225660]
    | 16 => ![1080944119462,92087744089,18573378780,526648988]
    | 17 => ![1197915231842,91823254502,18266922480,535225660]
    | 18 => ![1214330869396,93180851330,22116389866,460045648]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199363, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 3110095, 4166943, 2708302, 2708302, 2708302, 2708302, 4166943, 4166943, 4166943, 4166943, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 3110095, 4166943, 2708302, 2708302, 2708302, 2708302, 4166943, 4166943, 4166943, 4166943, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3678870, 3678870, 2919571, 3678870, 3678870, 3110095, 4166943, 2708302, 2708302, 2708302, 2708302, 4166943, 4166943, 4166943, 4166943, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422441, 133332273, 123422441, 123422441, 145006297, 107168382, 165019935, 165019935, 165019935, 165019935, 107168382, 107168382, 107168382, 107168382, 73191624, 127199362, 123599381, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3171574, 3171574, 2919571, 3171574, 3171574, 2663318, 3680656, 2319887, 2319887, 2319887, 2319887, 3680656, 3680656, 3680656, 3680656, 5478908, 3065869, 3166622, 2390250, 2169350]⟩,
⟨49888,93035825300,14541426198,0,0,0,0,[109469221, 109469221, 109469221, 109469221, 109469221, 132921592, 132921592, 143594128, 132921592, 132921592, 148261592, 112225484, 168724523, 168724523, 168724523, 168724523, 112225484, 112225484, 112225484, 112225484, 74230791, 128905521, 125257251, 160994494, 176590023],[3600690, 3600690, 3600690, 3600690, 3600690, 2928586, 2928586, 2694316, 2928586, 2928586, 2598845, 3504895, 2258221, 2258221, 2258221, 2258221, 3504895, 3504895, 3504895, 3504895, 5396220, 3018118, 3120223, 2386895, 2155342]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841372, 133784840, 123841372, 123841372, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127219919, 123672496, 160580834, 175498601],[4115609, 4115609, 4115609, 4115609, 4115609, 3159849, 3159849, 2909637, 3159849, 3159849, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5565923, 3065293, 3164576, 2393780, 2168518]⟩,
⟨58946,92789598085,20355088709,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 134479718, 134479718, 148387707, 134479718, 134479718, 149945107, 113499808, 170640395, 170640395, 170640395, 170640395, 113499808, 113499808, 113499808, 113499808, 74768209, 128559287, 126031685, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 2894384, 2894384, 2596746, 2894384, 2894384, 2570822, 3460606, 2227171, 2227171, 2227171, 2227171, 3460606, 3460606, 3460606, 3460606, 5353526, 3027808, 3098549, 2385159, 2154300]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96301307, 96301307, 96301307, 96301307, 96301307, 123422442, 123422442, 155615372, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199362, 127199363, 160580834, 176247657],[4115609, 4115609, 4115609, 4115609, 4115609, 3171574, 3171574, 2476435, 3171574, 3171574, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5565923, 3065869, 3065869, 2393780, 2159475]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 159852009, 107168383, 170456466, 181914640, 181914640, 181914640, 107168383, 107168383, 107168383, 107168383, 77930729, 127199363, 123599381, 161712130, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2405912, 3680656, 2229391, 2091058, 2091058, 2091058, 3680656, 3680656, 3680656, 3680656, 5134855, 3065869, 3166622, 2374949, 2169350]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 146807789, 107168383, 167070068, 167070068, 167070068, 167070068, 107168383, 107168383, 107168383, 107168383, 73766703, 127199362, 123599381, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3171574, 3171574, 2919571, 3171574, 3171574, 2623774, 3680656, 2285761, 2285761, 2285761, 2285761, 3680656, 3680656, 3680656, 3680656, 5433148, 3065869, 3166622, 2388393, 2169350]⟩,
⟨48940,92086964086,15047873888,0,0,0,0,[103936882, 103936882, 103936882, 103936882, 103936882, 125493093, 125493093, 135569180, 125493093, 125493093, 145454668, 108270744, 165530190, 165530190, 165530190, 165530190, 108270744, 108270744, 108270744, 108270744, 73334754, 127571276, 123960768, 160820700, 175770217],[3792967, 3792967, 3792967, 3792967, 3792967, 3113622, 3113622, 2870469, 3113622, 3113622, 2653476, 3642343, 2311394, 2311394, 2311394, 2311394, 3642343, 3642343, 3642343, 3642343, 5467519, 3055460, 3156508, 2389787, 2165239]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 151161141, 107168382, 170456466, 172024265, 172024265, 170456466, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2550580, 3680656, 2229391, 2210463, 2210463, 2229391, 3680656, 3680656, 3680656, 3680656, 5326685, 3065869, 3166622, 2383906, 2169350]⟩,
⟨50132,93180071327,14515260549,0,0,0,0,[116762535, 116762535, 116762535, 116762535, 116762535, 137198424, 137198424, 161432899, 137198424, 137198424, 151961975, 115026461, 172935630, 172935630, 172935630, 172935630, 115026461, 115026461, 115026461, 115026461, 75412042, 129108353, 128139222, 161223608, 176779649],[3357965, 3357965, 3357965, 3357965, 3357965, 2834706, 2834706, 2379597, 2834706, 2834706, 2537249, 3407547, 2199461, 2199461, 2199461, 2199461, 3407547, 3407547, 3407547, 3407547, 5309009, 3012442, 3039565, 2383081, 2153052]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 147798282, 111874785, 168197268, 168197268, 168197268, 168197268, 111874785, 111874785, 111874785, 111874785, 74082892, 128822624, 125176701, 160965808, 176566281],[3632427, 3632427, 3632427, 3632427, 3632427, 2938716, 2938716, 2705261, 2938716, 2938716, 2606558, 3517084, 2266998, 2266998, 2266998, 2266998, 3517084, 3517084, 3517084, 3517084, 5407989, 3020438, 3122477, 2387372, 2155628]⟩]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 113643872972903797 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 ![5000000000000,1490000000000,0,0] 113643872972903797 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 113643872972903797 ≤ 116090546974356573 := by decide +kernel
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
  | none => ![1049733769022,94538693319,18697741226,537009665]
  | some i => match i.val with
    | 1 => ![440467522995,123556834866,18296929967,407526438]
    | 3 => ![440467522995,123556834866,18296929967,407526438]
    | 4 => ![440467522995,123556834866,18296929967,407526438]
    | 5 => ![1071753231742,91823254502,18266922480,533132414]
    | 7 => ![1143590934322,93026739389,19661047538,494105758]
    | 9 => ![1007758009502,91837873729,18328924380,560374604]
    | 10 => ![1172989269396,93128337329,20281341764,477499374]
    | 12 => ![1007758069396,91823254502,21319389434,560374604]
    | 13 => ![1376060935262,91823254502,18266922480,533132414]
    | 15 => ![1108680326262,91823254502,18266922480,533132414]
    | 16 => ![1080944119462,92087744089,18573378780,524555742]
    | 17 => ![1197915231842,91823254502,18266922480,533132414]
    | 18 => ![1232252869396,92480070097,21919212058,453567777]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002779, 127199363, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 3118593, 4176654, 2715887, 2715887, 2715887, 2715887, 4176654, 4176654, 4176654, 4176654, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002778, 127199363, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 3118593, 4176654, 2715887, 2715887, 2715887, 2715887, 4176654, 4176654, 4176654, 4176654, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 3118593, 4176654, 2715887, 2715887, 2715887, 2715887, 4176654, 4176654, 4176654, 4176654, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 144702660, 107168383, 164674390, 164674390, 164674390, 164674390, 107168382, 107168383, 107168383, 107168383, 73191624, 127199363, 123599381, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3171574, 3171574, 2919571, 3171574, 3171574, 2669983, 3680656, 2325639, 2325639, 2325639, 2325639, 3680656, 3680656, 3680656, 3680656, 5478908, 3065869, 3166622, 2390250, 2169350]⟩,
⟨49888,93025959386,14543563630,0,0,0,0,[109960608, 109960608, 109960608, 109960608, 109960608, 131382611, 131382611, 143510688, 131382611, 131382611, 148207268, 112184364, 168662701, 168662701, 168662701, 168662701, 112184364, 112184364, 112184364, 112184364, 74310378, 128891648, 125243771, 161009931, 176602799],[3583611, 3583611, 3583611, 3583611, 3583611, 2962367, 2962367, 2696148, 2962367, 2962367, 2599750, 3506324, 2259250, 2259250, 2259250, 2259250, 3506324, 3506324, 3506324, 3506324, 5389888, 3018507, 3120600, 2386638, 2155187]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841373, 133784840, 123841372, 123841372, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72194998, 127219919, 123672496, 160599634, 175498601],[4090321, 4090321, 4090321, 4090321, 4090321, 3159849, 3159849, 2909637, 3159849, 3159849, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5558211, 3065293, 3164576, 2393467, 2168518]⟩,
⟨58946,93127557326,20280295408,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 147841771, 133014760, 133014760, 149641470, 113269972, 170294850, 170294850, 170294850, 170294850, 113269972, 113269972, 113269972, 113269972, 74768209, 129034510, 125943486, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 2926540, 2926540, 2605834, 2926540, 2926540, 2575876, 3468594, 2232082, 2232082, 2232082, 2232082, 3468594, 3468594, 3468594, 3468594, 5353526, 3014508, 3101017, 2385159, 2154300]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123422442, 123422442, 155615372, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72194998, 127199363, 127199363, 160599634, 176263217],[4090321, 4090321, 4090321, 4090321, 4090321, 3171574, 3171574, 2476435, 3171574, 3171574, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5558211, 3065869, 3065869, 2393467, 2159287]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 159548372, 107168383, 181569095, 181569095, 181569095, 181569095, 107168382, 107168383, 107168383, 107168383, 77930729, 127199363, 123599381, 161712130, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2410967, 3680656, 2095230, 2095230, 2095230, 2095230, 3680656, 3680656, 3680656, 3680656, 5134855, 3065869, 3166622, 2374949, 2169350]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 146504152, 107168382, 166724523, 166724523, 166724523, 166724523, 107168382, 107168382, 107168382, 107168382, 73766703, 127199362, 123599381, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3171574, 3171574, 2919571, 3171574, 3171574, 2630439, 3680656, 2291513, 2291513, 2291513, 2291513, 3680656, 3680656, 3680656, 3680656, 5433148, 3065869, 3166622, 2388393, 2169350]⟩,
⟨48940,92086964086,15047873888,0,0,0,0,[103936882, 103936882, 103936882, 103936882, 103936882, 125493093, 125493093, 135569180, 125493093, 125493093, 145151030, 108270744, 165184645, 165184645, 165184645, 165184645, 108270744, 108270744, 108270744, 108270744, 73334754, 127571276, 123960768, 160820700, 175770217],[3792967, 3792967, 3792967, 3792967, 3792967, 3113622, 3113622, 2870469, 3113622, 3113622, 2660141, 3642343, 2317146, 2317146, 2317146, 2317146, 3642343, 3642343, 3642343, 3642343, 5467519, 3055460, 3156508, 2389787, 2165239]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 150857503, 107168382, 170456466, 171678720, 171678720, 171678720, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2555634, 3680656, 2229391, 2214635, 2214635, 2214635, 3680656, 3680656, 3680656, 3680656, 5326685, 3065869, 3166622, 2383906, 2169350]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 132319170, 132319170, 159993644, 132319170, 132319170, 152532661, 115458438, 170456466, 173585082, 173585082, 173585082, 115458438, 115458438, 115458438, 115458438, 75691147, 128122946, 127906701, 161277743, 176824454],[3309736, 3309736, 3309736, 3309736, 3309736, 2941809, 2941809, 2403555, 2941809, 2941809, 2527750, 3394463, 2229391, 2191620, 2191620, 2191620, 3394463, 3394463, 3394463, 3394463, 5289710, 3040020, 3046072, 2382180, 2152511]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 143628426, 108632071, 163451892, 163451892, 163451892, 163451892, 108632071, 108632071, 108632071, 108632071, 72848703, 127693180, 124079222, 160726426, 175881827],[3919774, 3919774, 3919774, 3919774, 3919774, 3094627, 3094627, 2854375, 3094627, 3094627, 2693563, 3629785, 2345989, 2345989, 2345989, 2345989, 3629785, 3629785, 3629785, 3629785, 5506195, 3052048, 3153192, 2391357, 2163892]⟩]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 111225072343539131 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 ![5000000000000,1490000000000,0,0] 111225072343539131 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 111225072343539131 ≤ 113599915614150543 := by decide +kernel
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
  | none => ![1064199435721,91823254502,18163638069,528961440]
  | some i => match i.val with
    | 1 => ![440467522995,124014489300,18193645557,407526438]
    | 3 => ![440467522995,124014489300,18193645557,407526438]
    | 4 => ![440467522995,124014489300,18193645557,407526438]
    | 5 => ![1106728727561,91823254502,18163638069,528961440]
    | 7 => ![1211690869395,92753800121,20041318895,476401552]
    | 9 => ![1126814137761,91837873729,18225639969,527226432]
    | 10 => ![1172989269395,94268448581,20029025289,477499712]
    | 12 => ![1028754869395,91823254502,20028296159,548687271]
    | 13 => ![1376184420641,91823254502,18163638069,528961440]
    | 15 => ![1108680326261,91823254502,18163638069,528961440]
    | 16 => ![1116791958381,91823254502,18163638069,528961440]
    | 17 => ![1197915231841,91823254502,18163638069,528961440]
    | 18 => ![1232252869395,92480070097,21850540463,456354303]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124013709297,18192569845,135946600,2862185,100334165,3945200,[64841801, 64841801, 64841801, 64841801, 64841801, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199363, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2919571, 4013343, 4013343, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,124013709297,18192569845,135946601,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2919571, 4013343, 4013343, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,124013709297,18192569845,135946601,2862185,100334165,3945200,[64841801, 64841801, 64841801, 64841801, 64841801, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199362, 123599381, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2919571, 4013343, 4013343, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133332273, 122726252, 122726252, 145384611, 107168382, 165450463, 165450463, 165450463, 165450463, 107168383, 107168383, 107168383, 107168383, 73736308, 127199363, 123599381, 160898585, 175429710],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2919571, 3191058, 3191058, 2655014, 3680656, 2312721, 2312721, 2312721, 2312721, 3680656, 3680656, 3680656, 3680656, 5435567, 3065869, 3166622, 2388491, 2169350]⟩,
⟨49888,92753020118,14602695414,0,0,0,0,[116508670, 116508670, 116508670, 116508670, 116508670, 128553593, 128553593, 147040293, 128553593, 128553593, 150505210, 113923774, 170456466, 171277804, 171277804, 171277804, 113923774, 113923774, 113923774, 113923774, 75370925, 128507853, 125814002, 161215633, 176773049],[3365070, 3365070, 3365070, 3365070, 3365070, 3027968, 3027968, 2619175, 3027968, 3027968, 2561498, 3445871, 2229391, 2219475, 2219475, 2219475, 3445871, 3445871, 3445871, 3445871, 5311852, 3029248, 3104641, 2383213, 2153132]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 133784840, 123841373, 123841373, 146364489, 107391411, 166565583, 166565583, 166565583, 166565583, 107391411, 107391411, 107391411, 107391411, 74049108, 127219919, 123672496, 160959255, 175498601],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2909637, 3159849, 3159849, 2633505, 3672904, 2294159, 2294159, 2294159, 2294159, 3672904, 3672904, 3672904, 3672904, 5410677, 3065293, 3164576, 2387481, 2168518]⟩,
⟨58946,94267668578,20027978933,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 146753946, 126404937, 126404937, 148617144, 112494617, 169129148, 169129148, 169129148, 169129148, 112494617, 112494617, 112494617, 112494617, 74768209, 129430879, 125767740, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2624956, 3088102, 3088102, 2592927, 3495541, 2251486, 2251486, 2251486, 2251486, 3495541, 3495541, 3495541, 3495541, 5353526, 3005209, 3105936, 2385159, 2154300]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[98918669, 98918669, 98918669, 98918669, 98918669, 118397252, 118397252, 146945236, 118397252, 118397252, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72521987, 127199363, 125798645, 160663056, 176315709],[4005012, 4005012, 4005012, 4005012, 4005012, 3312214, 3312214, 2620757, 3312214, 3312214, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5532192, 3065869, 3105071, 2392412, 2158653]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 158530072, 107168383, 170456466, 170456466, 180410249, 180410249, 107168383, 107168383, 107168383, 107168383, 77932652, 127199363, 123599381, 161712503, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2427917, 3680656, 2229391, 2229391, 2109221, 2109221, 3680656, 3680656, 3680656, 3680656, 5134722, 3065869, 3166622, 2374943, 2169350]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133332273, 122834610, 122834610, 145479827, 107168382, 165558821, 165558821, 165558821, 165558821, 107168382, 107168382, 107168383, 107168383, 73766703, 127199363, 123599381, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3188026, 3188026, 2919571, 3188026, 3188026, 2652924, 3680656, 2310917, 2310917, 2310917, 2310917, 3680656, 3680656, 3680656, 3680656, 5433148, 3065869, 3166622, 2388393, 2169350]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[107383788, 107383788, 107383788, 107383788, 107383788, 123284951, 123284951, 133332273, 123284951, 123284951, 145875550, 107168383, 166009162, 166009162, 166009162, 166009162, 107168383, 107168383, 107168383, 107168383, 73893027, 127199363, 123599381, 160928982, 175429710],[3673169, 3673169, 3673169, 3673169, 3673169, 3175422, 3175422, 2919571, 3175422, 3175422, 2644238, 3680656, 2303421, 2303421, 2303421, 2303421, 3680656, 3680656, 3680656, 3680656, 5423097, 3065869, 3166622, 2387985, 2169350]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 149833178, 107168382, 170456466, 170456466, 170513018, 170513018, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2572685, 3680656, 2229391, 2229391, 2228709, 2228709, 3680656, 3680656, 3680656, 3680656, 5326685, 3065869, 3166622, 2383906, 2169350]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 129695169, 129695169, 160246289, 129695169, 129695169, 151508336, 114683083, 172419380, 170456466, 170456466, 172419380, 114683083, 114683083, 114683083, 114683083, 75691147, 128122946, 127947518, 161277743, 176824454],[3309736, 3309736, 3309736, 3309736, 3309736, 2999408, 2999408, 2399349, 2999408, 2999408, 2544800, 3419481, 2205693, 2229391, 2229391, 2205693, 3419481, 3419481, 3419481, 3419481, 5289710, 3040020, 3044930, 2382180, 2152511]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[102326819, 102326819, 102326819, 102326819, 102326819, 120365094, 120365094, 133332273, 120365094, 120365094, 143309813, 107168382, 163089305, 163089305, 163089305, 163089305, 107168382, 107168382, 107168382, 107168382, 73073983, 127199362, 123599381, 160770121, 175429710],[3861001, 3861001, 3861001, 3861001, 3861001, 3257140, 3257140, 2919571, 3257140, 3257140, 2700557, 3680656, 2352024, 2352024, 2352024, 2352024, 3680656, 3680656, 3680656, 3680656, 5488269, 3065869, 3166622, 2390629, 2169350]⟩]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 110478373529164082 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 ![5000000000000,1490000000000,0,0] 110478373529164082 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 110478373529164082 ≤ 112824615790759024 := by decide +kernel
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
  | none => ![1452973783403,111476029485,19927630687,462054272]
  | some i => match i.val with
    | 1 => ![440467315848,123923746437,18342320235,406356291]
    | 3 => ![436927793842,124232308729,18342320235,409865369]
    | 4 => ![436927793842,124232308729,18342320235,409865369]
    | 5 => ![1397627503663,100512438671,18312312747,482148837]
    | 7 => ![1410164745863,100512438671,18312312747,477373154]
    | 9 => ![1293568062343,100516355454,18328924047,522250655]
    | 10 => ![1529516179643,100693597509,19080628347,446623999]
    | 12 => ![1359988451497,101863292561,21638043077,496486298]
    | 13 => ![1820454356123,100512438671,18312312747,468126735]
    | 15 => ![1461173477483,100512438671,18312312747,468126735]
    | 16 => ![1658027381503,101679419315,19112188647,445740383]
    | 17 => ![1577561924263,100512438671,18312312747,468126735]
    | 18 => ![1731391651497,103970784172,22765305589,384407327]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 119449474, 116068829, 159603249, 175429710],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 4084810, 4479164, 3567569, 3567569, 3567569, 3567569, 4479164, 4479164, 4479164, 4479164, 6246387, 3282766, 3377380, 2410053, 2169350]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 119449474, 116068829, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 3218527, 3884618, 2805085, 2805085, 2805085, 2805085, 3884618, 3884618, 3884618, 3884618, 5545427, 3282766, 3377380, 2384581, 2169350]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 119449474, 116068829, 161171355, 175429710],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 3201409, 3884618, 2789806, 2789806, 2789806, 2789806, 3884618, 3884618, 3884618, 3884618, 5529891, 3282766, 3377380, 2383950, 2169350]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841372, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 119454982, 116088418, 160819163, 175448167],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 3360605, 3882093, 2931899, 2931899, 2931899, 2931899, 3882093, 3882093, 3882093, 3882093, 5674377, 3282611, 3376832, 2389813, 2169127]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 119704212, 116974861, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3779742, 2644356, 2644356, 2644356, 2644356, 3779742, 3779742, 3779742, 3779742, 5381991, 3275636, 3352023, 2377949, 2159044]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 121348983, 119991056, 161019792, 176610961],[3623983, 3623983, 3623983, 3623983, 3623983, 3008069, 3008069, 2437717, 3008069, 3008069, 3269918, 3589686, 2850955, 2850955, 2850955, 2850955, 3589686, 3589686, 3589686, 3589686, 5592069, 3229604, 3267608, 2386473, 2155089]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142372483, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 119449474, 116068829, 162410676, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2721132, 3884618, 2369781, 2369781, 2369781, 2369781, 3884618, 3884618, 3884618, 3884618, 5065034, 3282766, 3377380, 2363321, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 119449474, 116068829, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3282766, 3377380, 2381386, 2169350]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 134448442, 104645140, 153004894, 153004894, 153004894, 153004894, 104645140, 104645140, 104645140, 104645140, 76410972, 120420197, 117012078, 161920049, 176318461],[2934720, 2934720, 2934720, 2934720, 2934720, 3011732, 3011732, 2784139, 3011732, 3011732, 2895070, 3768352, 2519889, 2519889, 2519889, 2519889, 3768352, 3768352, 3768352, 3768352, 5239938, 3255598, 3350981, 2371488, 2158620]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767891, 101767891, 101767891, 75157854, 119449474, 116068829, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3282766, 3377380, 2375534, 2169350]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 166169509, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 124312441, 121320375, 162141653, 177539469],[2805888, 2805888, 2805888, 2805888, 2805888, 2571234, 2571234, 2300752, 2571234, 2571234, 2816507, 3329294, 2452088, 2452088, 2452088, 2452088, 3329294, 3329294, 3329294, 3329294, 5160938, 3146665, 3230405, 2367799, 2143879]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 121377400, 117942190, 161300664, 176843424],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 3142960, 3669745, 2737636, 2737636, 2737636, 2737636, 3669745, 3669745, 3669745, 3669745, 5476842, 3228809, 3324950, 2381798, 2152282]⟩]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 114023710966944082 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 ![5000000000000,1490000000000,0,0] 114023710966944082 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 114023710966944082 ≤ 116470384968396858 := by decide +kernel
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
  | none => ![1452973783402,111476029485,19927630687,462057454]
  | some i => match i.val with
    | 1 => ![440467315847,123355710055,18342320235,406356291]
    | 3 => ![436927793841,123355710055,18342320235,409865369]
    | 4 => ![436927793841,123355710055,18342320235,409865369]
    | 5 => ![1397627503662,100512438671,18312312746,482148837]
    | 7 => ![1410164745862,100512438671,18312312746,477373154]
    | 9 => ![1293568062342,100516355454,18328924046,522251431]
    | 10 => ![1529516179642,100693597509,19080628346,460438294]
    | 12 => ![1371638451496,101376771833,19401651146,492048594]
    | 13 => ![1820454356122,100512438671,18312312746,468127110]
    | 15 => ![1461173477482,100512438671,18312312746,468127110]
    | 16 => ![1658027381502,101679419315,19112188646,445740758]
    | 17 => ![1577561924262,100512438671,18312312746,468127110]
    | 18 => ![1731391651496,103970784172,22494481581,384407283]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 107387053, 117254177, 159603249, 175429710],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 4383151, 4150265, 3821376, 3821376, 3821376, 3821376, 4150265, 4150265, 4150265, 4150265, 6679821, 3673056, 3344206, 2410053, 2169350]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117254177, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4391869, 4150265, 3829680, 3829680, 3829680, 3829680, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3344206, 2410231, 2169350]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 117254177, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4391869, 4150265, 3829680, 3829680, 3829680, 3829680, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3344206, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729132, 123729132, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481129, 95481129, 95481129, 68298113, 113581567, 117254177, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 3394553, 4150265, 2962200, 2962200, 2962200, 2962200, 4150265, 4150265, 4150265, 4150265, 5885710, 3457764, 3344206, 2384581, 2169350]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481129, 132086289, 132086289, 132086289, 132086289, 95481129, 95481129, 95481129, 95481129, 68493359, 113734866, 117254177, 161171355, 175429710],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 3377436, 4150265, 2946921, 2946921, 2946921, 2946921, 4150265, 4150265, 4150265, 4150265, 5867995, 3452436, 3344206, 2383950, 2169350]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 112309167, 117273766, 160819163, 175448167],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 3569082, 4149667, 3110266, 3110266, 3110266, 3110266, 4149667, 4149667, 4149667, 4149667, 6032742, 3501987, 3343657, 2389813, 2169127]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 115194255, 117578126, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3214478, 4122610, 2801471, 2801471, 2801471, 2801471, 4122610, 4122610, 4122610, 4122610, 5704855, 3401857, 3335139, 2377949, 2159044]⟩,
⟨51784,101375991830,13266272372,0,0,0,0,[109731026, 109731026, 109731026, 109731026, 109731026, 129947364, 129947364, 141614962, 129947364, 129947364, 114187332, 98603814, 129947364, 129947364, 129947364, 129947364, 98603814, 98603814, 98603814, 98603814, 67893373, 113263781, 118538774, 161054982, 176640086],[3591591, 3591591, 3591591, 3591591, 3591591, 2993872, 2993872, 2737760, 2993872, 2993872, 3436711, 4018316, 2993872, 2993872, 2993872, 2993872, 4018316, 4018316, 4018316, 4018316, 5922431, 3468809, 3308253, 2385888, 2154737]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481129, 95481129, 95481129, 95481129, 74882969, 117323388, 117254177, 162410676, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2859192, 4150265, 2488926, 2488926, 2488926, 2488926, 4150265, 4150265, 4150265, 4150265, 5345591, 3342269, 3344206, 2363321, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481129, 95481129, 95481129, 69287740, 114358583, 117254177, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3307790, 4150265, 2884758, 2884758, 2884758, 2884758, 4150265, 4150265, 4150265, 4150265, 5795921, 3430759, 3344206, 2381386, 2169350]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 116765639, 118197426, 161920049, 176318461],[2934720, 2934720, 2934720, 2934720, 2934720, 3011732, 3011732, 2784139, 3011732, 3011732, 3039014, 4028687, 2644859, 2644859, 2644859, 2644859, 4028687, 4028687, 4028687, 4028687, 5545605, 3357878, 3317807, 2371488, 2158620]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481129, 95481129, 95481129, 71100308, 115781740, 117254177, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3148878, 4150265, 2742919, 2742919, 2742919, 2742919, 4150265, 4150265, 4150265, 4150265, 5645317, 3385415, 3344206, 2375534, 2169350]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 164192689, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 117662712, 122186355, 162141653, 177539469],[2805888, 2805888, 2805888, 2805888, 2805888, 2571234, 2571234, 2333658, 2571234, 2571234, 2954566, 3696737, 2571234, 2571234, 2571234, 2571234, 3696737, 3696737, 3696737, 3696737, 5454692, 3332772, 3206168, 2367799, 2143879]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 114258320, 119127538, 161300664, 176843424],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 3318986, 3908802, 2894751, 2894751, 2894751, 2894751, 3908802, 3908802, 3908802, 3908802, 5807507, 3434244, 3291776, 2381798, 2152282]⟩]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 111783075517705328 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 ![5000000000000,1490000000000,0,0] 111783075517705328 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 111783075517705328 ≤ 114229749519158104 := by decide +kernel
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
  | none => ![1459688673383,100544268972,18185486092,459994603]
  | some i => match i.val with
    | 1 => ![440467522996,126396155008,17853978880,406356315]
    | 3 => ![440467522996,126396155008,17853978880,406356315]
    | 4 => ![440467522996,126396155008,17853978880,406356315]
    | 5 => ![1397627503663,100512438671,17823971392,482148837]
    | 7 => ![1471048666223,100969962746,18354091192,456509287]
    | 9 => ![1417712913863,100512438671,17840582692,474497935]
    | 10 => ![1529516179643,100640187207,18618904452,446624000]
    | 12 => ![1359188051497,101855644556,21272147834,496791123]
    | 13 => ![1821038014903,100512438671,17823971392,468126736]
    | 15 => ![1461173477483,100512438671,17823971392,468126736]
    | 16 => ![1604940255203,101854501858,19378981492,429161319]
    | 17 => ![1577561924263,100512438671,17823971392,468126736]
    | 18 => ![1681933251497,105904718740,24071531514,415274775]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125518776331,17852903168,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,125518776331,17852903168,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,125518776331,17852903168,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767891, 101767891, 101767891, 101767891, 72355659, 119449474, 116068829, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 3218527, 3884618, 2805085, 2805085, 2805085, 2805085, 3884618, 3884618, 3884618, 3884618, 5545427, 3282766, 3377380, 2384581, 2169350]⟩,
⟨49888,100969182743,12822679081,0,0,0,0,[117683862, 117683862, 117683862, 117683862, 117683862, 126802494, 126802494, 137533076, 126802494, 126802494, 125326649, 103674796, 142624121, 142624121, 142624121, 142624121, 103674796, 103674796, 103674796, 103674796, 73499079, 120092824, 116693970, 161355261, 176018732],[3332180, 3332180, 3332180, 3332180, 3332180, 3076976, 3076976, 2827360, 3076976, 3076976, 3118281, 3804042, 2715609, 2715609, 2715609, 2715609, 3804042, 3804042, 3804042, 3804042, 5454444, 3264760, 3359884, 2380889, 2162239]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 122724653, 101767890, 139662999, 139662999, 139662999, 139662999, 101767891, 101767891, 101767891, 101767891, 72668460, 119449475, 116088418, 161194155, 175448167],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 3191103, 3884618, 2780607, 2780607, 2780607, 2780607, 3884618, 3884618, 3884618, 3884618, 5520537, 3282766, 3376832, 2383571, 2169127]⟩,
⟨58946,100639407204,18617858096,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 128179003, 104067721, 145870153, 145870153, 145870153, 145870153, 104067721, 104067721, 104067721, 104067721, 74409618, 119629109, 116974861, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3788420, 2644356, 2644356, 2644356, 2644356, 3788420, 3788420, 3788420, 3788420, 5381991, 3277738, 3352023, 2377949, 2159044]⟩,
⟨51784,101854864553,13159425667,0,0,0,0,[108734981, 108734981, 108734981, 108734981, 108734981, 120592134, 120592134, 158835084, 120592134, 120592134, 119869483, 109750074, 136413760, 136413760, 136413760, 136413760, 109750074, 109750074, 109750074, 109750074, 71757021, 121338229, 120135450, 161017374, 176608960],[3626208, 3626208, 3626208, 3626208, 3626208, 3250786, 3250786, 2422840, 3250786, 3250786, 3271011, 3590929, 2851930, 2851930, 2851930, 2851930, 3590929, 3590929, 3590929, 3590929, 5593061, 3229905, 3263567, 2386514, 2155113]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142400968, 101767891, 162055021, 162055021, 162055021, 162055021, 101767891, 101767891, 101767891, 101767891, 78949608, 119449474, 116068829, 162412439, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2720507, 3884618, 2369241, 2369241, 2369241, 2369241, 3884618, 3884618, 3884618, 3884618, 5064405, 3282766, 3377380, 2363292, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767891, 101767891, 101767891, 101767891, 73345286, 119449474, 116068829, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3282766, 3377380, 2381386, 2169350]⟩,
⟨48940,101853721855,13016280673,0,0,0,0,[128395180, 128395180, 128395180, 128395180, 128395180, 134235954, 134235954, 145014023, 134235954, 134235954, 131858578, 107361450, 150057580, 150057580, 150057580, 150057580, 107361450, 107361450, 107361450, 107361450, 75584226, 121336622, 117902567, 161759694, 177157499],[3032401, 3032401, 3032401, 3032401, 3032401, 2899734, 2899734, 2663149, 2899734, 2899734, 2951919, 3673946, 2568950, 2568950, 2568950, 2568950, 3673946, 3673946, 3673946, 3673946, 5297103, 3229950, 3326059, 2374157, 2148491]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 119449474, 116068829, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3282766, 3377380, 2375534, 2169350]⟩,
⟨50132,105903938737,11740078056,0,0,0,0,[134554597, 134554597, 134554597, 134554597, 134554597, 138510477, 138510477, 179268537, 138510477, 138510477, 135614687, 123079284, 154332104, 154332104, 154332104, 154332104, 123079284, 123079284, 123079284, 123079284, 76783266, 127031851, 123436610, 161992258, 177415823],[2892740, 2892740, 2892740, 2892740, 2892740, 2805906, 2805906, 2123004, 2805906, 2805906, 2869470, 3181178, 2497796, 2497796, 2497796, 2497796, 3181178, 3181178, 3181178, 3181178, 5214196, 3070557, 3171177, 2370286, 2145372]⟩,
⟨51867,100543488969,17558034153,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 124772447, 102459934, 141993428, 141993428, 141993428, 141993428, 102459934, 102459934, 102459934, 102459934, 73322165, 119494233, 116495144, 161320947, 175831393],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 3133791, 3855376, 2729453, 2729453, 2729453, 2729453, 3855376, 3855376, 3855376, 3855376, 5468521, 3281513, 3365449, 2381460, 2164501]⟩]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 112042838950685501 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 ![5000000000000,1490000000000,0,0] 112042838950685501 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 112042838950685501 ≤ 114417682221296913 := by decide +kernel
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
  | none => ![1314290100922,100512438671,17812151231,513893518]
  | some i => match i.val with
    | 1 => ![440467522995,126448530283,17842158719,406356315]
    | 3 => ![440467522995,126448531275,17842158719,406356315]
    | 4 => ![440467522995,126448530283,17842158719,406356315]
    | 5 => ![1417946311162,100512438671,17812151231,474409022]
    | 7 => ![1485681849282,100977158090,18350608631,456700715]
    | 9 => ![1438032052422,100516355454,17828762531,467662032]
    | 10 => ![1529516179642,100693597509,18607084291,446624000]
    | 12 => ![1387466941202,100715754317,20921058137,486019224]
    | 13 => ![1821052250482,100512438671,17812151231,468126736]
    | 15 => ![1461173477482,100512438671,17812151231,468126736]
    | 16 => ![1614460878682,101777926462,19278434831,431108999]
    | 17 => ![1577561924262,100512438671,17812151231,468126736]
    | 18 => ![1681817651496,105909233880,24064942849,418960419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449475, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 119449474, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767891, 139675955, 139675955, 139675955, 139675955, 101767891, 101767891, 101767891, 101767891, 72672094, 119449474, 116068829, 161194860, 175429710],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 3190784, 3884618, 2780323, 2780323, 2780323, 2780323, 3884618, 3884618, 3884618, 3884618, 5520248, 3282766, 3377380, 2383559, 2169350]⟩,
⟨49888,100976378087,12821120223,0,0,0,0,[118854514, 118854514, 118854514, 118854514, 118854514, 126486829, 126486829, 137593930, 126486829, 126486829, 126040531, 103704786, 143436532, 143436532, 143436532, 143436532, 103704786, 103704786, 103704786, 103704786, 73726967, 120102942, 116703802, 161399462, 176027996],[3299417, 3299417, 3299417, 3299417, 3299417, 3085811, 3085811, 2826025, 3085811, 3085811, 3098301, 3802775, 2697776, 2697776, 2697776, 2697776, 3802775, 3802775, 3802775, 3802775, 5436310, 3264477, 3359609, 2380153, 2162127]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 119454982, 116088418, 161255531, 175448167],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 3163360, 3882093, 2755845, 2755845, 2755845, 2755845, 3882093, 3882093, 3882093, 3882093, 5495358, 3282611, 3376832, 2382549, 2169127]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 119704212, 116974861, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3779742, 2644356, 2644356, 2644356, 2644356, 3779742, 3779742, 3779742, 3779742, 5381991, 3275636, 3352023, 2377949, 2159044]⟩,
⟨51784,100714974314,13413759462,0,0,0,0,[110997308, 110997308, 110997308, 110997308, 110997308, 121034072, 121034072, 156358659, 121034072, 121034072, 121249085, 104421002, 137983774, 137983774, 137983774, 137983774, 104421002, 104421002, 104421002, 104421002, 72197423, 119735368, 119735368, 161102794, 176679657],[3547581, 3547581, 3547581, 3547581, 3547581, 3238417, 3238417, 2464062, 3238417, 3238417, 3232400, 3776142, 2817467, 2817467, 2817467, 2817467, 3776142, 3776142, 3776142, 3776142, 5558018, 3274764, 3274764, 2385092, 2154260]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767891, 162055806, 162055806, 162055806, 162055806, 101767891, 101767891, 101767891, 101767891, 78949828, 119449474, 116068829, 162412482, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2720492, 3884618, 2369228, 2369228, 2369228, 2369228, 3884618, 3884618, 3884618, 3884618, 5064390, 3282766, 3377380, 2363291, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767891, 101767890, 101767890, 101767890, 73345286, 119449474, 116068829, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3282766, 3377380, 2381386, 2169350]⟩,
⟨48940,101777146459,13032209199,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 121228945, 117797937, 161788452, 177058914],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 2941724, 3685038, 2560151, 2560151, 2560151, 2560151, 3685038, 3685038, 3685038, 3685038, 5286851, 3232963, 3328987, 2373678, 2149681]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 119449474, 116068829, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3282766, 3377380, 2375534, 2169350]⟩,
⟨50132,105908453877,11739093266,0,0,0,0,[134545359, 134545359, 134545359, 134545359, 134545359, 137375990, 137375990, 179306724, 137375990, 137375990, 135609054, 123091640, 154325693, 154325693, 154325693, 154325693, 123091640, 123091640, 123091640, 123091640, 76781468, 127038200, 123442779, 161991909, 177415534],[2892943, 2892943, 2892943, 2892943, 2892943, 2830809, 2830809, 2122543, 2830809, 2830809, 2869594, 3180832, 2497903, 2497903, 2497903, 2497903, 3180832, 3180832, 3180832, 3180832, 5214320, 3070379, 3171005, 2370292, 2145375]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767890, 101767890, 101767890, 101767890, 71057811, 119449474, 116068829, 160881756, 175429710],[3751043, 3751043, 3751043, 3751043, 3751043, 3352120, 3352120, 2912298, 3352120, 3352120, 3332312, 3884618, 2906646, 2906646, 2906646, 2906646, 3884618, 3884618, 3884618, 3884618, 5648698, 3282766, 3377380, 2388771, 2169350]⟩]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 111592520670555458 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 ![5000000000000,1490000000000,0,0] 111592520670555458 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 111592520670555458 ≤ 113938762932150400 := by decide +kernel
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
  | none => ![1459688673382,100597679274,18101627055,464509252]
  | some i => match i.val with
    | 1 => ![440467522995,125891136711,17770119844,406356315]
    | 3 => ![440467522995,125891136711,17770119844,406356315]
    | 4 => ![440467522995,125891136711,17770119844,406356315]
    | 5 => ![1397627503662,100512438671,17740112355,486241428]
    | 7 => ![1468307489422,101059060357,18289120455,461490940]
    | 9 => ![1417712913862,100516355454,17756723655,479207764]
    | 10 => ![1529516179642,101019110665,18535045415,446623948]
    | 12 => ![1365086451496,101900739484,19559379440,497636524]
    | 13 => ![1821138326082,100512438671,17740112355,468126684]
    | 15 => ![1461173477482,100512438671,17740112355,468126684]
    | 16 => ![1685175956802,102147716566,18539988255,445740332]
    | 17 => ![1577561924262,100512438671,17740112355,468126684]
    | 18 => ![1749596851496,103258931590,21178913584,403070695]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353501, 107343771, 117456574, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3338541, 2410231, 2169350]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117456574, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3338541, 2410231, 2169350]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117456574, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 4812203, 4150265, 4198197, 4198197, 4198197, 4198197, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3338541, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 113581567, 117456574, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5885710, 3457764, 3338541, 2384581, 2169350]⟩,
⟨49888,101058280354,12803376250,0,0,0,0,[117464562, 117464562, 117464562, 117464562, 117464562, 126650304, 126650304, 137670947, 126650304, 126650304, 111290140, 97455978, 126650304, 126650304, 126650304, 126650304, 97455978, 97455978, 97455978, 97455978, 69398843, 114445816, 118103989, 161346981, 176039719],[3338318, 3338318, 3338318, 3338318, 3338318, 3081235, 3081235, 2824334, 3081235, 3081235, 3537403, 4066818, 3081235, 3081235, 3081235, 3081235, 4066818, 4066818, 4066818, 4066818, 5785841, 3427727, 3320422, 2381027, 2161985]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 113827166, 117476163, 161194155, 175448167],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4149667, 3159849, 3159849, 3159849, 3159849, 4149667, 4149667, 4149667, 4149667, 5857329, 3449228, 3337993, 2383571, 2169127]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 115194255, 118362606, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3433621, 4072917, 2991651, 2991651, 2991651, 2991651, 4072917, 4072917, 4072917, 4072917, 5704855, 3401857, 3313184, 2377949, 2159044]⟩,
⟨51784,101899959481,13149364028,0,0,0,0,[109206864, 109206864, 109206864, 109206864, 109206864, 120919612, 120919612, 146945236, 120919612, 120919612, 106254466, 100496819, 120919612, 120919612, 120919612, 120919612, 100496819, 100496819, 100496819, 100496819, 67791336, 113183665, 119602311, 161035191, 176623706],[3609808, 3609808, 3609808, 3609808, 3609808, 3241621, 3241621, 2620757, 3241621, 3241621, 3712419, 3938327, 3241621, 3241621, 3241621, 3241621, 3938327, 3938327, 3938327, 3938327, 5931689, 3471593, 3278488, 2386217, 2154935]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 117650147, 117456574, 162412742, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3029381, 4150265, 2636261, 2636261, 2636261, 2636261, 4150265, 4150265, 4150265, 4150265, 5344854, 3333124, 3338541, 2363286, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729132, 133663588, 123729133, 123729133, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 114358583, 117456574, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3549500, 4150265, 3092320, 3092320, 3092320, 3092320, 4150265, 4150265, 4150265, 4150265, 5795921, 3430759, 3338541, 2381386, 2169350]⟩,
⟨48940,102146936563,12955288784,0,0,0,0,[134814038, 134814038, 134814038, 134814038, 134814038, 129133696, 129133696, 139502095, 129133696, 129133696, 121870120, 98358378, 138690524, 138690524, 138690524, 138690524, 98358378, 98358378, 98358378, 98358378, 72776225, 117097603, 118399823, 162002054, 176318461],[2887045, 2887045, 2887045, 2887045, 2887045, 3011732, 3011732, 2784139, 3011732, 3011732, 3215019, 4028687, 2801954, 2801954, 2801954, 2801954, 4028687, 4028687, 4028687, 4028687, 5511962, 3348588, 3312142, 2370123, 2158620]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 115781740, 117456574, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3361950, 4150265, 2933099, 2933099, 2933099, 2933099, 4150265, 4150265, 4150265, 4150265, 5645317, 3385415, 3338541, 2375534, 2169350]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 158766648, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 117885316, 121512139, 162196643, 177584982],[2773919, 2773919, 2773919, 2773919, 2773919, 2723446, 2723446, 2423979, 2723446, 2723446, 3127061, 3758016, 2723446, 2723446, 2723446, 2723446, 3758016, 3758016, 3758016, 3758016, 5432132, 3326542, 3225038, 2366884, 2143330]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 114340429, 117770008, 161320947, 175831393],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 3552017, 4137253, 3094627, 3094627, 3094627, 3094627, 4137253, 4137253, 4137253, 4137253, 5798019, 3431390, 3329769, 2381460, 2164501]⟩]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 109684987882958225 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 ![5000000000000,1490000000000,0,0] 109684987882958225 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 109684987882958225 ≤ 112059831153569637 := by decide +kernel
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
  | none => ![1369350344821,100512438671,17740112354,496117603]
  | some i => match i.val with
    | 1 => ![440467522994,125891136711,17770119844,406356315]
    | 3 => ![440467522994,125891136711,17770119844,406356315]
    | 4 => ![440467522994,125891136711,17770119844,406356315]
    | 5 => ![1473006886121,100512438671,17740112354,472277271]
    | 7 => ![1532815523601,100853954058,18083118554,458526931]
    | 9 => ![1493092296321,100516355454,17756723654,467957569]
    | 10 => ![1584576754601,101019110665,18535045415,446623555]
    | 12 => ![1468339251495,100512438671,19559310397,473350715]
    | 13 => ![1821138326081,100512438671,17740112354,468127139]
    | 15 => ![1461173477481,100512438671,17740112354,474998547]
    | 16 => ![1641297926521,101741451327,18974491154,436199459]
    | 17 => ![1577561924261,100512438671,17740112354,468127139]
    | 18 => ![1749596851495,103258931590,21178913111,416666419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 90219103, 90219103, 121998984, 90219103, 90219103, 79277319, 95481128, 90219103, 90219103, 90219103, 90219103, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3338572, 2410231, 2169350]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3338572, 2410231, 2169350]⟩,
⟨66736,125890356708,17769044132,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3674560, 3338572, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 114503277, 117455485, 161361176, 175429710],[3327796, 3327796, 3327796, 3327796, 3327796, 3191058, 3191058, 2912298, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5779201, 3425730, 3338572, 2380791, 2169350]⟩,
⟨49888,100853174055,12847812147,0,0,0,0,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 115234596, 117859974, 161541834, 175810828],[3193886, 3193886, 3193886, 3193886, 3193886, 3098127, 3098127, 2857340, 3098127, 3098127, 3555836, 4098130, 3098127, 3098127, 3098127, 3098127, 4098130, 4098130, 4098130, 4098130, 5700766, 3400728, 3327251, 2377784, 2164749]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841373, 123841373, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 114748876, 117475074, 161421846, 175448167],[3282825, 3282825, 3282825, 3282825, 3282825, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4149667, 3159849, 3159849, 3159849, 3159849, 4149667, 4149667, 4149667, 4149667, 5750821, 3417194, 3338023, 2379781, 2169127]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 115867513, 118361517, 161698184, 176283394],[3077995, 3077995, 3077995, 3077995, 3077995, 3017701, 3017701, 2789196, 3017701, 3017701, 3468073, 4072917, 3017701, 3017701, 3017701, 3017701, 4072917, 4072917, 4072917, 4072917, 5636624, 3383014, 3313214, 2375181, 2159044]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[117467084, 117467084, 117467084, 117467084, 117467084, 122467106, 122467106, 146945236, 122467106, 122467106, 107614280, 95481128, 122467106, 122467106, 122467106, 122467106, 95481128, 95481128, 95481128, 95481128, 69399334, 114446202, 117649058, 161347076, 176881838],[3338247, 3338247, 3338247, 3338247, 3338247, 3198311, 3198311, 2620757, 3198311, 3198311, 3665159, 4150265, 3198311, 3198311, 3198311, 3198311, 4150265, 4150265, 4150265, 4150265, 5785796, 3427714, 3333154, 2381025, 2151819]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729132, 123729132, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481128, 95481128, 74893624, 117649058, 117455485, 162412742, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3132301, 4150265, 2728123, 2728123, 2728123, 2728123, 4150265, 4150265, 4150265, 4150265, 5344854, 3333154, 3338572, 2363286, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 114358583, 117455485, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3209445, 3209445, 2912298, 3209445, 3209445, 3677308, 4150265, 3209445, 3209445, 3209445, 3209445, 4150265, 4150265, 4150265, 4150265, 5795921, 3430759, 3338572, 2381386, 2169350]⟩,
⟨48940,101740671324,13039796429,0,0,0,0,[131303789, 131303789, 131303789, 131303789, 131303789, 132069527, 132069527, 142673649, 132069527, 132069527, 116052118, 99921338, 132069527, 132069527, 132069527, 132069527, 99921338, 99921338, 99921338, 99921338, 72092893, 116561078, 118911120, 161869516, 176801242],[2964097, 2964097, 2964097, 2964097, 2964097, 2947289, 2947289, 2714521, 2947289, 2947289, 3377848, 3962644, 2947289, 2947289, 2947289, 2947289, 3962644, 3962644, 3962644, 3962644, 5566335, 3363603, 3297833, 2372329, 2152792]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 115781740, 117455485, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3479967, 4150265, 3028600, 3028600, 3028600, 3028600, 4150265, 4150265, 4150265, 4150265, 5645317, 3385415, 3338572, 2375534, 2169350]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 158766648, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 117885316, 121511050, 162196643, 177584982],[2773919, 2773919, 2773919, 2773919, 2773919, 2815309, 2815309, 2423979, 2815309, 2815309, 3229981, 3758016, 2815309, 2815309, 2815309, 2815309, 3758016, 3758016, 3758016, 3758016, 5432132, 3326542, 3225068, 2366884, 2143330]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 113235806, 117455485, 161048071, 175429710],[3597952, 3597952, 3597952, 3597952, 3597952, 3352120, 3352120, 2912298, 3352120, 3352120, 3841636, 4150265, 3352120, 3352120, 3352120, 3352120, 4150265, 4150265, 4150265, 4150265, 5925664, 3469781, 3338572, 2386003, 2169350]⟩]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 109205143144645857 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 ![5000000000000,1490000000000,0,0] 109205143144645857 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 109205143144645857 ≤ 111551385406240799 := by decide +kernel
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
  | none => ![1563023496239,127554238911,22013374618,428301061]
  | some i => match i.val with
    | 1 => ![440467445062,126056334677,17732837621,406356235]
    | 3 => ![415725217396,126056334677,17732837621,430885918]
    | 4 => ![415725217396,126056334677,17732837621,430885918]
    | 5 => ![1397627385305,112357102833,17702830685,548102261]
    | 7 => ![1405530449625,112357102833,17702830685,548102261]
    | 9 => ![1301959321805,112359905515,17778184085,545993285]
    | 10 => ![1529516392345,112829140152,17702830685,548102261]
    | 12 => ![1329631896239,112464283191,19060785192,510087269]
    | 13 => ![1615185781725,112357102833,17702830685,548102261]
    | 15 => ![1461173359125,112357102833,17702830685,548102261]
    | 16 => ![1578937496239,114813670079,19571922172,495783205]
    | 17 => ![1577562136965,112357102833,17702830685,548102261]
    | 18 => ![1672539096239,114147356952,22290508520,434900251]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126055554674,17731761909,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213798, 119726616, 148117535, 162860960],[5495874, 5495874, 5495874, 5495874, 5495874, 4563721, 4563721, 4095235, 4563721, 4563721, 3226777, 4323071, 2264922, 2264922, 2264922, 2264922, 4323071, 4323071, 4323071, 4323071, 5968274, 3177413, 3275009, 2601243, 2355825]⟩,
⟨66736,126055554674,17731761909,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,126055554674,17731761909,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 123213798, 119726616, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 129214810, 113402623, 113402623, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74947391, 123213798, 119726616, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3463984, 3463984, 3009952, 3463984, 3463984, 2660598, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5341137, 3177413, 3275009, 2576837, 2355825]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 129214810, 113402623, 113402623, 145515745, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75070465, 123213798, 119726616, 149607597, 162860960],[3497357, 3497357, 3497357, 3497357, 3497357, 3463984, 3463984, 3009952, 3463984, 3463984, 2652136, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5332627, 3177413, 3275009, 2576440, 2355825]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 140463017, 103774394, 194672814, 194672814, 194672814, 194672814, 103774394, 103774394, 103774394, 103774394, 73457514, 123216586, 119815476, 149294750, 162944686],[3785327, 3785327, 3785327, 3785327, 3785327, 3460083, 3460083, 3098249, 3460083, 3460083, 2763046, 3799833, 1937031, 1937031, 1937031, 1937031, 3799833, 3799833, 3799833, 3799833, 5457751, 3177335, 3272522, 2581648, 2354432]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 129214810, 118593941, 118593941, 151564432, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77001350, 123213798, 119726616, 149982109, 162860960],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 3009952, 3306709, 3306709, 2543867, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5199117, 3177413, 3275009, 2570206, 2355825]⟩,
⟨51784,112463503188,10792412396,0,0,0,0,[106370501, 106370501, 106370501, 106370501, 106370501, 115385875, 115385875, 128119901, 115385875, 115385875, 141813015, 107344283, 196543826, 196543826, 196543826, 196543826, 107344283, 107344283, 107344283, 107344283, 73888466, 123320396, 121328388, 149378337, 163966319],[3708386, 3708386, 3708386, 3708386, 3708386, 3396494, 3396494, 3040106, 3396494, 3396494, 2733413, 3674542, 1914442, 1914442, 1914442, 1914442, 3674542, 3674542, 3674542, 3674542, 5423460, 3174430, 3230180, 2580256, 2337426]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[129214810, 129214810, 129214810, 129214810, 129214810, 113402623, 113402623, 129214810, 113402623, 113402623, 155743831, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 78335514, 123213798, 119726616, 150240882, 162860960],[3009952, 3009952, 3009952, 3009952, 3009952, 3463984, 3463984, 3009952, 3463984, 3463984, 2474297, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5106866, 3177413, 3275009, 2565898, 2355825]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 129214810, 113402623, 113402623, 148230307, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213798, 119726616, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3463984, 3463984, 3009952, 3463984, 3463984, 2599366, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5272709, 3177413, 3275009, 2573642, 2355825]⟩,
⟨48940,114812890076,10320630914,0,0,0,0,[126314939, 126314939, 126314939, 126314939, 126314939, 132242229, 132242229, 142860218, 132242229, 132242229, 153975445, 110227872, 207049651, 207049651, 207049651, 207049651, 110227872, 110227872, 110227872, 110227872, 77771003, 125482513, 121931121, 150131390, 164589583],[3090621, 3090621, 3090621, 3090621, 3090621, 2943498, 2943498, 2710426, 2943498, 2943498, 2503733, 3574323, 1803453, 1803453, 1803453, 1803453, 3574323, 3574323, 3574323, 3574323, 5145899, 3113918, 3213312, 2567721, 2327051]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 129214810, 113402622, 113402622, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77749586, 123213798, 119726616, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3463984, 3463984, 3009952, 3463984, 3463984, 2504850, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5147380, 3177413, 3275009, 2567790, 2355825]⟩,
⟨50132,114146576949,9942289339,0,0,0,0,[133803070, 133803070, 133803070, 133803070, 133803070, 129133696, 129133696, 153863678, 129133696, 129133696, 158541824, 120007027, 202924354, 219728891, 219728891, 219728891, 120007027, 120007027, 120007027, 120007027, 79228700, 124994310, 125137024, 150414123, 164823587],[2909237, 2909237, 2909237, 2909237, 2909237, 3011732, 3011732, 2505594, 3011732, 3011732, 2427721, 3267161, 1837411, 1699084, 1699084, 1699084, 3267161, 3267161, 3267161, 3267161, 5045107, 3127582, 3123588, 2563015, 2323156]⟩,
⟨65075,127553458908,22012248409,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 153199086, 115962883, 202924354, 212324197, 212324197, 212324197, 115962883, 115962883, 115962883, 115962883, 77523171, 128408712, 124774503, 150083320, 164549798],[3126252, 3126252, 3126252, 3126252, 3126252, 2967117, 2967117, 2649369, 2967117, 2967117, 2516656, 3380345, 1837411, 1760036, 1760036, 1760036, 3380345, 3380345, 3380345, 3380345, 5163036, 3032023, 3133734, 2568521, 2327713]⟩]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 112803558009188425 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 ![5000000000000,1490000000000,0,0] 112803558009188425 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 112803558009188425 ≤ 115333221823688991 := by decide +kernel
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
  | none => ![1563023496239,131411146440,21288404564,428301039]
  | some i => match i.val with
    | 1 => ![440467445062,126723316275,17582311819,406356235]
    | 3 => ![415725217396,126735840637,17582311819,430885918]
    | 4 => ![415725217396,126735840637,17582311819,430885918]
    | 5 => ![1397627385305,112357102833,17552304880,579393439]
    | 7 => ![1405530449625,112357102833,17552304880,579393439]
    | 9 => ![1301959321805,112359905515,17685226780,579104319]
    | 10 => ![1529516392345,112829140152,17552304880,579393439]
    | 12 => ![1309589592685,113301271451,21072110972,515684735]
    | 13 => ![1821362997465,112357102833,17552304880,579393439]
    | 15 => ![1461173359125,112357102833,17552304880,579393439]
    | 16 => ![1683761550125,113591497476,18454423480,541274143]
    | 17 => ![1577562136965,112357102833,17552304880,579393439]
    | 18 => ![1634795127645,115623212067,23183655120,422930313]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358207, 100432974, 148117535, 162860960],[5495874, 5495874, 5495874, 5495874, 5495874, 4563721, 4563721, 4095235, 4563721, 4563721, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3817419, 3941025, 2601243, 2355825]⟩,
⟨66736,126722536272,17581236107,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨66736,126722536272,17581236107,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3941025, 2602487, 2355825]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 128116082, 113402623, 113402623, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103358207, 100432974, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3463984, 3463984, 3040212, 3463984, 3463984, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3817419, 3941025, 2576837, 2355825]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 128116082, 113402623, 113402623, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 103358207, 100432974, 149607597, 162860960],[3497357, 3497357, 3497357, 3497357, 3497357, 3463984, 3463984, 3040212, 3463984, 3463984, 4381240, 4328855, 3104664, 3104664, 3104664, 3104664, 4328855, 4328855, 4328855, 4328855, 5874543, 3817419, 3941025, 2576440, 2355825]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 103519520, 100589723, 149294750, 163008651],[3785327, 3785327, 3785327, 3785327, 3785327, 3460083, 3460083, 3098249, 3460083, 3460083, 4647466, 4327825, 3300651, 3300651, 3300651, 3300651, 4327825, 4327825, 4327825, 4327825, 6020885, 3810603, 3934402, 2581648, 2353367]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128116082, 118593941, 118593941, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 103358207, 100432974, 149982109, 162860960],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 3040212, 3306709, 3306709, 4093389, 4328855, 2900605, 2900605, 2900605, 2900605, 4328855, 4328855, 4328855, 4328855, 5704855, 3817419, 3941025, 2570206, 2355825]⟩,
⟨51784,113300491448,10605662485,0,0,0,0,[104767119, 104767119, 104767119, 104767119, 104767119, 114030752, 114030752, 126615226, 114030752, 114030752, 86097970, 96677872, 119326314, 119326314, 119326314, 119326314, 96677872, 96677872, 96677872, 96677872, 66927061, 105754260, 104584100, 149317798, 163916213],[3764112, 3764112, 3764112, 3764112, 3764112, 3442153, 3442153, 3082217, 3442153, 3442153, 4625337, 4099697, 3286213, 3286213, 3286213, 3286213, 4099697, 4099697, 4099697, 4099697, 6010104, 3729804, 3770473, 2581264, 2338260]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 103358206, 100432974, 150863661, 162860960],[3040212, 3040212, 3040212, 3040212, 3040212, 3463984, 3463984, 3040212, 3463984, 3463984, 3545229, 4328855, 2504506, 2504506, 2504506, 2504506, 4328855, 4328855, 4328855, 4328855, 5344613, 3817419, 3941025, 2555532, 2355825]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 103358207, 100432974, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3463984, 3463984, 3040212, 3463984, 3463984, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3817419, 3941025, 2573642, 2355825]⟩,
⟨48940,113590717473,10574856280,0,0,0,0,[134700894, 134700894, 134700894, 134700894, 134700894, 124689341, 124689341, 134700894, 124689341, 124689341, 104352053, 95061116, 144625312, 144625312, 144625312, 144625312, 95061116, 95061116, 95061116, 95061116, 72754199, 104453011, 101496794, 150448022, 163863314],[2889529, 2889529, 2889529, 2889529, 2889529, 3136117, 3136117, 2889529, 3136117, 3136117, 3778538, 4168013, 2671681, 2671681, 2671681, 2671681, 4168013, 4168013, 4168013, 4168013, 5513715, 3775029, 3896073, 2562450, 2339140]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103358207, 100432974, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3463984, 3463984, 3040212, 3463984, 3463984, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3817419, 3941025, 2567790, 2355825]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 110192769, 107074106, 150300114, 164729227],[2975517, 2975517, 2975517, 2975517, 2975517, 2860596, 2860596, 2552762, 2860596, 2860596, 3876365, 3766048, 2744355, 2744355, 2744355, 2744355, 3766048, 3766048, 3766048, 3766048, 5574394, 3575543, 3683932, 2564912, 2324726]⟩,
⟨65075,131410366437,21287278355,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 105147609, 136461808, 136461808, 136461808, 136461808, 105147609, 105147609, 105147609, 105147609, 70873893, 107855979, 104803451, 150083320, 164549798],[3126252, 3126252, 3126252, 3126252, 3126252, 2967117, 2967117, 2649369, 2967117, 2967117, 4024317, 3750888, 2850876, 2850876, 2850876, 2850876, 3750888, 3750888, 3750888, 3750888, 5663333, 3656758, 3762850, 2568521, 2327713]⟩]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 108618956774883946 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 ![5000000000000,1490000000000,0,0] 108618956774883946 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 108618956774883946 ≤ 111148620589384512 := by decide +kernel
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
  | none => ![1563023485197,129090239262,21724657751,428300900]
  | some i => match i.val with
    | 1 => ![440467429085,126723316275,17582311819,406356235]
    | 3 => ![415725206354,126723316275,17582311819,430885918]
    | 4 => ![415725206354,126723316275,17582311819,430885918]
    | 5 => ![1397627369328,112357102833,17552304857,572270948]
    | 7 => ![1405530433648,112357102833,17552304857,572270948]
    | 9 => ![1301959636888,112359905515,17685226757,571982113]
    | 10 => ![1529516376368,112829140152,17552304857,572270948]
    | 12 => ![1322711885197,112753273188,18715801957,531822196]
    | 13 => ![1821362981488,112357102833,17552304857,572270948]
    | 15 => ![1461173343148,112357102833,17552304857,572270948]
    | 16 => ![1617337655748,114931111279,19112188457,518057460]
    | 17 => ![1577562120988,112357102833,17552304857,572270948]
    | 18 => ![1634795111668,115623212067,22053752133,415810708]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[5495874, 5495874, 5495874, 5495874, 5495874, 4563721, 4563721, 4095235, 4563721, 4563721, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3802749, 3792967, 2496284, 2241602]⟩,
⟨66736,126722536272,17581236107,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,126722536272,17581236107,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 128116082, 113402623, 113402623, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 103936882, 103936882, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3463984, 3463984, 3040212, 3463984, 3463984, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3792967, 3792967, 2471878, 2241602]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 128116082, 113402623, 113402623, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 103936882, 103936882, 155913024, 169722927],[3497357, 3497357, 3497357, 3497357, 3497357, 3463984, 3463984, 3040212, 3463984, 3463984, 4381240, 4328855, 3104664, 3104664, 3104664, 3104664, 4328855, 4328855, 4328855, 4328855, 5874543, 3792967, 3792967, 2471480, 2241602]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 103942239, 104093630, 155600178, 169870618],[3785327, 3785327, 3785327, 3785327, 3785327, 3460083, 3460083, 3098249, 3460083, 3460083, 4647466, 4327825, 3300651, 3300651, 3300651, 3300651, 4327825, 4327825, 4327825, 4327825, 6020885, 3792781, 3787520, 2476688, 2239143]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593940, 118593940, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 104839205, 103936882, 156287536, 169722927],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306710, 3040212, 3306710, 3306710, 4093389, 4328855, 2900605, 2900605, 2900605, 2900605, 4328855, 4328855, 4328855, 4328855, 5704855, 3761607, 3792967, 2465246, 2241602]⟩,
⟨51784,112752493185,10727932571,0,0,0,0,[105816895, 105816895, 105816895, 105816895, 105816895, 114917986, 114917986, 127600377, 114917986, 114917986, 86738140, 94698049, 120213549, 120213549, 120213549, 120213549, 94698049, 94698049, 94698049, 94698049, 67131419, 104694182, 105309322, 155662862, 170810986],[3727627, 3727627, 3727627, 3727627, 3727627, 3411317, 3411317, 3054646, 3411317, 3411317, 4587279, 4183354, 3261381, 3261381, 3261381, 3261381, 4183354, 4183354, 4183354, 4183354, 5991563, 3766647, 3745268, 2475644, 2225111]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 103936882, 103936882, 157169088, 169722927],[3040212, 3040212, 3040212, 3040212, 3040212, 3463984, 3463984, 3040212, 3463984, 3463984, 3545229, 4328855, 2504506, 2504506, 2504506, 2504506, 4328855, 4328855, 4328855, 4328855, 5344613, 3792967, 3792967, 2450572, 2241602]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816082, 91816082, 91816082, 69287740, 103936882, 103936882, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3463984, 3463984, 3040212, 3463984, 3463984, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3792967, 3792967, 2468682, 2241602]⟩,
⟨48940,114930331276,10296201851,0,0,0,0,[129386967, 129386967, 129386967, 129386967, 129386967, 129133696, 129133696, 139502095, 129133696, 129133696, 101111537, 97427175, 140134163, 140134163, 140134163, 140134163, 97427175, 97427175, 97427175, 97427175, 71719749, 108857232, 105776367, 156552809, 171456131],[3006173, 3006173, 3006173, 3006173, 3006173, 3011732, 3011732, 2784139, 3011732, 3011732, 3912352, 4068035, 2770265, 2770265, 2770265, 2770265, 4068035, 4068035, 4068035, 4068035, 5596027, 3621960, 3729036, 2460830, 2217322]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3463984, 3463984, 3040212, 3463984, 3463984, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3792967, 3792967, 2462830, 2241602]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 110180219, 109245584, 156605541, 171591194],[2975517, 2975517, 2975517, 2975517, 2975517, 2860596, 2860596, 2552762, 2860596, 2860596, 3876365, 3766048, 2744355, 2744355, 2744355, 2744355, 3766048, 3766048, 3766048, 3766048, 5574394, 3575979, 3608462, 2459953, 2215692]⟩,
⟨65075,129089459259,21723531542,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 106716865, 136461808, 136461808, 136461808, 136461808, 106716865, 106716865, 106716865, 106716865, 70873893, 111991375, 108821808, 156388747, 171411765],[3126252, 3126252, 3126252, 3126252, 3126252, 2967117, 2967117, 2649369, 2967117, 2967117, 4024317, 3696348, 2850876, 2850876, 2850876, 2850876, 3696348, 3696348, 3696348, 3696348, 5663333, 3513032, 3623191, 2463561, 2217858]⟩]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 110709174852051798 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 ![5000000000000,1490000000000,0,0] 110709174852051798 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 110709174852051798 ≤ 113238838666552364 := by decide +kernel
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
  | none => ![1563023651495,126783388450,22158268810,428300894]
  | some i => match i.val with
    | 1 => ![440467563418,126723316275,17582311819,406356235]
    | 3 => ![415724972652,126723316275,17582311819,430885918]
    | 4 => ![415724972652,126723316275,17582311819,430885918]
    | 5 => ![1397627503661,112357102833,17552304331,565191838]
    | 7 => ![1405530236921,112357102833,17552304331,565191838]
    | 9 => ![1301959440161,112359905515,17567380231,564903042]
    | 10 => ![1529516179641,112829140152,17552304331,565191838]
    | 12 => ![1322711651495,112753273188,18855419304,524740104]
    | 13 => ![1821363115821,112357102833,17552304331,565191838]
    | 15 => ![1461173477481,112357102833,17552304331,565191838]
    | 16 => ![1683761668481,113955609703,18454423831,533838734]
    | 17 => ![1577561924261,112357102833,17552304331,565191838]
    | 18 => ![1634795251495,115623212067,21136890376,456038974]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 113636232, 159667295, 175429710],[5495874, 5495874, 5495874, 5495874, 5495874, 4563721, 4563721, 4095235, 4563721, 4563721, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3664045, 3455864, 2408987, 2169350]⟩,
⟨66736,126722536272,17581236107,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343771, 113636232, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3455864, 2410231, 2169350]⟩,
⟨66736,126722536272,17581236107,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 113636232, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3455864, 2410231, 2169350]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402622, 113402622, 128116082, 113402622, 113402622, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816082, 91816082, 91816082, 68298113, 113581567, 113636232, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3463984, 3463984, 3040212, 3463984, 3463984, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3457764, 3455864, 2384581, 2169350]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 113402622, 113402622, 128116082, 113402622, 113402622, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 113636232, 113636232, 161157356, 175429710],[3497357, 3497357, 3497357, 3497357, 3497357, 3463984, 3463984, 3040212, 3463984, 3463984, 4381240, 4328855, 3104664, 3104664, 3104664, 3104664, 4328855, 4328855, 4328855, 4328855, 5874543, 3455864, 3455864, 2384184, 2169350]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 112411774, 113654010, 160844510, 175446461],[3785327, 3785327, 3785327, 3785327, 3785327, 3460083, 3460083, 3098249, 3460083, 3460083, 4647466, 4327825, 3300651, 3300651, 3300651, 3300651, 4327825, 4327825, 4327825, 4327825, 6020885, 3498421, 3455247, 2389391, 2169148]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593941, 118593940, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 115194255, 113636232, 161531868, 175429710],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306710, 3040212, 3306709, 3306710, 4093389, 4328855, 2900605, 2900605, 2900605, 2900605, 4328855, 4328855, 4328855, 4328855, 5704855, 3401857, 3455864, 2377949, 2169350]⟩,
⟨51784,112752493185,10727932571,0,0,0,0,[105816895, 105816895, 105816895, 105816895, 105816895, 114917986, 114917986, 127600377, 114917986, 114917986, 86738140, 94698049, 120213549, 120213549, 120213549, 120213549, 94698049, 94698049, 94698049, 94698049, 67131419, 112665524, 115173299, 160907194, 176517769],[3727627, 3727627, 3727627, 3727627, 3727627, 3411317, 3411317, 3054646, 3411317, 3411317, 4587279, 4183354, 3261381, 3261381, 3261381, 3261381, 4183354, 4183354, 4183354, 4183354, 5991563, 3489602, 3402443, 2388348, 2156214]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082, 128116082, 128116082, 128116082, 128116082, 113402622, 113402622, 128116082, 113402622, 113402622, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 113636232, 113636232, 162413421, 175429710],[3040212, 3040212, 3040212, 3040212, 3040212, 3463984, 3463984, 3040212, 3463984, 3463984, 3545229, 4328855, 2504506, 2504506, 2504506, 2504506, 4328855, 4328855, 4328855, 4328855, 5344613, 3455864, 3455864, 2363275, 2169350]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402622, 113402622, 128116082, 113402622, 113402622, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816082, 91816082, 91816082, 69287740, 113636232, 113636232, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3463984, 3463984, 3040212, 3463984, 3463984, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3455864, 3455864, 2381386, 2169350]⟩,
⟨48940,113954829700,10499116926,0,0,0,0,[134700894, 134700894, 134700894, 134700894, 134700894, 124689341, 124689341, 134700894, 124689341, 124689341, 104352053, 95061116, 144625312, 144625312, 144625312, 144625312, 95061116, 95061116, 95061116, 95061116, 72754199, 117080310, 114700052, 161997782, 176432065],[2889529, 2889529, 2889529, 2889529, 2889529, 3136117, 3136117, 2889529, 3136117, 3136117, 3778538, 4168013, 2671681, 2671681, 2671681, 2671681, 4168013, 4168013, 4168013, 4168013, 5513715, 3349072, 3418891, 2370194, 2157249]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 113636232, 113636232, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3463984, 3463984, 3040212, 3463984, 3463984, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3455864, 3455864, 2375534, 2169350]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 116481565, 117863713, 161849874, 177297978],[2975517, 2975517, 2975517, 2975517, 2975517, 2860596, 2860596, 2552762, 2860596, 2860596, 3876365, 3766048, 2744355, 2744355, 2744355, 2744355, 3766048, 3766048, 3766048, 3766048, 5574394, 3365829, 3327146, 2372656, 2146795]⟩,
⟨65075,126782608447,22157142601,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 108276617, 136461808, 136461808, 136461808, 136461808, 108276617, 108276617, 108276617, 108276617, 70873893, 115603967, 119032492, 161633080, 177118549],[3126252, 3126252, 3126252, 3126252, 3126252, 2967117, 2967117, 2649369, 2967117, 2967117, 4024317, 3642139, 2850876, 2850876, 2850876, 2850876, 3642139, 3642139, 3642139, 3642139, 5663333, 3390390, 3294436, 2376265, 2148961]⟩]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 112635277840896951 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 ![5000000000000,1490000000000,0,0] 112635277840896951 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 112635277840896951 ≤ 115164941655397517 := by decide +kernel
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
  | none => ![1452973783401,119573284664,18399307206,473280495]
  | some i => match i.val with
    | 1 => ![440467563418,127883484004,17320482739,406356235]
    | 3 => ![415724972652,127883484004,17320482739,430885918]
    | 4 => ![415724972652,127883484004,17320482739,430885918]
    | 5 => ![1397627503661,104737568821,17290475251,503565967]
    | 7 => ![1405530236921,104737568821,17290475251,503565967]
    | 9 => ![1295880185381,104737568821,17596282651,521180000]
    | 10 => ![1529516179641,105165391575,17617437609,495159743]
    | 12 => ![1364572486901,105111040998,20436813261,494740096]
    | 13 => ![1748007503141,104737568821,17290475251,503565967]
    | 15 => ![1461173477481,104737568821,17290475251,503565967]
    | 16 => ![1564901251495,107034604417,19492310861,441934175]
    | 17 => ![1577561924261,104737568821,17290475251,503565967]
    | 18 => ![1729232451495,106864432940,22460192141,439965319]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 127199363, 123599381, 159667295, 175429710],[5495874, 5495874, 5495874, 5495874, 5495874, 4542969, 4542969, 4075949, 4542969, 4542969, 3226777, 4323071, 2264922, 2264922, 2264922, 2264922, 4323071, 4323071, 4323071, 4323071, 5968274, 3065869, 3166622, 2408987, 2169350]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 127199362, 123599381, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 2660598, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5341137, 3065869, 3166622, 2384581, 2169350]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 145515745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75070465, 127199362, 123599381, 161157356, 175429710],[3497357, 3497357, 3497357, 3497357, 3497357, 3402443, 3402443, 3093700, 3402443, 3402443, 2652136, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5332627, 3065869, 3166622, 2384184, 2169350]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 127199362, 123960002, 160826147, 175769496],[3804229, 3804229, 3804229, 3804229, 3804229, 3460083, 3460083, 3098249, 3460083, 3460083, 2769557, 3769804, 1941993, 1941993, 1941993, 1941993, 3769804, 3769804, 3769804, 3769804, 5465285, 3065869, 3156529, 2389697, 2165248]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 127563858, 123953560, 161531868, 175763426],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 3032344, 3306709, 3306709, 2543867, 3770487, 1915602, 1915602, 1915602, 1915602, 3770487, 3770487, 3770487, 3770487, 5199117, 3055668, 3156709, 2377949, 2165321]⟩,
⟨51784,105110260995,12433077372,0,0,0,0,[109165759, 109165759, 109165759, 109165759, 109165759, 118159382, 118159382, 131199494, 118159382, 118159382, 143517607, 108634561, 198906282, 198906282, 198906282, 198906282, 108634561, 108634561, 108634561, 108634561, 74432612, 127724522, 127310060, 161033639, 176622421],[3611237, 3611237, 3611237, 3611237, 3611237, 3318872, 3318872, 2966387, 3318872, 3318872, 2695996, 3629699, 1885920, 1885920, 1885920, 1885920, 3629699, 3629699, 3629699, 3629699, 5380161, 3051171, 3062771, 2386243, 2154951]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 162223586, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80404006, 127199362, 123599381, 162191843, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2366435, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4963841, 3065869, 3166622, 2366964, 2169350]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 148230307, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75937018, 127199362, 123599381, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 2599366, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5272709, 3065869, 3166622, 2381386, 2169350]⟩,
⟨48940,107033824414,11938762273,0,0,0,0,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 129871879, 126196260, 161638751, 177123243],[3122048, 3122048, 3122048, 3122048, 3122048, 2955307, 2955307, 2723184, 2955307, 2955307, 2515132, 3532725, 1784947, 1784947, 1784947, 1784947, 3532725, 3532725, 3532725, 3532725, 5161014, 2995529, 3093943, 2376170, 2148904]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 127199362, 123599381, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2504850, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5147380, 3065869, 3166622, 2375534, 2169350]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 223562123, 223562123, 122100584, 122100584, 122100584, 122100584, 80111611, 129757222, 129696120, 162135131, 177534071],[2809680, 2809680, 2809680, 2809680, 2809680, 2972734, 2972734, 2427147, 2972734, 2972734, 2381682, 3208569, 1667531, 1667531, 1667531, 1667531, 3208569, 3208569, 3208569, 3208569, 4984059, 2998046, 2999387, 2367908, 2143944]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136476, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 128512620, 124875470, 161300664, 176632070],[3372649, 3372649, 3372649, 3372649, 3372649, 3151590, 3151590, 2902639, 3151590, 3151590, 2606025, 3672749, 1851829, 1851829, 1851829, 1851829, 3672749, 3672749, 3672749, 3672749, 5281539, 3029115, 3130908, 2381798, 2154834]⟩]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 113512497000058630 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 ![5000000000000,1490000000000,0,0] 113512497000058630 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 113512497000058630 ≤ 115959171001511406 := by decide +kernel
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
  | none => ![1049733769021,101858777836,17309857633,537009665]
  | some i => match i.val with
    | 1 => ![440467522994,130328854160,16768606487,407526438]
    | 3 => ![440467522994,130328854160,16768606487,407526438]
    | 4 => ![440467522994,130328854160,16768606487,407526438]
    | 5 => ![1071753231741,96514216087,16738598999,524752960]
    | 7 => ![1122591798521,97494629986,17874258241,500569583]
    | 9 => ![1015266781361,96524676977,16824843553,556195008]
    | 10 => ![1172989269395,97353164958,19346350889,477499042]
    | 12 => ![972328869395,96552076520,17409039599,581454383]
    | 13 => ![1377888055401,96514216087,16738598999,514251268]
    | 15 => ![1108680326261,96514216087,16738598999,514251268]
    | 16 => ![1184404673241,96514216087,16738598999,514251268]
    | 17 => ![1197915231841,96514216087,16738598999,514251268]
    | 18 => ![1177697066581,97732250002,19517248065,475341320]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095931, 113095931, 112897832, 98102844, 156469220, 156469220, 156469220, 156469220, 98102844, 98102844, 98102844, 98102844, 70599892, 119449474, 116068829, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3474643, 3474643, 3206441, 3474643, 3474643, 3481528, 4039485, 2462222, 2462222, 2462222, 2462222, 4039485, 4039485, 4039485, 4039485, 5685135, 3282766, 3377380, 2390250, 2169350]⟩,
⟨49888,97493849983,13575603452,0,0,0,0,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 115377990, 102189093, 159906561, 159906561, 159906561, 159906561, 102189093, 102189093, 102189093, 102189093, 71391617, 120828087, 117408425, 160946501, 176550301],[3653788, 3653788, 3653788, 3653788, 3653788, 3245767, 3245767, 2982434, 3245767, 3245767, 3396715, 3866820, 2405004, 2405004, 2405004, 2405004, 3866820, 3866820, 3866820, 3866820, 5622137, 3244182, 3339889, 2387693, 2155821]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 110142115, 98325873, 152649971, 152649971, 152649971, 152649971, 98325873, 98325873, 98325873, 98325873, 69720201, 119464184, 116141944, 160622315, 175498601],[4059813, 4059813, 4059813, 4059813, 4059813, 3460083, 3460083, 3193775, 3460083, 3460083, 3577303, 4030061, 2525797, 2525797, 2525797, 2525797, 4030061, 4030061, 4030061, 4030061, 5756684, 3282354, 3375334, 2393090, 2168518]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 117836642, 106604546, 163314096, 163314096, 163314096, 163314096, 106604546, 106604546, 106604546, 106604546, 72176477, 120629166, 119112619, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 3226319, 3226319, 2819670, 3226319, 3226319, 3327904, 3700252, 2348283, 2348283, 2348283, 2348283, 3700252, 3700252, 3700252, 3700252, 5559685, 3249749, 3292193, 2385159, 2154300]⟩,
⟨51784,96551296517,14342764675,0,0,0,0,[93493099, 93493099, 93493099, 93493099, 93493099, 110611688, 110611688, 122818834, 110611688, 110611688, 108047377, 98925993, 149746797, 149746797, 149746797, 149746797, 98925993, 98925993, 98925993, 98925993, 69051511, 119502712, 116859443, 160492616, 176174644],[4244188, 4244188, 4244188, 4244188, 4244188, 3560983, 3560983, 3188467, 3560983, 3560983, 3650106, 4004703, 2574123, 2574123, 2574123, 2574123, 4004703, 4004703, 4004703, 4004703, 5817354, 3281276, 3355253, 2395249, 2160356]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095932, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102844, 98102844, 75367455, 119449474, 116068829, 161717649, 175429710],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 3048144, 4039485, 2148364, 2148364, 2148364, 2148364, 4039485, 4039485, 4039485, 4039485, 5312092, 3282766, 3377380, 2374857, 2169350]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 119449474, 116068829, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3474643, 3474643, 3206441, 3474643, 3474643, 3418916, 4039485, 2420661, 2420661, 2420661, 2420661, 4039485, 4039485, 4039485, 4039485, 5639376, 3282766, 3377380, 2388393, 2169350]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 118393546, 98102845, 164085930, 164085930, 164085930, 164085930, 98102845, 98102845, 98102845, 98102845, 72354255, 119449474, 116068829, 161133213, 175429710],[3447218, 3447218, 3447218, 3447218, 3447218, 3474643, 3474643, 3206441, 3474643, 3474643, 3312318, 4039485, 2335435, 2335435, 2335435, 2335435, 4039485, 4039485, 4039485, 4039485, 5545539, 3282766, 3377380, 2384585, 2169350]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 3293871, 4039485, 2320228, 2320228, 2320228, 2320228, 4039485, 4039485, 4039485, 4039485, 5528796, 3282766, 3377380, 2383906, 2169350]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 118066314, 108099130, 163632408, 163632408, 163632408, 163632408, 108099130, 108099130, 108099130, 108099130, 72249794, 121162218, 119345913, 161112952, 176688064],[3469634, 3469634, 3469634, 3469634, 3469634, 3141492, 3141492, 2811912, 3141492, 3141492, 3321476, 3648308, 2342984, 2342984, 2342984, 2342984, 3648308, 3648308, 3648308, 3648308, 5553851, 3234831, 3285664, 2384923, 2154158]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 111823599, 100071712, 154980400, 154980400, 154980400, 154980400, 100071712, 100071712, 100071712, 100071712, 70256971, 120113728, 116714283, 160726426, 176037871],[3919774, 3919774, 3919774, 3919774, 3919774, 3383636, 3383636, 3094626, 3383636, 3383636, 3518863, 3956290, 2487005, 2487005, 2487005, 2487005, 3956290, 3956290, 3956290, 3956290, 5712422, 3264175, 3359316, 2391357, 2162008]⟩]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 107210594567714633 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 ![5000000000000,1490000000000,0,0] 107210594567714633 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 107210594567714633 ≤ 109585437838326045 := by decide +kernel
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
  | none => ![1033467135921,95403766021,16738598999,547430487]
  | some i => match i.val with
    | 1 => ![440467522994,130328854160,16768606487,407526438]
    | 3 => ![440467522994,130328854160,16768606487,407526438]
    | 4 => ![440467522994,130328854160,16768606487,407526438]
    | 5 => ![1118581337681,95403766021,16738598999,517829401]
    | 7 => ![1207202469395,96501122105,18009755241,490231299]
    | 9 => ![1135074084761,96524676977,16824843553,512516259]
    | 10 => ![1172989269395,99809917560,18802650302,499813115]
    | 12 => ![1045070126801,95403766021,19605067793,543395119]
    | 13 => ![1377888055401,95403766021,16738598999,514251592]
    | 15 => ![1108680326261,95403766021,16738598999,521272227]
    | 16 => ![1184404673241,95403766021,16738598999,514251592]
    | 17 => ![1197915231841,95403766021,16763371210,514251592]
    | 18 => ![1197802869395,96207750645,19056311729,492863775]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 119449474, 116068829, 160934387, 175429710],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 3402190, 4039485, 2409518, 2409518, 2409518, 2409518, 4039485, 4039485, 4039485, 4039485, 5627106, 3282766, 3377380, 2387895, 2169350]⟩,
⟨49888,96500342102,13790845084,0,0,0,0,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 119505754, 102676494, 165627380, 165627380, 165627380, 165627380, 102676494, 102676494, 102676494, 102676494, 72709298, 120992526, 117568209, 161202076, 176761828],[3377148, 3377148, 3377148, 3377148, 3377148, 3312369, 3312369, 2960724, 3312369, 3312369, 3281191, 3846225, 2309776, 2309776, 2309776, 2309776, 3846225, 3846225, 3846225, 3846225, 5517287, 3239580, 3335417, 2383439, 2153267]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 115986943, 98325873, 160750531, 160750531, 160750531, 160750531, 98325873, 98325873, 98325873, 98325873, 71586010, 119524719, 116141944, 160984205, 175498601],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 3379672, 4030061, 2390956, 2390956, 2390956, 2390956, 4030061, 4030061, 4030061, 4030061, 5606669, 3280660, 3375334, 2387066, 2168518]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 117836642, 105431741, 163314096, 163314096, 163314096, 163314096, 105431741, 105431741, 105431741, 105431741, 72176477, 121922088, 118471463, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 3327904, 3741013, 2348283, 2348283, 2348283, 2348283, 3741013, 3741013, 3741013, 3741013, 5559685, 3213564, 3310137, 2385159, 2154300]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 119449474, 119449474, 160712339, 176356497],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 3526770, 4039485, 2492253, 2492253, 2492253, 2492253, 4039485, 4039485, 4039485, 4039485, 5718201, 3282766, 3282766, 2391591, 2158161]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102845, 98102844, 75367455, 119449474, 116068829, 161717649, 175429710],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 3048144, 4039485, 2148364, 2148364, 2148364, 2148364, 4039485, 4039485, 4039485, 4039485, 5312092, 3282766, 3377380, 2374857, 2169350]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102844, 98102844, 98102844, 71174971, 119449474, 116068829, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 3418916, 4039485, 2420661, 2420661, 2420661, 2420661, 4039485, 4039485, 4039485, 4039485, 5639376, 3282766, 3377380, 2388393, 2169350]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 118393546, 98102844, 164085930, 164085930, 164085930, 164085930, 98102844, 98102844, 98102844, 98102844, 72354255, 119449474, 116068829, 161133213, 175429710],[3447218, 3447218, 3447218, 3447218, 3447218, 3474643, 3474643, 3206441, 3474643, 3474643, 3312318, 4039485, 2335435, 2335435, 2335435, 2335435, 4039485, 4039485, 4039485, 4039485, 5545539, 3282766, 3377380, 2384585, 2169350]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 3293871, 4039485, 2320228, 2320228, 2320228, 2320228, 4039485, 4039485, 4039485, 4039485, 5528796, 3282766, 3377380, 2383906, 2169350]⟩,
⟨50132,96206970642,13855068352,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 117756164, 117756164, 130751776, 117756164, 117756164, 119047185, 106441085, 164991832, 164991832, 164991832, 164991832, 106441085, 106441085, 106441085, 106441085, 72562912, 120580001, 118802356, 161173683, 176738329],[3402443, 3402443, 3402443, 3402443, 3402443, 3330156, 3330156, 2976214, 3330156, 3330156, 3294025, 3705933, 2320355, 2320355, 2320355, 2320355, 3705933, 3705933, 3705933, 3705933, 5528935, 3251125, 3300877, 2383912, 2153551]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 111030027, 98102844, 153880560, 153880560, 153880560, 153880560, 98102845, 98102845, 98102845, 98102845, 70003644, 119449474, 116068829, 160677291, 175429710],[3985865, 3985865, 3985865, 3985865, 3985865, 3698850, 3698850, 3311738, 3698850, 3698850, 3546444, 4039485, 2505312, 2505312, 2505312, 2505312, 4039485, 4039485, 4039485, 4039485, 5732579, 3282766, 3377380, 2392175, 2169350]⟩]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 106423731621033959 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 ![5000000000000,1490000000000,0,0] 106423731621033959 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 106423731621033959 ≤ 108769973882628901 := by decide +kernel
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
  | none => ![1049733769020,101858777836,17309857633,537009665]
  | some i => match i.val with
    | 1 => ![440467522993,130328854160,16768606487,407526438]
    | 3 => ![440467522993,130328854160,16768606487,407526438]
    | 4 => ![440467522993,130328854160,16768606487,407526438]
    | 5 => ![1071753231740,96514216087,16738598998,524752960]
    | 7 => ![1122591798520,97266254981,17874258168,500569583]
    | 9 => ![1015266781360,96524676977,16824843553,556195008]
    | 10 => ![1172989269394,97353164958,19346350889,477499525]
    | 12 => ![963748879460,96910386443,17539401817,587160570]
    | 13 => ![1377888055400,96514216087,16738598998,514251565]
    | 15 => ![1108680326260,96514216087,16738598998,514251565]
    | 16 => ![1184404673240,96514216087,16738598998,514251565]
    | 17 => ![1197915231840,96514216087,16738598998,514251565]
    | 18 => ![1177697066580,97732250002,18470730344,475850701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 115013600, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3407994, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 115013600, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3407994, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 115013600, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3407994, 2410231, 2169350]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 84892811, 91816082, 117656041, 117656041, 117656041, 117656041, 91816083, 91816083, 91816083, 91816083, 66542346, 112203008, 115013600, 160792938, 175429710],[3830309, 3830309, 3830309, 3830309, 3830309, 3474643, 3474643, 3206441, 3474643, 3474643, 4696983, 4328855, 3332959, 3332959, 3332959, 3332959, 4328855, 4328855, 4328855, 4328855, 6045009, 3505676, 3407994, 2390250, 2169350]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 112824639, 116353196, 160946501, 176550301],[3653788, 3653788, 3653788, 3653788, 3653788, 3245767, 3245767, 2982434, 3245767, 3245767, 4553172, 4132467, 3236757, 3236757, 3236757, 3236757, 4132467, 4132467, 4132467, 4132467, 5973176, 3484071, 3369421, 2387693, 2155821]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 111512309, 115086715, 160622315, 175498601],[4059813, 4059813, 4059813, 4059813, 4059813, 3460083, 3460083, 3193775, 3460083, 3460083, 4860810, 4325013, 3448894, 3448894, 3448894, 3448894, 4325013, 4325013, 4325013, 4325013, 6124823, 3529682, 3405453, 2393090, 2168518]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 89831621, 96297731, 124500917, 124500917, 124500917, 124500917, 96297731, 96297731, 96297731, 96297731, 68118931, 113440881, 116523531, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 3226319, 3226319, 2819670, 3226319, 3226319, 4429043, 4115760, 3141390, 3141390, 3141390, 3141390, 4115760, 4115760, 4115760, 4115760, 5901967, 3462654, 3364654, 2385159, 2154300]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[92668101, 92668101, 92668101, 92668101, 92668101, 110031567, 110031567, 122174691, 110031567, 110031567, 79623779, 94698049, 110353497, 110353497, 110353497, 110353497, 94698049, 94698049, 94698049, 94698049, 64860345, 110882367, 115900916, 160466700, 176153194],[4285839, 4285839, 4285839, 4285839, 4285839, 3581145, 3581145, 3206495, 3581145, 3581145, 5017790, 4183354, 3569957, 3569957, 3569957, 3569957, 4183354, 4183354, 4183354, 4183354, 6205937, 3551576, 3382079, 2395680, 2160615]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 115343839, 115013600, 161717649, 175429710],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 3966602, 4328855, 2809323, 2809323, 2809323, 2809323, 4328855, 4328855, 4328855, 4328855, 5628638, 3397670, 3407994, 2374857, 2169350]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816082, 91816082, 91816082, 67117425, 112654537, 115013600, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3474643, 3474643, 3206441, 3474643, 3474643, 4589885, 4328855, 3263082, 3263082, 3263082, 3263082, 4328855, 4328855, 4328855, 4328855, 5992833, 3489983, 3407994, 2388393, 2169350]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 113580464, 115013600, 161133213, 175429710],[3447218, 3447218, 3447218, 3447218, 3447218, 3474643, 3474643, 3206441, 3474643, 3474643, 4400927, 4328855, 3119789, 3119789, 3119789, 3119789, 4328855, 4328855, 4328855, 4328855, 5885837, 3457803, 3407994, 2384585, 2169350]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816083, 91816082, 91816083, 68507118, 113745670, 115013600, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 4367650, 4328855, 3094222, 3094222, 3094222, 3094222, 4328855, 4328855, 4328855, 4328855, 5866747, 3452061, 3407994, 2383906, 2169350]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 134822241, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 113498446, 117056583, 161112952, 176688064],[3469634, 3469634, 3469634, 3469634, 3469634, 3141492, 3141492, 2886865, 3141492, 3141492, 4417448, 4057889, 3132482, 3132482, 3132482, 3132482, 4057889, 4057889, 4057889, 4057889, 5895315, 3460653, 3349736, 2384923, 2154158]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 111933760, 115659054, 160726426, 176037871],[3919774, 3919774, 3919774, 3919774, 3919774, 3383636, 3383636, 3094626, 3383636, 3383636, 4760846, 4229454, 3374626, 3374626, 3374626, 3374626, 4229454, 4229454, 4229454, 4229454, 6076122, 3515034, 3388848, 2391357, 2162008]⟩]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 104841091608777773 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 ![5000000000000,1490000000000,0,0] 104841091608777773 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 104841091608777773 ≤ 107215934879389185 := by decide +kernel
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
  | none => ![1033467135921,95403766021,16738598998,547433868]
  | some i => match i.val with
    | 1 => ![440467522994,130328854160,16768606487,407526438]
    | 3 => ![440467522994,130328854160,16768606487,407526438]
    | 4 => ![440467522994,130328854160,16768606487,407526438]
    | 5 => ![1118581337681,95403766021,16738598998,517828859]
    | 7 => ![1218734933121,96220196785,17712126298,487005196]
    | 9 => ![1135074084761,96524676977,16824843553,512516428]
    | 10 => ![1172989269395,99809917560,18802650302,499813115]
    | 12 => ![1045070126801,95403766021,17572707298,543395119]
    | 13 => ![1377888055401,95403766021,16738598998,514251436]
    | 15 => ![1108680326261,95403766021,16738598998,521272227]
    | 16 => ![1184404673241,95403766021,16738598998,514251436]
    | 17 => ![1197915231841,95403766021,16763371210,514251436]
    | 18 => ![1206824869395,95854973845,17936655598,499193500]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 115863063, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3383139, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 107343770, 115863063, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3383139, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 115863063, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3674560, 3383139, 2410231, 2169350]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 112775603, 115863063, 160934387, 175429710],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 4563049, 4328855, 3244346, 3244346, 3244346, 3244346, 4328855, 4328855, 4328855, 4328855, 5978843, 3485776, 3383139, 2387895, 2169350]⟩,
⟨49888,96219416782,13851707032,0,0,0,0,[117185997, 117185997, 117185997, 117185997, 117185997, 119171448, 119171448, 129282665, 119171448, 119171448, 92063340, 95317979, 127593938, 127593938, 127593938, 127593938, 95317979, 95317979, 95317979, 95317979, 68831349, 114000243, 117011090, 161236911, 176511407],[3346114, 3346114, 3346114, 3346114, 3346114, 3290547, 3290547, 3008462, 3290547, 3290547, 4316372, 4157159, 3054826, 3054826, 3054826, 3054826, 4157159, 4157159, 4157159, 4157159, 5837329, 3443213, 3351009, 2382859, 2156291]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 87981922, 92039111, 121937352, 121937352, 121937352, 121937352, 92039111, 92039111, 92039111, 92039111, 67528464, 112977268, 115936178, 160984205, 175498601],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 4522428, 4317595, 3213137, 3213137, 3213137, 3213137, 4317595, 4317595, 4317595, 4317595, 5955539, 3478767, 3381093, 2387066, 2168518]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 89831621, 99144979, 124500917, 124500917, 124500917, 124500917, 99144979, 99144979, 99144979, 99144979, 68118931, 113440881, 118265696, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 4429043, 3995449, 3141390, 3141390, 3141390, 3141390, 3995449, 3995449, 3995449, 3995449, 5901967, 3462654, 3315896, 2385159, 2154300]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816083, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 111876735, 115863063, 160712339, 176356497],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 4774372, 4328855, 3383451, 3383451, 3383451, 3383451, 4328855, 4328855, 4328855, 4328855, 6082712, 3517016, 3383139, 2391591, 2158161]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 115863063, 115863063, 161717649, 175429710],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 3966602, 4328855, 2809323, 2809323, 2809323, 2809323, 4328855, 4328855, 4328855, 4328855, 5628638, 3383139, 3383139, 2374857, 2169350]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 112654537, 115863063, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 4589885, 4328855, 3263082, 3263082, 3263082, 3263082, 4328855, 4328855, 4328855, 4328855, 5992833, 3489983, 3383139, 2388393, 2169350]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 90388526, 91816083, 125272752, 125272752, 125272752, 125272752, 91816083, 91816083, 91816083, 91816083, 68296709, 113580464, 115863063, 161133213, 175429710],[3447218, 3447218, 3447218, 3447218, 3447218, 3474643, 3474643, 3206441, 3474643, 3474643, 4400927, 4328855, 3119789, 3119789, 3119789, 3119789, 4328855, 4328855, 4328855, 4328855, 5885837, 3457803, 3383139, 2384585, 2169350]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 113745670, 115863063, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 4367650, 4328855, 3094222, 3094222, 3094222, 3094222, 4328855, 4328855, 4328855, 4328855, 5866747, 3452061, 3383139, 2383906, 2169350]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 130921564, 118366168, 118366168, 91482303, 94896890, 126788658, 126788658, 126788658, 126788658, 94896890, 94896890, 94896890, 94896890, 68645869, 113854611, 116497530, 161200935, 176760884],[3378165, 3378165, 3378165, 3378165, 3378165, 3313084, 3313084, 2972488, 3313084, 3313084, 4345706, 4174952, 3077363, 3077363, 3077363, 3077363, 4174952, 4174952, 4174952, 4174952, 5854158, 3448275, 3365382, 2383458, 2153279]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644892, 83025006, 91816082, 115067381, 115067381, 115067381, 115067381, 91816083, 91816083, 91816083, 91816083, 65946098, 111734857, 115863063, 160677291, 175429710],[3985865, 3985865, 3985865, 3985865, 3985865, 3698850, 3698850, 3311738, 3698850, 3698850, 4808024, 4328855, 3406125, 3406125, 3406125, 3406125, 4328855, 4328855, 4328855, 4328855, 6099106, 3521947, 3383139, 2392175, 2169350]⟩]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 104053281981048429 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 ![5000000000000,1490000000000,0,0] 104053281981048429 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 104053281981048429 ≤ 106399524242643371 := by decide +kernel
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
  | none => ![1252024204706,100512438671,17290475251,574474988]
  | some i => match i.val with
    | 1 => ![440467522996,127883484004,17320482739,406356265]
    | 3 => ![440467522996,127883484004,17320482739,406356265]
    | 4 => ![440467522996,127883484004,17320482739,406356265]
    | 5 => ![1397627372246,100512438671,17290475251,553822468]
    | 7 => ![1405530436566,101509371852,17290475251,553822468]
    | 9 => ![1297204293966,100524978061,17580438151,558654188]
    | 10 => ![1529516379286,101225077613,18489463149,521010804]
    | 12 => ![1380029905240,101435082078,19155979705,529650212]
    | 13 => ![1821676167166,100512438671,17290475251,553822468]
    | 15 => ![1461173346066,100512438671,17290475251,553822468]
    | 16 => ![1677107893186,103362861397,18381499351,523287684]
    | 17 => ![1577562123906,100512438671,17290475251,553822468]
    | 18 => ![1673960305240,106216470171,23804535783,435628516]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353501, 107343770, 115185646, 159592557, 175429710],[5554359, 5554359, 5554359, 5554359, 5554359, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3402098, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 115185646, 159592557, 175429710],[5554359, 5554359, 5554359, 5554359, 5554359, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3402098, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 115185646, 159592557, 175429710],[5554359, 5554359, 5554359, 5554359, 5554359, 5458036, 5458036, 5931267, 5458036, 5458036, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3402098, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 105402942, 105402942, 104926952, 105402942, 105402942, 87674703, 87986220, 146181556, 146181556, 146181556, 146181556, 87986220, 87986220, 87986220, 87986220, 68055868, 113391366, 115185646, 161086499, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3742014, 3742014, 3758557, 3742014, 3742014, 4537939, 4522211, 2637521, 2637521, 2637521, 2637521, 4522211, 4522211, 4522211, 4522211, 5907688, 3464375, 3402098, 2385363, 2169350]⟩,
⟨49888,101508591849,12705817103,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 114326485, 114326485, 105520256, 114326485, 114326485, 88060243, 87986220, 146824374, 146824374, 146824374, 146824374, 87986220, 87986220, 87986220, 87986220, 68178942, 113487998, 115185646, 161110371, 175429710],[3497357, 3497357, 3497357, 3497357, 3497357, 3431875, 3431875, 3737937, 3431875, 3431875, 4518474, 4522211, 2623410, 2623410, 2623410, 2623410, 4522211, 4522211, 4522211, 4522211, 5896522, 3461016, 3402098, 2384966, 2169350]⟩,
⟨53272,100524198058,15980495750,0,0,0,0,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 88077439, 138013071, 138013071, 138013071, 138013071, 88077439, 88077439, 88077439, 88077439, 66491934, 112163426, 115527582, 160783161, 175751891],[3799753, 3799753, 3799753, 3799753, 3799753, 3738113, 3738113, 4069705, 3738113, 3738113, 4822855, 4517606, 2816824, 2816824, 2816824, 2816824, 4517606, 4517606, 4517606, 4517606, 6049583, 3507052, 3392528, 2390412, 2165460]⟩,
⟨58946,101224297610,18488416793,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 111781769, 111781769, 114828514, 111781769, 111781769, 94108930, 92203378, 156909456, 156909456, 156909456, 156909456, 92203378, 92203378, 92203378, 92203378, 70109827, 115004053, 116568157, 161484883, 176732343],[3201273, 3201273, 3201273, 3201273, 3201273, 3520317, 3520317, 3414426, 3520317, 3520317, 4213097, 4309302, 2454894, 2454894, 2454894, 2454894, 4309302, 4309302, 4309302, 4309302, 5724130, 3408325, 3363405, 2378732, 2153623]⟩,
⟨51784,101434302075,13253262115,0,0,0,0,[110402355, 110402355, 110402355, 110402355, 110402355, 112252273, 112252273, 103605814, 112252273, 112252273, 86816201, 94698049, 144750161, 144750161, 144750161, 144750161, 94698049, 94698049, 94698049, 94698049, 67781814, 113176189, 116863456, 161033344, 176622177],[3568258, 3568258, 3568258, 3568258, 3568258, 3503964, 3503964, 3806957, 3503964, 3503964, 4582638, 4183354, 2668941, 2668941, 2668941, 2668941, 4183354, 4183354, 4183354, 4183354, 5932553, 3471853, 3355141, 2386248, 2154953]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 105402942, 105402943, 124225675, 105402943, 105402943, 108362015, 87986221, 165271414, 165271414, 165271414, 165271414, 87986221, 87986221, 87986221, 87986221, 74659751, 115566077, 115185646, 162367381, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3742014, 3742014, 3149094, 3742014, 3742014, 3639171, 4522211, 2315701, 2315701, 2315701, 2315701, 4522211, 4522211, 4522211, 4522211, 5362088, 3391451, 3402098, 2364042, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 105402943, 105402943, 109697666, 105402943, 105402943, 90774805, 87986221, 151350411, 151350411, 151350411, 151350411, 87986221, 87986221, 87986221, 87986221, 69045495, 114168381, 115185646, 161278446, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3742014, 3742014, 3592750, 3742014, 3742014, 4381425, 4522211, 2547429, 2547429, 2547429, 2547429, 4522211, 4522211, 4522211, 4522211, 5817900, 3437369, 3402098, 2382168, 2169350]⟩,
⟨48940,103362081394,12702525272,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 125908971, 124196609, 124196609, 101309227, 91910767, 168914636, 168914636, 168914636, 168914636, 91910767, 91910767, 91910767, 91910767, 72408333, 116808750, 116472231, 161930698, 176641959],[2901213, 2901213, 2901213, 2901213, 2901213, 3149907, 3149907, 3101983, 3149907, 3149907, 3903999, 4324075, 2255056, 2255056, 2255056, 2255056, 4324075, 4324075, 4324075, 4324075, 5541236, 3356672, 3366090, 2371311, 2154715]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 105402942, 105402943, 118435549, 105402943, 105402943, 96452852, 87986220, 160817517, 160817517, 160817517, 160817517, 87986220, 87986220, 87986220, 87986220, 70858062, 115566077, 115185646, 161630010, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3742014, 3742014, 3311142, 3742014, 3742014, 4109205, 4522211, 2389840, 2389840, 2389840, 2389840, 4522211, 4522211, 4522211, 4522211, 5664592, 3391451, 3402098, 2376316, 2169350]⟩,
⟨50132,106215690168,11672082447,0,0,0,0,[133916775, 133916775, 133916775, 133916775, 133916775, 136160703, 136160703, 125672649, 136160703, 136160703, 101155661, 109445858, 168658592, 168658592, 168658592, 168658592, 109445858, 109445858, 109445858, 109445858, 72359311, 116770259, 122867696, 161921190, 177357003],[2906741, 2906741, 2906741, 2906741, 2906741, 2857485, 2857485, 3108597, 2857485, 2857485, 3910488, 3601502, 2259319, 2259319, 2259319, 2259319, 3601502, 3601502, 3601502, 3601502, 5545136, 3357749, 3187100, 2371469, 2146082]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[100161887, 100161887, 100161887, 100161887, 100161887, 101840214, 101840214, 93995765, 101840214, 101840214, 80571404, 87986220, 134338103, 134338103, 134338103, 134338103, 87986220, 87986220, 87986220, 87986220, 65788326, 111610981, 115185646, 160646690, 175429710],[3952480, 3952480, 3952480, 3952480, 3952480, 3881562, 3881562, 4218810, 3881562, 3881562, 4953890, 4522211, 2897492, 2897492, 2897492, 2897492, 4522211, 4522211, 4522211, 4522211, 6113421, 3526252, 3402098, 2392684, 2169350]⟩]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 105552659131630382 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 ![5000000000000,1490000000000,0,0] 105552659131630382 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 105552659131630382 ≤ 107898901393225324 := by decide +kernel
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
  | none => ![783216084641,95903454050,16121680179,561573887]
  | some i => match i.val with
    | 1 => ![440467522994,133062428696,16151687668,406863627]
    | 3 => ![440467522994,133062428696,16151687668,406863627]
    | 4 => ![440467522994,133062428696,16151687668,406863627]
    | 5 => ![757044136341,95682455627,16146039064,602889295]
    | 7 => ![912142766801,97022329754,17060597979,508755975]
    | 9 => ![749396981401,99745165782,16145922946,588198208]
    | 10 => ![828644137841,104528309725,17758429329,537995615]
    | 12 => ![689076367095,95614939514,16613261079,642035509]
    | 13 => ![985519898381,96305397646,16121680179,535692079]
    | 15 => ![796906739881,95955792287,16121680179,551788815]
    | 16 => ![657279205341,97257797864,16121680179,674007747]
    | 17 => ![835221637921,98172972068,16146452391,535692535]
    | 18 => ![679408367095,95599591530,16591508079,651756618]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,133061648693,16150611956,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353501, 107343770, 114668364, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 5036308, 5036308, 5474788, 5036308, 5036308, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3419992, 2410231, 2169350]⟩,
⟨66736,133061648693,16150611956,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343771, 114668364, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 5036308, 5036308, 5474788, 5036308, 5036308, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3419992, 2410231, 2169350]⟩,
⟨66736,133061648693,16150611956,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343770, 114668364, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 5036308, 5036308, 5474788, 5036308, 5036308, 6340786, 5202194, 3722938, 3722938, 3722938, 3722938, 5202194, 5202194, 5202194, 5202194, 6686174, 3674560, 3419992, 2410231, 2169350]⟩,
⟨53888,95681675624,16145016140,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 94748519, 102655789, 102655789, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 110846351, 112388384, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 3934532, 3934532, 4181222, 3847100, 3847100, 5163205, 4522211, 3009143, 3009143, 3009143, 3009143, 4522211, 4522211, 4522211, 4522211, 6210644, 3552827, 3499234, 2395828, 2169350]⟩,
⟨49888,97021549751,13677926418,0,0,0,0,[112610160, 112610160, 112610160, 112610160, 112610160, 115271601, 115271601, 106392573, 115271601, 115271601, 85087252, 91363623, 141867454, 141867454, 141867454, 141867454, 91363623, 91363623, 91363623, 91363623, 67229892, 112742842, 115775579, 160926294, 176472952],[3491526, 3491526, 3491526, 3491526, 3491526, 3399692, 3399692, 3707619, 3399692, 3399692, 4685424, 4351698, 2732218, 2732218, 2732218, 2732218, 4351698, 4351698, 4351698, 4351698, 5982629, 3486914, 3385587, 2388030, 2156755]⟩,
⟨53272,99744385779,16144890244,0,0,0,0,[92518092, 92518092, 92518092, 92518092, 92518092, 102033781, 102033781, 94174423, 102033781, 102033781, 77147660, 87986220, 128629634, 128629634, 128629634, 128629634, 87986220, 87986220, 87986220, 87986220, 64695385, 110752847, 114668364, 160434704, 175429710],[4293413, 4293413, 4293413, 4293413, 4293413, 3873383, 3873383, 4209790, 3873383, 3873383, 5189000, 4522211, 3025840, 3025840, 3025840, 3025840, 4522211, 4522211, 4522211, 4522211, 6222865, 3556077, 3419992, 2396213, 2169350]⟩,
⟨58946,104527529722,17757382973,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 108479767, 108479767, 100123893, 108479767, 108479767, 81013741, 93778059, 135075619, 135075619, 135075619, 135075619, 93778059, 93778059, 93778059, 93778059, 65929531, 111721849, 116567104, 160674078, 176324830],[3862064, 3862064, 3862064, 3862064, 3862064, 3635078, 3635078, 3954085, 3635078, 3635078, 4927593, 4229801, 2881303, 2881303, 2881303, 2881303, 4229801, 4229801, 4229801, 4229801, 6100610, 3522399, 3363435, 2392228, 2158543]⟩,
⟨51784,95614159511,14551859905,0,0,0,0,[85071075, 85071075, 85071075, 85071075, 85071075, 97127255, 97127256, 89645832, 97127255, 97127255, 74204893, 88097870, 123723108, 123723108, 123723108, 123723108, 88097870, 88097870, 88097870, 88097870, 63755984, 110015266, 111960116, 160252499, 175975911],[4686386, 4686386, 4686386, 4686386, 4686386, 4080708, 4080708, 4438423, 4080708, 4080708, 5398281, 4516574, 3163159, 3163159, 3163159, 3163159, 4516574, 4516574, 4516574, 4516574, 6319266, 3581712, 3514118, 2399246, 2162756]⟩,
⟨46746,96304617643,11769131935,0,0,0,0,[117673570, 117673570, 117673570, 117673570, 117673570, 108927561, 108927561, 111901370, 108927561, 108927561, 88666975, 87986220, 147835990, 147835990, 147835990, 147835990, 87986220, 87986220, 87986220, 87986220, 68372625, 113640071, 114668364, 161147937, 175429710],[3332468, 3332468, 3332468, 3332468, 3332468, 3619515, 3619515, 3516160, 3619515, 3619515, 4487842, 4522211, 2605930, 2605930, 2605930, 2605930, 4522211, 4522211, 4522211, 4522211, 5878949, 3455731, 3419992, 2384340, 2169350]⟩,
⟨49416,95955012284,13724633526,0,0,0,0,[98383496, 98383496, 98383496, 98383496, 98383496, 105798246, 105798246, 97741222, 105898250, 105898250, 79465436, 87986220, 132494103, 132494103, 132494103, 132494103, 87986220, 87986220, 87986220, 87986220, 65435275, 111333779, 114122210, 160578212, 175429710],[4027626, 4027626, 4027626, 4027626, 4027626, 3728275, 3728275, 4054765, 3724800, 3724800, 5028738, 4522211, 2937969, 2937969, 2937969, 2937969, 4522211, 4522211, 4522211, 4522211, 6146938, 3535887, 3438974, 2393824, 2169350]⟩,
⟨48940,96041113133,14225367324,0,0,0,0,[81145504, 81145504, 81145504, 81145504, 81145504, 94540861, 94540861, 87258660, 94540861, 94540861, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 109626463, 114668364, 160156453, 175429710],[4919760, 4919760, 4919760, 4919760, 4919760, 4191290, 4191290, 4558943, 4191290, 4191290, 5521714, 4522211, 3235545, 3235545, 3235545, 3235545, 4522211, 4522211, 4522211, 4522211, 6370082, 3595225, 3419992, 2400844, 2169350]⟩,
⟨54848,98172192065,16145426187,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 108927561, 108927561, 100617711, 108927561, 108927561, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 111802279, 114668364, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3619515, 3619515, 3933219, 3619515, 3619515, 4908516, 4522211, 2869559, 2869559, 2869559, 2869559, 4522211, 4522211, 4522211, 4522211, 6091316, 3519604, 3419992, 2391897, 2169350]⟩,
⟨50132,95598811527,13987712969,0,0,0,0,[83877498, 83877498, 83877498, 83877498, 83877498, 96340857, 96340858, 88920008, 96340857, 96340857, 73733238, 87986220, 122936710, 122936710, 122936710, 122936710, 87986220, 87986220, 87986220, 87986220, 63605421, 109897050, 111862761, 160223296, 175951741],[4757343, 4757343, 4757343, 4757343, 4757343, 4113938, 4113937, 4475068, 4113938, 4113938, 5435811, 4522211, 3185168, 3185168, 3185168, 3185168, 4522211, 4522211, 4522211, 4522211, 6334717, 3585820, 3517502, 2399732, 2163048]⟩,
⟨45067,95902674047,13496909363,0,0,0,0,[96693273, 96693273, 96693273, 96693273, 96693273, 104784633, 104784633, 96713385, 104784633, 104784633, 78797527, 87986220, 131380486, 131380486, 131380486, 131380486, 87986220, 87986220, 87986220, 87986220, 65222062, 111166373, 113790219, 160536858, 175429710],[4099046, 4099046, 4099046, 4099046, 4099046, 3763504, 3763504, 4098196, 3763504, 3763504, 5074921, 4522211, 2962414, 2962414, 2962414, 2962414, 4522211, 4522211, 4522211, 4522211, 6168818, 3541705, 3450513, 2394512, 2169350]⟩]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 100183156042805551 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 ![5000000000000,1490000000000,0,0] 100183156042805551 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 100183156042805551 ≤ 102529398304400493 := by decide +kernel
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
  | none => ![757845301542,90569719413,17609045831,613339750]
  | some i => match i.val with
    | 1 => ![440467522995,126471894021,17639053319,406863627]
    | 3 => ![440467522995,126471894021,17639053319,406863627]
    | 4 => ![440467522995,126471894021,17639053319,406863627]
    | 5 => ![757044136342,90229549585,17609045831,676933814]
    | 7 => ![940694043322,93905638151,18348751331,538008518]
    | 9 => ![729646934982,92689783491,17633288597,634730951]
    | 10 => ![828644137842,96821824019,19463941232,566002859]
    | 12 => ![687904367096,89736943548,19312671442,769026614]
    | 13 => ![1038634833722,91496531297,17609045831,561608358]
    | 15 => ![840442785182,91496531297,17609045831,561608358]
    | 16 => ![664404609722,90846430736,17609045831,688613073]
    | 17 => ![835221637922,91496531297,17633818042,561608814]
    | 18 => ![681565766942,89691713118,20038501086,777482022]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3419992, 2410231, 2169350]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3419992, 2410231, 2169350]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3674560, 3419992, 2410231, 2169350]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 110755370, 110755370, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 4167061, 4167061, 5500241, 3796962, 3796962, 5322813, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6210644, 3555989, 3555989, 2395828, 2169350]⟩,
⟨49888,93904858148,14353151850,0,0,0,0,[116135011, 116135011, 116135011, 116135011, 116135011, 115173299, 115173299, 86711066, 123475667, 123475667, 84171816, 80546012, 151295887, 151295887, 151295887, 151295887, 80546012, 80546012, 80546012, 80546012, 67674533, 113091957, 115540658, 161012536, 176251605],[3375528, 3375528, 3375528, 3375528, 3375528, 3402443, 3402443, 4588889, 3170084, 3170084, 4739846, 4955399, 2548337, 2548337, 2548337, 2548337, 4955399, 4955399, 4955399, 4955399, 5942287, 3474781, 3392162, 2386594, 2159427]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 110511352, 114668364, 160375047, 175429710],[4416512, 4416512, 4416512, 4416512, 4416512, 4288718, 4288718, 5663905, 3920723, 3920723, 5424465, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6254428, 3564470, 3419992, 2397206, 2169350]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 111721849, 116824352, 160674078, 176324830],[3862064, 3862064, 3862064, 3862064, 3862064, 3824339, 3824339, 5109398, 3530220, 3530220, 5081289, 4722610, 2425902, 2425902, 2425902, 2425902, 4722610, 4722610, 4722610, 4722610, 6100610, 3522399, 3356235, 2392228, 2158543]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 107630676, 107630676, 160248958, 175972981],[4694988, 4694988, 4694988, 4694988, 4694988, 4514019, 4514018, 5936997, 4109289, 4109289, 5586507, 4749185, 2446293, 2446293, 2446293, 2446293, 4749185, 4749185, 4749185, 4749185, 6321139, 3664589, 3664589, 2399305, 2162791]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 114289541, 114668364, 161308376, 175429710],[3037123, 3037123, 3037123, 3037123, 3037123, 3794625, 3794625, 4215366, 3295980, 3295980, 4473559, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5803899, 3433159, 3419992, 2381670, 2169350]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 111866122, 114668364, 160709717, 175429710],[3800512, 3800512, 3800512, 3800512, 3800512, 3794625, 3794625, 5048150, 3486381, 3486381, 5041489, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6083938, 3517385, 3419992, 2391635, 2169350]⟩,
⟨48940,90845650733,15306080741,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 109713590, 114668364, 160177976, 175429710],[4867463, 4867463, 4867463, 4867463, 4867463, 4652786, 4652786, 6097065, 4221696, 4221696, 5677730, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6358695, 3592197, 3419992, 2400486, 2169350]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 111802279, 114668364, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3794625, 3794625, 5075254, 3505780, 3505780, 5059101, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6091316, 3519604, 3419992, 2391897, 2169350]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 107343770, 107343770, 160229813, 175957134],[4741509, 4741509, 4741509, 4741509, 4741509, 4548229, 4548229, 5980171, 4137922, 4137922, 5611112, 4593968, 2457573, 2457573, 2457573, 2457573, 4593968, 4593968, 4593968, 4593968, 6331269, 3674560, 3674560, 2399623, 2162982]⟩,
⟨45067,90568939410,14514754896,0,0,0,0,[93561094, 93561094, 93561094, 93561094, 93561094, 95625648, 95625648, 72983684, 103928017, 103928017, 75251496, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64826954, 110856150, 112913132, 160460223, 175429710],[4240755, 4240755, 4240755, 4240755, 4240755, 4144159, 4144159, 5495454, 3793342, 3793342, 5320110, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6209364, 3552487, 3480996, 2395788, 2169350]⟩]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 98594496534958749 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 ![5000000000000,1490000000000,0,0] 98594496534958749 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 98594496534958749 ≤ 100940738796553691 := by decide +kernel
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
  | none => ![750448096902,91040906009,17609045832,618281639]
  | some i => match i.val with
    | 1 => ![440467522995,126471894021,17639053319,406863627]
    | 3 => ![440467522995,126471894021,17639053319,406863627]
    | 4 => ![440467522995,126471894021,17639053319,406863627]
    | 5 => ![757044136342,91040906009,17609045832,613871979]
    | 7 => ![932904201522,93727505782,18550009332,535274048]
    | 9 => ![729646934982,92689783491,17633288597,634730951]
    | 10 => ![828644137842,96821824019,19463941232,566002859]
    | 12 => ![687904367096,89736943548,19312737026,668075499]
    | 13 => ![1038634833722,91496531297,17609045832,561608688]
    | 15 => ![840442785182,91496531297,17609045832,561608688]
    | 16 => ![664404609722,91040906009,17609045832,688613073]
    | 17 => ![835221637922,91496531297,17633818042,561608688]
    | 18 => ![681565766942,89691713118,20476371054,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 119449474, 116068829, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3282766, 3377380, 2410231, 2169350]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68872021, 119449474, 116068829, 160457803, 175429710],[4245750, 4245750, 4245750, 4245750, 4245750, 4147779, 4147779, 5500241, 3796962, 3796962, 3881561, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5833639, 3282766, 3377380, 2395828, 2169350]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 110419630, 87556723, 164464656, 164464656, 164464656, 164464656, 87556723, 87556723, 87556723, 87556723, 71610764, 120591420, 117178455, 160989006, 176475225],[3402443, 3402443, 3402443, 3402443, 3402443, 3431387, 3431387, 4623656, 3193391, 3193391, 3567658, 4543895, 2329130, 2329130, 2329130, 2329130, 4543895, 4543895, 4543895, 4543895, 5604699, 3250806, 3346325, 2386986, 2156728]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68445357, 119449474, 116068829, 160375047, 175429710],[4416512, 4416512, 4416512, 4416512, 4416512, 4288718, 4288718, 5663905, 3920723, 3920723, 3938037, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5872350, 3282766, 3377380, 2397206, 2169350]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 121668258, 118224817, 160674078, 176324830],[3862064, 3862064, 3862064, 3862064, 3862064, 3824339, 3824339, 5109398, 3530220, 3530220, 3744436, 4382753, 2229348, 2229348, 2229348, 2229348, 4382753, 4382753, 4382753, 4382753, 5733898, 3220668, 3317040, 2392228, 2158543]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 119513075, 118078274, 160248958, 175972981],[4694988, 4694988, 4694988, 4694988, 4694988, 4514019, 4514018, 5936997, 4109289, 4109289, 4024087, 4412737, 2243309, 2243309, 2243309, 2243309, 4412737, 4412737, 4412737, 4412737, 5931332, 3280986, 3321142, 2399305, 2162791]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 119449474, 116068829, 161308376, 175429710],[3037123, 3037123, 3037123, 3037123, 3037123, 3794625, 3794625, 4215366, 3295980, 3295980, 3391124, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5473678, 3282766, 3377380, 2381670, 2169350]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70170826, 119449474, 116068829, 160709717, 175429710],[3800512, 3800512, 3800512, 3800512, 3800512, 3794625, 3794625, 5048150, 3486381, 3486381, 3724430, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5719276, 3282766, 3377380, 2391635, 2169350]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 119449474, 116068829, 160177976, 175429710],[4867463, 4867463, 4867463, 4867463, 4867463, 4652786, 4652786, 6097065, 4221696, 4221696, 4072530, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5964536, 3282766, 3377380, 2400486, 2169350]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 119449474, 116068829, 160693946, 175429710],[3827750, 3827750, 3827750, 3827750, 3827750, 3794625, 3794625, 5075254, 3505780, 3505780, 3733283, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5725747, 3282766, 3377380, 2391897, 2169350]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 119449474, 119449475, 160229813, 175957134],[4741509, 4741509, 4741509, 4741509, 4741509, 4548229, 4548229, 5980171, 4137922, 4137922, 4037153, 4427030, 2144558, 2144558, 2144558, 2144558, 4427030, 4427030, 4427030, 4427030, 5940288, 3282766, 3282766, 2399623, 2162982]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68769300, 119449474, 116068829, 160437879, 175429710],[4286862, 4286862, 4286862, 4286862, 4286862, 4177574, 4177574, 5539644, 3826758, 3826758, 3895158, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5842959, 3282766, 3377380, 2396160, 2169350]⟩]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 100815770946536970 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 ![5000000000000,1490000000000,0,0] 100815770946536970 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 100815770946536970 ≤ 103162013208131912 := by decide +kernel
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
  | none => ![1452973649068,119573284664,18399307206,473280130]
  | some i => match i.val with
    | 1 => ![440467429085,127883484004,17320482739,406356235]
    | 3 => ![415725206354,127883484004,17320482739,430885918]
    | 4 => ![415725206354,127883484004,17320482739,430885918]
    | 5 => ![1397627369328,104737568821,17290475777,503565602]
    | 7 => ![1405530433648,104737568821,17290475777,503565602]
    | 9 => ![1295880051048,104737568821,17596282277,521180000]
    | 10 => ![1529516376368,105165391575,17617437609,495160226]
    | 12 => ![1366583085197,105027080274,18737263419,493974266]
    | 13 => ![1821676164248,104737568821,17290475777,503565602]
    | 15 => ![1461173343148,104737568821,17290475777,503565602]
    | 16 => ![1564901085197,107424709383,19492300137,441933810]
    | 17 => ![1577562120988,104737568821,17290475777,503565602]
    | 18 => ![1729232294088,106864432940,22460178459,439968482]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 154422962, 169722927],[5495874, 5495874, 5495874, 5495874, 5495874, 4542969, 4542969, 4075949, 4542969, 4542969, 3226777, 4323071, 2264922, 2264922, 2264922, 2264922, 4323071, 4323071, 4323071, 4323071, 5968274, 3177413, 3275009, 2496284, 2241602]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999002, 70999001, 70999002, 70999002, 70999002, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 123213798, 119726616, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 2660598, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5341137, 3177413, 3275009, 2471878, 2241602]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204921, 115173299, 115173299, 145515745, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75070465, 123213798, 119726616, 155913024, 169722927],[3497357, 3497357, 3497357, 3497357, 3497357, 3402443, 3402443, 3093700, 3402443, 3402443, 2652136, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5332627, 3177413, 3275009, 2471480, 2241602]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 123213799, 120087237, 155581814, 170062712],[3804229, 3804229, 3804229, 3804229, 3804229, 3460083, 3460083, 3098249, 3460083, 3460083, 2769557, 3769804, 1941993, 1941993, 1941993, 1941993, 3769804, 3769804, 3769804, 3769804, 5465285, 3177413, 3264916, 2476994, 2235946]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 123578294, 120080795, 156287536, 170056643],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 3032344, 3306709, 3306709, 2543867, 3770487, 1915602, 1915602, 1915602, 1915602, 3770487, 3770487, 3770487, 3770487, 5199117, 3167212, 3265097, 2465246, 2236047]⟩,
⟨51784,105026300271,12451810798,0,0,0,0,[109326599, 109326599, 109326599, 109326599, 109326599, 117488077, 117488077, 131350433, 117488077, 117488077, 143615690, 108708804, 199042219, 199042219, 199042219, 199042219, 108708804, 108708804, 108708804, 108708804, 74463922, 123501734, 121433125, 155795379, 170920664],[3605647, 3605647, 3605647, 3605647, 3605647, 3337659, 3337659, 2963074, 3337659, 3337659, 2693843, 3627118, 1884279, 1884279, 1884279, 1884279, 3627118, 3627118, 3627118, 3627118, 5377670, 3169355, 3227249, 2473439, 2223787]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 165817517, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 81551274, 123213798, 119726616, 157170034, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2306611, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4895637, 3177413, 3275009, 2450556, 2241602]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213798, 119726616, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 2599366, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5272709, 3177413, 3275009, 2468682, 2241602]⟩,
⟨48940,107423929380,11857616142,0,0,0,0,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 125886315, 122323495, 156394419, 171416459],[3122048, 3122048, 3122048, 3122048, 3122048, 2955307, 2955307, 2723184, 2955307, 2955307, 2515132, 3532725, 1784947, 1784947, 1784947, 1784947, 3532725, 3532725, 3532725, 3532725, 5161014, 3102617, 3202330, 2463467, 2217801]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 123213798, 119726616, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2504850, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5147380, 3177413, 3275009, 2462830, 2241602]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 223562123, 223562123, 122100584, 122100584, 122100584, 122100584, 80111611, 125329088, 125823355, 156890798, 171827287],[2809680, 2809680, 2809680, 2809680, 2809680, 2972734, 2972734, 2427147, 2972734, 2972734, 2381682, 3208569, 1667531, 1667531, 1667531, 1667531, 3208569, 3208569, 3208569, 3208569, 4984059, 3118212, 3104379, 2455204, 2212842]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136476, 134103638, 124136476, 124136475, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 124527056, 121002705, 156056331, 170925287],[3372649, 3372649, 3372649, 3372649, 3372649, 3151590, 3151590, 2902639, 3151590, 3151590, 2606025, 3672749, 1851829, 1851829, 1851829, 1851829, 3672749, 3672749, 3672749, 3672749, 5281539, 3140659, 3239295, 2469095, 2223731]⟩]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 111482697501994218 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 ![5000000000000,1490000000000,0,0] 111482697501994218 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 111482697501994218 ≤ 113929371503446994 := by decide +kernel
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
  | none => ![1406219038448,100512438671,17565122724,500778815]
  | some i => match i.val with
    | 1 => ![440467756696,127883484004,17320482739,406356315]
    | 3 => ![440467756696,127883484004,17320482739,406356315]
    | 4 => ![440467756696,127883484004,17320482739,406356315]
    | 5 => ![1397627369328,100512438671,17290475777,503184999]
    | 7 => ![1413258036168,100571962148,18065796977,498807603]
    | 9 => ![1371752050788,100512438671,17290475777,512092971]
    | 10 => ![1529516376368,101459361421,18437614117,469422409]
    | 12 => ![1400678285197,100752972457,19087280507,502330595]
    | 13 => ![1821676164248,100512438671,17290475777,500782148]
    | 15 => ![1461173343148,100512438671,17290475777,500782148]
    | 16 => ![1603035885197,102738784643,19114671649,449718980]
    | 17 => ![1577562120988,100512438671,17290475777,500782148]
    | 18 => ![1749596787868,103258931590,22669235899,429300291]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941952, 4941952, 4436383, 4941952, 4941952, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204920, 115264388, 115264388, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 123213799, 119726616, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3399894, 3399894, 3093700, 3399894, 3399894, 2660598, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5341137, 3177413, 3275009, 2471878, 2241602]⟩,
⟨49888,100571182145,12908905169,0,0,0,0,[113060591, 113060591, 113060591, 113060591, 113060591, 116321209, 116321209, 129158460, 116321209, 116321209, 145892737, 106292262, 199657087, 199657087, 199657087, 199657087, 106292262, 106292262, 106292262, 106292262, 75190810, 123272998, 120640910, 155936366, 170584395],[3475871, 3475871, 3475871, 3475871, 3475871, 3370317, 3370317, 3011189, 3370317, 3370317, 2643860, 3711106, 1876856, 1876856, 1876856, 1876856, 3711106, 3711106, 3711106, 3711106, 5324306, 3175756, 3249421, 2471092, 2227847]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 123213799, 119726616, 155810993, 169722927],[3591275, 3591275, 3591275, 3591275, 3591275, 3460083, 3460083, 3098249, 3460083, 3460083, 2688308, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5371264, 3177413, 3275009, 2473179, 2241602]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 151564432, 107533987, 201989516, 201989516, 201989516, 201989516, 107533987, 107533987, 107533987, 107533987, 77001350, 124155568, 121047984, 156287536, 170967950],[3201273, 3201273, 3201273, 3201273, 3201273, 3171744, 3171744, 2896487, 3171744, 3171744, 2543867, 3667949, 1848697, 1848697, 1848697, 1848697, 3667949, 3667949, 3667949, 3667949, 5199117, 3151056, 3238028, 2465246, 2223216]⟩,
⟨51784,100752192454,13405455302,0,0,0,0,[112054214, 112054214, 112054214, 112054214, 112054214, 115470654, 115470654, 128214037, 115470654, 115470654, 145279032, 109967858, 201347505, 201347505, 201347505, 201347505, 109967858, 109967858, 109967858, 109967858, 74994901, 123453023, 121845881, 155898367, 171005902],[3510848, 3510848, 3510848, 3510848, 3510848, 3394121, 3394121, 3037471, 3394121, 3394121, 2657332, 3583360, 1856448, 1856448, 1856448, 1856448, 3583360, 3583360, 3583360, 3583360, 5337852, 3170718, 3215697, 2471724, 2222758]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845292, 115845292, 126204920, 115845292, 115845292, 165817517, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 81551274, 123213798, 119726616, 157170034, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3383636, 3383636, 3093700, 3383636, 3383636, 2306611, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4895637, 3177413, 3275009, 2450556, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204921, 115845292, 115845292, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213799, 119726616, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3383636, 3383636, 3093700, 3383636, 3383636, 2599366, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5272709, 3177413, 3275009, 2468682, 2241602]⟩,
⟨48940,102738004640,12832340112,0,0,0,0,[128242810, 128242810, 128242810, 128242810, 128242810, 129152700, 129152700, 139522624, 129152700, 129152700, 155151091, 110066378, 206746303, 206746303, 206746303, 206746303, 110066378, 110066378, 110066378, 110066378, 78146297, 125428028, 121878179, 156509608, 171511796],[3036666, 3036666, 3036666, 3036666, 3036666, 3011315, 3011315, 2783689, 3011315, 3011315, 2484163, 3579935, 1805950, 1805950, 1805950, 1805950, 3579935, 3579935, 3579935, 3579935, 5119950, 3115443, 3214793, 2461550, 2216650]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845292, 115845292, 126204920, 115845292, 115845292, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 123213798, 119726616, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3383636, 3383636, 3093700, 3383636, 3383636, 2504850, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5147380, 3177413, 3275009, 2462830, 2241602]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 134193185, 134193185, 154409122, 134193185, 134193185, 162301109, 122852590, 224939022, 224939022, 224939022, 224939022, 122852590, 122852590, 122852590, 122852590, 80428753, 125945345, 126069885, 156952311, 171878198],[2773919, 2773919, 2773919, 2773919, 2773919, 2900673, 2900673, 2496514, 2900673, 2900673, 2365145, 3187522, 1656197, 1656197, 1656197, 1656197, 3187522, 3187522, 3187522, 3187522, 4962370, 3100965, 3097480, 2454180, 2212227]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845292, 145549346, 104405257, 196112578, 196112578, 196112578, 196112578, 104405257, 104405257, 104405257, 104405257, 75081191, 123213798, 120022292, 155915104, 170001520],[3495442, 3495442, 3495442, 3495442, 3495442, 3383636, 3383636, 3042479, 3383636, 3383636, 2651398, 3776689, 1919648, 1919648, 1919648, 1919648, 3776689, 3776689, 3776689, 3776689, 5331885, 3177413, 3266734, 2471446, 2236964]⟩]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 109461453916225203 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 ![5000000000000,1490000000000,0,0] 109461453916225203 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 109461453916225203 ≤ 111836297186836615 := by decide +kernel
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
  | none => ![1312513229665,100512438671,17290475802,547430487]
  | some i => match i.val with
    | 1 => ![440467767739,127883484004,17320482739,406356217]
    | 3 => ![440467767739,127883484004,17320482739,406356217]
    | 4 => ![440467767739,127883484004,17320482739,406356217]
    | 5 => ![1397627431425,100512438671,17290475802,517828859]
    | 7 => ![1446253524225,100609820923,18034291602,501433019]
    | 9 => ![1414120178505,100512438671,17290475802,512092971]
    | 10 => ![1529516438465,101313929499,18469799459,478117554]
    | 12 => ![1399937607979,100672057536,18644714373,517025515]
    | 13 => ![1577561852025,100512438671,17290475802,510378018]
    | 15 => ![1461173405245,100512438671,17290475802,510378018]
    | 16 => ![1624330807979,102481469673,18903798513,465216930]
    | 17 => ![1577561852025,100512438671,17290475802,510378018]
    | 18 => ![1749596849965,103258931590,22234273781,431078764]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 143063266, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74287575, 123213798, 119726616, 149455748, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3498839, 3498839, 3132902, 3498839, 3498839, 2705969, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5391702, 3177413, 3275009, 2578968, 2355825]⟩,
⟨49888,100609040920,12900703136,0,0,0,0,[115700233, 115700233, 115700233, 115700233, 115700233, 115687498, 115687498, 128454812, 115687498, 115687498, 145435493, 106178934, 199444213, 199444213, 199444213, 199444213, 106178934, 106178934, 106178934, 106178934, 75044847, 123310651, 120603757, 149602628, 163687422],[3387696, 3387696, 3387696, 3387696, 3387696, 3388052, 3388052, 3030732, 3388052, 3388052, 2653897, 3715044, 1879426, 1879426, 1879426, 1879426, 3715044, 3715044, 3715044, 3715044, 5334398, 3174703, 3250461, 2576523, 2342068]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 123213798, 119726616, 149505566, 162860960],[3473474, 3473474, 3473474, 3473474, 3473474, 3460083, 3460083, 3098249, 3460083, 3460083, 2688308, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5371264, 3177413, 3275009, 2578138, 2355825]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 149497494, 107649762, 202206984, 202206984, 202206984, 202206984, 107649762, 107649762, 107649762, 107649762, 76341534, 124010928, 121085939, 149854132, 164141744],[3201273, 3201273, 3201273, 3201273, 3201273, 3230494, 3230494, 2891330, 3230494, 3230494, 2578273, 3663925, 1846072, 1846072, 1846072, 1846072, 3663925, 3663925, 3663925, 3663925, 5244739, 3155104, 3236966, 2572336, 2334506]⟩,
⟨51784,100671277533,13423509144,0,0,0,0,[111994953, 111994953, 111994953, 111994953, 111994953, 112555923, 112555923, 124977635, 112555923, 112555923, 143175956, 108375951, 198432774, 198432774, 198432774, 198432774, 108375951, 108375951, 108375951, 108375951, 74323549, 123372549, 121324006, 149462726, 164036163],[3512907, 3512907, 3512907, 3512907, 3512907, 3493411, 3493411, 3128048, 3493411, 3493411, 2703496, 3638687, 1891637, 1891637, 1891637, 1891637, 3638687, 3638687, 3638687, 3638687, 5388840, 3172970, 3230303, 2578851, 2336263]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 123213798, 119726616, 149999258, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3448473, 3448473, 3093700, 3448473, 3448473, 2539256, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5193003, 3177413, 3275009, 2569920, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 146163368, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75277202, 123213798, 119726616, 149647695, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3448473, 3448473, 3093700, 3448473, 3448473, 2637920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5318332, 3177413, 3275009, 2575772, 2355825]⟩,
⟨48940,102480689670,12885864461,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 154123034, 109307839, 202924354, 202924354, 205321482, 205321482, 109307839, 109307839, 109307839, 109307839, 77818117, 125172114, 121629507, 150140528, 164597146],[2993893, 2993893, 2993893, 2993893, 2993893, 3051077, 3051077, 2817476, 3051077, 3051077, 2501276, 3606299, 1837411, 1837411, 1817679, 1817679, 3606299, 3606299, 3606299, 3606299, 5142642, 3122606, 3221753, 2567569, 2326925]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 123213798, 119726616, 149999258, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3448473, 3448473, 3093700, 3448473, 3448473, 2539256, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5193003, 3177413, 3275009, 2569920, 2355825]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 133646799, 133646799, 151228333, 133646799, 133646799, 160234170, 121288036, 222074376, 222074376, 222074376, 222074376, 121288036, 121288036, 121288036, 121288036, 79768937, 125945345, 125556977, 150518907, 164910311],[2773919, 2773919, 2773919, 2773919, 2773919, 2912667, 2912667, 2549461, 2912667, 2912667, 2399551, 3231310, 1679777, 1679777, 1679777, 1679777, 3231310, 3231310, 3231310, 3231310, 5007753, 3100965, 3111834, 2561270, 2321712]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 138910946, 103503336, 192521743, 192521743, 192521743, 192521743, 103503336, 103503336, 103503336, 103503336, 72962056, 123213798, 119726616, 149198652, 162860960],[3755983, 3755983, 3755983, 3755983, 3755983, 3698850, 3698850, 3311738, 3698850, 3698850, 2797115, 3811287, 1963000, 1963000, 1963000, 1963000, 3811287, 3811287, 3811287, 3811287, 5497175, 3177413, 3275009, 2583247, 2355825]⟩]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 107088224959787068 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 ![5000000000000,1490000000000,0,0] 107088224959787068 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 107088224959787068 ≤ 109434467221382010 := by decide +kernel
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
  | none => ![1049733634688,101858777836,17309857633,537009665]
  | some i => match i.val with
    | 1 => ![440467756696,130328854160,16768606487,407526438]
    | 3 => ![440467756696,130328854160,16768606487,407526438]
    | 4 => ![440467756696,130328854160,16768606487,407526438]
    | 5 => ![1071753428468,96514216087,16738599525,524752960]
    | 7 => ![1122748303097,97895441249,17870206093,500497932]
    | 9 => ![1015266647028,96524676977,16824843553,556195008]
    | 10 => ![1172989103097,99484474213,18874673728,477495906]
    | 12 => ![1012486303097,96514216087,20204708367,557742834]
    | 13 => ![1377888252128,96514216087,16738599525,514251104]
    | 15 => ![1108680191928,96514216087,16738599525,514251104]
    | 16 => ![1127289405588,97204358289,17304181125,498422336]
    | 17 => ![1197915428568,96514216087,16738599525,514251104]
    | 18 => ![1177697103097,97732250002,21503270271,475343694]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095931, 113095931, 139630090, 103503336, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 123213798, 119726616, 155548606, 169722927],[3830309, 3830309, 3830309, 3830309, 3830309, 3474643, 3474643, 3206441, 3474643, 3474643, 2781330, 3811287, 1950967, 1950967, 1950967, 1950967, 3811287, 3811287, 3811287, 3811287, 5478908, 3177413, 3275009, 2477546, 2241602]⟩,
⟨49888,97894661246,13488768438,0,0,0,0,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 124587507, 121061445, 155702640, 170843909],[3653265, 3653265, 3653265, 3653265, 3653265, 3246532, 3246532, 2983082, 3246532, 3246532, 2726721, 3666522, 1909341, 1909341, 1909341, 1909341, 3666522, 3666522, 3666522, 3666522, 5415716, 3138967, 3237651, 2474982, 2224714]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 123224202, 119799731, 155377982, 169791817],[4059813, 4059813, 4059813, 4059813, 4059813, 3460083, 3460083, 3193775, 3460083, 3460083, 2841819, 3806948, 1997077, 1997077, 1997077, 1997077, 3806948, 3806948, 3806948, 3806948, 5548906, 3177122, 3272963, 2480387, 2240455]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125773819, 122214182, 155854398, 170969511],[3485367, 3485367, 3485367, 3485367, 3485367, 3150400, 3150400, 2826459, 3150400, 3150400, 2672919, 3602041, 1868330, 1868330, 1868330, 1868330, 3602041, 3602041, 3602041, 3602041, 5353526, 3105766, 3205389, 2472456, 2223197]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388, 97354388, 97354388, 97354388, 97354388, 113095931, 113095931, 125833654, 113095931, 113095931, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 123213798, 123814400, 155369583, 170568254],[4071111, 4071111, 4071111, 4071111, 4071111, 3474643, 3474643, 3104091, 3474643, 3474643, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5552352, 3177413, 3160604, 2480526, 2228042]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213799, 119726616, 156473317, 169722927],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 2493920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5132887, 3177413, 3275009, 2462154, 2241602]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095931, 122176627, 113095931, 113095931, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3474643, 3474643, 3206441, 3474643, 3474643, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3177413, 3275009, 2475690, 2241602]⟩,
⟨48940,97203578286,13983561766,0,0,0,0,[108393164, 108393164, 108393164, 108393164, 108393164, 116917434, 116917434, 126304965, 116917434, 116917434, 142339429, 105537805, 197273402, 197273402, 197273402, 197273402, 105537805, 105537805, 105537805, 105537805, 74056509, 123900185, 120393576, 155716358, 170351351],[3638088, 3638088, 3638088, 3638088, 3638088, 3353630, 3353630, 3090900, 3353630, 3353630, 2721858, 3737327, 1905634, 1905634, 1905634, 1905634, 3737327, 3737327, 3737327, 3737327, 5410088, 3158203, 3256343, 2474754, 2231141]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3177413, 3275009, 2471203, 2241602]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 124425204, 125345723, 155868619, 170981281],[3469634, 3469634, 3469634, 3469634, 3469634, 3141492, 3141492, 2811912, 3141492, 3141492, 2667878, 3595999, 1864487, 1864487, 1864487, 1864487, 3595999, 3595999, 3595999, 3595999, 5348457, 3143509, 3117747, 2472219, 2223055]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 123878052, 120372070, 155482093, 170331088],[3919774, 3919774, 3919774, 3919774, 3919774, 3383636, 3383636, 3094626, 3383636, 3383636, 2804910, 3760231, 1968942, 1968942, 1968942, 1968942, 3760231, 3760231, 3760231, 3760231, 5506195, 3158823, 3256945, 2478653, 2231478]⟩]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 107017190323949954 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 ![5000000000000,1490000000000,0,0] 107017190323949954 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 107017190323949954 ≤ 109392033594561366 := by decide +kernel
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
  | none => ![1049733650664,101858777836,17309857633,537009665]
  | some i => match i.val with
    | 1 => ![440467767737,130328854160,16768606487,407526438]
    | 3 => ![440467767737,130328854160,16768606487,407526438]
    | 4 => ![440467767737,130328854160,16768606487,407526438]
    | 5 => ![1071753444444,96514216087,16738599550,524752960]
    | 7 => ![1122748314138,97895441249,17870206093,500497932]
    | 9 => ![1015266663004,96524676977,16824843553,556195008]
    | 10 => ![1172989114138,99484474213,18874673728,477495906]
    | 12 => ![1012486314138,96514216087,17499393850,557742834]
    | 13 => ![1377888268104,96514216087,16738599550,514251105]
    | 15 => ![1108680207904,96514216087,16738599550,514251105]
    | 16 => ![1127289421564,97204358289,17304181150,498422337]
    | 17 => ![1197915444544,96514216087,16738599550,514251105]
    | 18 => ![1177697114138,97732250002,21503254137,475343695]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 139630090, 103503337, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 123213799, 119726616, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3474643, 3474643, 3206441, 3474643, 3474643, 2781330, 3811287, 1950967, 1950967, 1950967, 1950967, 3811287, 3811287, 3811287, 3811287, 5478908, 3177413, 3275009, 2582506, 2355825]⟩,
⟨49888,97894661246,13488768438,0,0,0,0,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 124587507, 121061445, 149397213, 163981942],[3653265, 3653265, 3653265, 3653265, 3653265, 3246532, 3246532, 2983082, 3246532, 3246532, 2726721, 3666522, 1909341, 1909341, 1909341, 1909341, 3666522, 3666522, 3666522, 3666522, 5415716, 3138967, 3237651, 2579942, 2337166]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 123224202, 119799731, 149072555, 162929850],[4059813, 4059813, 4059813, 4059813, 4059813, 3460083, 3460083, 3193775, 3460083, 3460083, 2841819, 3806948, 1997077, 1997077, 1997077, 1997077, 3806948, 3806948, 3806948, 3806948, 5548906, 3177122, 3272963, 2585346, 2354679]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125773819, 122214182, 149548971, 164107544],[3485367, 3485367, 3485367, 3485367, 3485367, 3150400, 3150400, 2826459, 3150400, 3150400, 2672919, 3602041, 1868330, 1868330, 1868330, 1868330, 3602041, 3602041, 3602041, 3602041, 5353526, 3105766, 3205389, 2577416, 2335075]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388, 97354388, 97354388, 97354388, 97354388, 113095932, 113095932, 125833654, 113095932, 113095932, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 123213798, 120623779, 149064156, 163706287],[4071111, 4071111, 4071111, 4071111, 4071111, 3474643, 3474643, 3104091, 3474643, 3474643, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5552352, 3177413, 3249900, 2585486, 2341754]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 146945236, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213799, 119726616, 150167890, 162860960],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 2620757, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5132887, 3177413, 3275009, 2567113, 2355825]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095932, 122176627, 113095932, 113095932, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3474643, 3474643, 3206441, 3474643, 3474643, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3177413, 3275009, 2580649, 2355825]⟩,
⟨48940,97203578286,13983561766,0,0,0,0,[108393164, 108393164, 108393164, 108393164, 108393164, 116917434, 116917434, 126304965, 116917434, 116917434, 142339429, 105537805, 197273402, 197273402, 197273402, 197273402, 105537805, 105537805, 105537805, 105537805, 74056509, 123900185, 120393576, 149410931, 163489384],[3638088, 3638088, 3638088, 3638088, 3638088, 3353630, 3353630, 3090900, 3353630, 3353630, 2721858, 3737327, 1905634, 1905634, 1905634, 1905634, 3737327, 3737327, 3737327, 3737327, 5410088, 3158203, 3256343, 2579714, 2345365]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3177413, 3275009, 2576162, 2355825]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 124425204, 125345723, 149563192, 164119314],[3469634, 3469634, 3469634, 3469634, 3469634, 3141492, 3141492, 2811912, 3141492, 3141492, 2667878, 3595999, 1864487, 1864487, 1864487, 1864487, 3595999, 3595999, 3595999, 3595999, 5348457, 3143509, 3117747, 2577179, 2334879]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 123878052, 120372070, 149176666, 163469121],[3919774, 3919774, 3919774, 3919774, 3919774, 3383636, 3383636, 3094626, 3383636, 3383636, 2804910, 3760231, 1968942, 1968942, 1968942, 1968942, 3760231, 3760231, 3760231, 3760231, 5506195, 3158823, 3256945, 2583613, 2345702]⟩]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 105010961478170930 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 ![5000000000000,1490000000000,0,0] 105010961478170930 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 105010961478170930 ≤ 107385804748782342 := by decide +kernel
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
  | none => ![1033467017564,95403766021,16738599550,547430487]
  | some i => match i.val with
    | 1 => ![440467767737,130328854160,16768606487,407526438]
    | 3 => ![440467767737,130328854160,16768606487,407526438]
    | 4 => ![440467767737,130328854160,16768606487,407526438]
    | 5 => ![1118581219324,95403766021,16738599550,517828859]
    | 7 => ![1209786314138,96873805012,17943318850,489507727]
    | 9 => ![1135073966404,96524676977,16824843553,512516097]
    | 10 => ![1172989114138,99809917560,18802650302,499813115]
    | 12 => ![1045070314138,95403766021,17572707850,543395119]
    | 13 => ![1377888268104,95403766021,16738599550,514251105]
    | 15 => ![1108680207904,95403766021,16738599550,521272227]
    | 16 => ![1156495865824,95740996324,17014964350,506516497]
    | 17 => ![1197915444544,95403766021,16763371210,514251105]
    | 18 => ![1206824714138,95854973845,18733307929,490340737]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2602487, 2355825]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213798, 119726616, 149384627, 162860960],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 2731183, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5420879, 3177413, 3275009, 2580151, 2355825]⟩,
⟨49888,96873025009,13710104026,0,0,0,0,[116325562, 116325562, 116325562, 116325562, 116325562, 118566410, 118566410, 130970203, 118566410, 118566410, 146364063, 107836862, 202558429, 202558429, 202558429, 202558429, 107836862, 107836862, 107836862, 107836862, 75341268, 124675837, 121147276, 149660121, 164199537],[3370195, 3370195, 3370195, 3370195, 3370195, 3307480, 3307480, 2971420, 3307480, 3307480, 2633514, 3657423, 1841829, 1841829, 1841829, 1841829, 3657423, 3657423, 3657423, 3657423, 5313902, 3136495, 3235249, 2575566, 2333544]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 123289043, 119799731, 149434445, 162929850],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 2713522, 3801863, 1935044, 1935044, 1935044, 1935044, 3801863, 3801863, 3801863, 3801863, 5400442, 3175307, 3272963, 2579322, 2354679]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125686412, 122129249, 149548971, 164107544],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 2672919, 3602041, 1868330, 1868330, 1868330, 1868330, 3602041, 3602041, 3602041, 3602041, 5353526, 3108212, 3207767, 2577416, 2335075]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 120710234, 149162579, 163787747],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 2809904, 3766216, 1972748, 1972748, 1972748, 1972748, 3766216, 3766216, 3766216, 3766216, 5511974, 3177413, 3247481, 2583848, 2340398]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77959187, 123213798, 119726616, 150167890, 162860960],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 2493920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5132887, 3177413, 3275009, 2567113, 2355825]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3177413, 3275009, 2580649, 2355825]⟩,
⟨48940,95740216321,14287957176,0,0,0,0,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 123549194, 120052518, 149499152, 163168032],[3540485, 3540485, 3540485, 3540485, 3540485, 3409743, 3409743, 3149983, 3409743, 3409743, 2690582, 3773484, 1917558, 1917558, 1917558, 1917558, 3773484, 3773484, 3773484, 3773484, 5373896, 3168026, 3265888, 2578245, 2350714]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3177413, 3275009, 2576162, 2355825]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 123662551, 122079277, 149651175, 164192133],[3378165, 3378165, 3378165, 3378165, 3378165, 3313084, 3313084, 2961347, 3313084, 3313084, 2636686, 3558616, 1840710, 1840710, 1840710, 1840710, 3558616, 3558616, 3558616, 3558616, 5317091, 3164854, 3209165, 2575714, 2333667]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503337, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 123213798, 119726616, 149127531, 162860960],[3985865, 3985865, 3985865, 3985865, 3985865, 3698850, 3698850, 3311738, 3698850, 3698850, 2822329, 3811287, 1982220, 1982220, 1982220, 1982220, 3811287, 3811287, 3811287, 3811287, 5526352, 3177413, 3275009, 2584431, 2355825]⟩]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 104220069776050083 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 ![5000000000000,1490000000000,0,0] 104220069776050083 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 104220069776050083 ≤ 106566312037645025 := by decide +kernel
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
  | none => ![1033467001588,95403766021,16738599525,547430487]
  | some i => match i.val with
    | 1 => ![440467756696,130328854160,16768606487,407526438]
    | 3 => ![440467756696,130328854160,16768606487,407526438]
    | 4 => ![440467756696,130328854160,16768606487,407526438]
    | 5 => ![1118581203348,95403766021,16738599525,517829413]
    | 7 => ![1208577215868,96911928034,17974232797,489846351]
    | 9 => ![1135073950428,96524676977,16824843553,512516096]
    | 10 => ![1172989103097,99809917560,18802650302,499813115]
    | 12 => ![1045070303097,95403766021,17572707825,543395119]
    | 13 => ![1377888252128,95403766021,16738599525,514251104]
    | 15 => ![1108680191928,95403766021,16738599525,521272227]
    | 16 => ![1156495849848,95740996324,17014964325,506516496]
    | 17 => ![1197915428568,95403766021,16763371210,514251104]
    | 18 => ![1206824915288,95854973845,21182803439,490340736]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 123213798, 119726616, 155690054, 169722927],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 2731183, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5420879, 3177413, 3275009, 2475192, 2241602]⟩,
⟨49888,96911148031,13701844745,0,0,0,0,[116209287, 116209287, 116209287, 116209287, 116209287, 118484647, 118484647, 131198250, 118484647, 118484647, 146305069, 107949244, 202769526, 202769526, 202769526, 202769526, 107949244, 107949244, 107949244, 107949244, 75322436, 124713753, 121184118, 155961896, 171058481],[3373449, 3373449, 3373449, 3373449, 3373449, 3309768, 3309768, 2966414, 3309768, 3309768, 2634809, 3653517, 1839280, 1839280, 1839280, 1839280, 3653517, 3653517, 3653517, 3653517, 5315204, 3135434, 3234218, 2470667, 2222123]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 123289043, 119799731, 155739872, 169791817],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 2713522, 3801863, 1935044, 1935044, 1935044, 1935044, 3801863, 3801863, 3801863, 3801863, 5400442, 3175307, 3272963, 2474363, 2240455]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125686412, 122129249, 155854398, 170969511],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 2672919, 3602041, 1868330, 1868330, 1868330, 1868330, 3602041, 3602041, 3602041, 3602041, 5353526, 3108212, 3207767, 2472456, 2223197]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 120710234, 155468006, 170649714],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 2809904, 3766216, 1972748, 1972748, 1972748, 1972748, 3766216, 3766216, 3766216, 3766216, 5511974, 3177413, 3247481, 2478888, 2227058]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213798, 119726616, 156473317, 169722927],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 2493920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5132887, 3177413, 3275009, 2462154, 2241602]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 3177413, 3275009, 2475690, 2241602]⟩,
⟨48940,95740216321,14287957176,0,0,0,0,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 123549194, 120052518, 155804579, 170029999],[3540485, 3540485, 3540485, 3540485, 3540485, 3409743, 3409743, 3149983, 3409743, 3409743, 2690582, 3773484, 1917558, 1917558, 1917558, 1917558, 3773484, 3773484, 3773484, 3773484, 5373896, 3168026, 3265888, 2473285, 2236490]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213799, 119726616, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 3177413, 3275009, 2471203, 2241602]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 123662551, 124967814, 155956603, 171054100],[3378165, 3378165, 3378165, 3378165, 3378165, 3313084, 3313084, 2961347, 3313084, 3313084, 2636686, 3558616, 1840710, 1840710, 1840710, 1840710, 3558616, 3558616, 3558616, 3558616, 5317091, 3164854, 3128323, 2470755, 2222176]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503337, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 123213798, 119726616, 155432958, 169722927],[3985865, 3985865, 3985865, 3985865, 3985865, 3698850, 3698850, 3311738, 3698850, 3698850, 2822329, 3811287, 1982220, 1982220, 1982220, 1982220, 3811287, 3811287, 3811287, 3811287, 5526352, 3177413, 3275009, 2479471, 2241602]⟩]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 106226298904844336 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 ![5000000000000,1490000000000,0,0] 106226298904844336 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 106226298904844336 ≤ 108572541166439278 := by decide +kernel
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
  | none => ![781655333468,91990567616,16929914137,562685383]
  | some i => match i.val with
    | 1 => ![440467756696,129481136869,16959921098,406863627]
    | 3 => ![440467756696,129481136869,16959921098,406863627]
    | 4 => ![440467756696,129481136869,16959921098,406863627]
    | 5 => ![757044002008,92039045870,16954272495,581668377]
    | 7 => ![934804351588,93657513652,18346468969,484751578]
    | 9 => ![778447362068,95911276094,16954156376,564978078]
    | 10 => ![828644200797,100363959084,18680036123,529103395]
    | 12 => ![700305400797,91943252335,17446759837,630744380]
    | 13 => ![1032863661468,92102357156,16929914137,524405754]
    | 15 => ![835221503588,92102357156,16929914137,524405754]
    | 16 => ![687308861488,91928585178,16929914137,643812673]
    | 17 => ![835221503588,94544998931,16954685821,524405754]
    | 18 => ![687309000797,91928585178,17417517937,643812673]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 3094780, 4149441, 2176246, 2176246, 2176246, 2176246, 4149441, 4149441, 4149441, 4149441, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 3094780, 4149441, 2176246, 2176246, 2176246, 2176246, 4149441, 4149441, 4149441, 4149441, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,129480356866,16958845386,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 3094780, 4149441, 2176246, 2176246, 2176246, 2176246, 4149441, 4149441, 4149441, 4149441, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120569943, 108586317, 108586318, 140140775, 103503337, 194226208, 194226208, 194226208, 194226208, 103503337, 103503337, 103503337, 103503337, 71463753, 123213798, 119726616, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3251407, 3631375, 3631375, 2770120, 3811287, 1942422, 1942422, 1942422, 1942422, 3811287, 3811287, 3811287, 3811287, 5616397, 3177413, 3275009, 2483125, 2241602]⟩,
⟨49888,93656733649,14406907560,0,0,0,0,[115407864, 115407864, 115407864, 115407864, 115407864, 120605262, 120605262, 133915303, 120605262, 120605262, 148812851, 108600042, 203991969, 202924354, 203991969, 203991969, 108600042, 108600042, 108600042, 108600042, 74232086, 124933318, 121397469, 155750413, 170883447],[3395879, 3395879, 3395879, 3395879, 3395879, 3250418, 3250418, 2906773, 3250418, 3250418, 2589669, 3630898, 1828623, 1837411, 1828623, 1828623, 3630898, 3630898, 3630898, 3630898, 5396117, 3129289, 3228247, 2474187, 2224236]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 141184939, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71797074, 123213798, 119726616, 155278121, 169722927],[4123923, 4123923, 4123923, 4123923, 4123923, 3581079, 3581079, 3206436, 3581079, 3581079, 2747200, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5589874, 3177413, 3275009, 2482049, 2241602]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 143633798, 108722511, 199067315, 199067315, 199067315, 199067315, 108722511, 108722511, 108722511, 108722511, 72578809, 125305430, 121759050, 155429745, 170618047],[3862064, 3862064, 3862064, 3862064, 3862064, 3463122, 3463122, 3100966, 3463122, 3463122, 2693446, 3626642, 1883976, 1883976, 1883976, 1883976, 3626642, 3626642, 3626642, 3626642, 5527671, 3118874, 3218127, 2479525, 2227441]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 137372771, 103983274, 190389930, 190389930, 190389930, 190389930, 103983274, 103983274, 103983274, 103983274, 70580140, 123228386, 120336104, 155042085, 170297200],[4603969, 4603969, 4603969, 4603969, 4603969, 3764706, 3764706, 3370622, 3764706, 3764706, 2830879, 3791355, 1988737, 1988737, 1988737, 1988737, 3791355, 3791355, 3791355, 3791355, 5686707, 3177005, 3257951, 2485978, 2232042]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 153596703, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75759205, 123213798, 119726616, 156046611, 169722927],[3167358, 3167358, 3167358, 3167358, 3167358, 3543255, 3543255, 3167358, 3543255, 3543255, 2510038, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5285004, 3177413, 3275009, 2469257, 2241602]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 111121767, 111121767, 123573084, 111121767, 111121767, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 123213798, 119726616, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3543255, 3543255, 3167358, 3543255, 3543255, 2686402, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5519520, 3177413, 3275009, 2479194, 2241602]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 123213798, 119726616, 155002828, 169722927],[4699358, 4699358, 4699358, 4699358, 4699358, 3795739, 3795739, 3397930, 3795739, 3795739, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5702812, 3177413, 3275009, 2486631, 2241602]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 123213798, 119726616, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3447665, 3447665, 3167358, 3447665, 3447665, 2686402, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5519520, 3177413, 3275009, 2479194, 2241602]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 123213798, 120301620, 155002828, 170264709],[4699358, 4699358, 4699358, 4699358, 4699358, 3795739, 3795739, 3397930, 3795739, 3795739, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5702812, 3177413, 3258917, 2486631, 2232583]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 141341439, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71847033, 123213798, 119726616, 155287811, 169722927],[4107188, 4107188, 4107188, 4107188, 4107188, 3698850, 3698850, 3199696, 3698850, 3698850, 2743764, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5585899, 3177413, 3275009, 2481887, 2241602]⟩]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 103824289934251968 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 ![5000000000000,1490000000000,0,0] 103824289934251968 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 103824289934251968 ≤ 106170532195846910 := by decide +kernel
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
  | none => ![1406219172781,100512438671,17565122724,500778815]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406356315]
    | 3 => ![440467522995,127883484004,17320482739,406356315]
    | 4 => ![440467522995,127883484004,17320482739,406356315]
    | 5 => ![1397627503661,100512438671,17290475251,503184999]
    | 7 => ![1417390792481,101089427612,17959015951,497650095]
    | 9 => ![1371751854061,100512438671,17290475251,512092971]
    | 10 => ![1529516179641,101459361421,18437614117,469422626]
    | 12 => ![1400678451495,100752972457,20629758701,502330595]
    | 13 => ![1748007503141,100512438671,17290475251,500782514]
    | 15 => ![1461173477481,100512438671,17290475251,500782514]
    | 16 => ![1603035667021,102225286592,19114682893,449719346]
    | 17 => ![1577561924261,100512438671,17290475251,500782514]
    | 18 => ![1749596851495,103258931590,22669249581,429300291]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204921, 115264388, 115264388, 145130205, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74947391, 127199362, 123599381, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3399894, 3399894, 3093700, 3399894, 3399894, 2660598, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5341137, 3065869, 3166622, 2384581, 2169350]⟩,
⟨49888,101088647609,12796797240,0,0,0,0,[113391236, 113391236, 113391236, 113391236, 113391236, 116600659, 116600659, 129468749, 116600659, 116600659, 146094369, 105908158, 198935593, 198935593, 198935593, 198935593, 105908158, 105908158, 105908158, 105908158, 75255176, 128010698, 124387754, 161193182, 176172533],[3464379, 3464379, 3464379, 3464379, 3464379, 3362496, 3362496, 3004378, 3362496, 3362496, 2639434, 3724455, 1885567, 1885567, 1885567, 1885567, 3724455, 3724455, 3724455, 3724455, 5319855, 3043162, 3144558, 2383587, 2160382]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 127199362, 123599381, 161055325, 175429710],[3591275, 3591275, 3591275, 3591275, 3591275, 3460083, 3460083, 3098249, 3460083, 3460083, 2688308, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5371264, 3065869, 3166622, 2385882, 2169350]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 151564432, 107533987, 201989516, 201989516, 201989516, 201989516, 107533987, 107533987, 107533987, 107533987, 77001350, 128530882, 124920750, 161531868, 176674733],[3201273, 3201273, 3201273, 3201273, 3201273, 3171744, 3171744, 2896487, 3171744, 3171744, 2543867, 3667949, 1848697, 1848697, 1848697, 1848697, 3667949, 3667949, 3667949, 3667949, 5199117, 3028603, 3129641, 2377949, 2154319]⟩,
⟨51784,100752192454,13405455302,0,0,0,0,[112054214, 112054214, 112054214, 112054214, 112054214, 115470654, 115470654, 128214037, 115470654, 115470654, 145279032, 109967858, 201347505, 201347505, 201347505, 201347505, 109967858, 109967858, 109967858, 109967858, 74994901, 127537590, 127537590, 161142700, 176712686],[3510848, 3510848, 3510848, 3510848, 3510848, 3394121, 3394121, 3037471, 3394121, 3394121, 2657332, 3583360, 1856448, 1856448, 1856448, 1856448, 3583360, 3583360, 3583360, 3583360, 5337852, 3056403, 3056403, 2384427, 2153861]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 162223586, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80404006, 127199362, 123599381, 162191843, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3383636, 3383636, 3093700, 3383636, 3383636, 2366435, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4963841, 3065869, 3166622, 2366964, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115845291, 115845291, 126204921, 115845291, 115845291, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 127199362, 123599381, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3383636, 3383636, 3093700, 3383636, 3383636, 2599366, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5272709, 3065869, 3166622, 2381386, 2169350]⟩,
⟨48940,102224506589,12939153364,0,0,0,0,[128242810, 128242810, 128242810, 128242810, 128242810, 129152700, 129152700, 139522624, 129152700, 129152700, 155151091, 110066378, 206746303, 206746303, 206746303, 206746303, 110066378, 110066378, 110066378, 110066378, 78146297, 129413592, 125750944, 161753941, 177218579],[3036666, 3036666, 3036666, 3036666, 3036666, 3011315, 3011315, 2783689, 3011315, 3011315, 2484163, 3579935, 1805950, 1805950, 1805950, 1805950, 3579935, 3579935, 3579935, 3579935, 5119950, 3005589, 3106406, 2374253, 2147753]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 127199362, 123599381, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3383636, 3383636, 3093700, 3383636, 3383636, 2504850, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5147380, 3065869, 3166622, 2375534, 2169350]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 134193185, 134193185, 154409122, 134193185, 134193185, 162301109, 122852590, 224939022, 224939022, 224939022, 224939022, 122852590, 122852590, 122852590, 122852590, 80428753, 130271509, 129942650, 162196643, 177584982],[2773919, 2773919, 2773919, 2773919, 2773919, 2900673, 2900673, 2496514, 2900673, 2900673, 2365145, 3187522, 1656197, 1656197, 1656197, 1656197, 3187522, 3187522, 3187522, 3187522, 4962370, 2986757, 2993975, 2366884, 2143330]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845291, 145549346, 104405257, 196112578, 196112578, 196112578, 196112578, 104405257, 104405257, 104405257, 104405257, 75081191, 127199363, 123895057, 161159437, 175708303],[3495442, 3495442, 3495442, 3495442, 3495442, 3383636, 3383636, 3042479, 3383636, 3383636, 2651398, 3776689, 1919648, 1919648, 1919648, 1919648, 3776689, 3776689, 3776689, 3776689, 5331885, 3065869, 3158347, 2384149, 2165987]⟩]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 111491250470069253 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 ![5000000000000,1490000000000,0,0] 111491250470069253 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 111491250470069253 ≤ 113866093740680665 := by decide +kernel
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
  | none => ![1312513348021,100512438671,17290475251,547430487]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406356217]
    | 3 => ![440467522995,127883484004,17320482739,406356217]
    | 4 => ![440467522995,127883484004,17320482739,406356217]
    | 5 => ![1397627549781,100512438671,17290475251,517828859]
    | 7 => ![1449945292641,101072070410,17938904551,500398455]
    | 9 => ![1414119965801,100512438671,17290475251,512092971]
    | 10 => ![1529516225761,101313929499,18469799459,478117072]
    | 12 => ![1399937363235,100672057536,18644744189,517025515]
    | 13 => ![1821676013641,100512438671,17290475251,510378384]
    | 15 => ![1461173523601,100512438671,17290475251,510378384]
    | 16 => ![1624330563235,102115722155,18903809037,465216448]
    | 17 => ![1577561970381,100512438671,17290475251,510378384]
    | 18 => ![1749596963235,103258931590,22234303597,431075403]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 127199362, 123599381, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 3065869, 3166622, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 143063266, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74287575, 127199363, 123599381, 161005508, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3498839, 3498839, 3132902, 3498839, 3498839, 2705969, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5391702, 3065869, 3166622, 2386711, 2169350]⟩,
⟨49888,101071290407,12800557646,0,0,0,0,[115995596, 115995596, 115995596, 115995596, 115995596, 115937129, 115937129, 128731992, 115937129, 115937129, 145615610, 105835815, 198799706, 198799706, 198799706, 198799706, 105835815, 105835815, 105835815, 105835815, 75102344, 127986291, 124364037, 161163539, 176150187],[3379430, 3379430, 3379430, 3379430, 3379430, 3381066, 3381066, 3022975, 3381066, 3381066, 2649943, 3726970, 1887207, 1887207, 1887207, 1887207, 3726970, 3726970, 3726970, 3726970, 5330423, 3043845, 3145221, 2384081, 2160652]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74544422, 127199362, 123599381, 161055325, 175429710],[3473474, 3473474, 3473474, 3473474, 3473474, 3460083, 3460083, 3098249, 3460083, 3460083, 2688308, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5371264, 3065869, 3166622, 2385882, 2169350]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 149497494, 107649762, 202206984, 202206984, 202206984, 202206984, 107649762, 107649762, 107649762, 107649762, 76341534, 128326382, 124958704, 161403891, 176710495],[3201273, 3201273, 3201273, 3201273, 3201273, 3230494, 3230494, 2891330, 3230494, 3230494, 2578273, 3663925, 1846072, 1846072, 1846072, 1846072, 3663925, 3663925, 3663925, 3663925, 5244739, 3034327, 3128578, 2380080, 2153887]⟩,
⟨51784,100671277533,13423509144,0,0,0,0,[111994953, 111994953, 111994953, 111994953, 111994953, 112555923, 112555923, 124977635, 112555923, 112555923, 143175956, 108375951, 198432774, 198432774, 198432774, 198432774, 108375951, 108375951, 108375951, 108375951, 74323549, 127423811, 125196771, 161012485, 176604913],[3512907, 3512907, 3512907, 3512907, 3512907, 3493411, 3493411, 3128048, 3493411, 3493411, 2703496, 3638687, 1891637, 1891637, 1891637, 1891637, 3638687, 3638687, 3638687, 3638687, 5388840, 3059587, 3121915, 2386595, 2155162]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 163750578, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80891458, 127199362, 123599381, 162286389, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3448473, 3448473, 3093700, 3448473, 3448473, 2341017, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4934863, 3065869, 3166622, 2365390, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 146163368, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75277202, 127199362, 123599381, 161197455, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3448473, 3448473, 3093700, 3448473, 3448473, 2637920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5318332, 3065869, 3166622, 2383516, 2169350]⟩,
⟨48940,102114942152,12961943974,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 154123034, 109307839, 205321482, 202924354, 205321482, 205321482, 109307839, 109307839, 109307839, 109307839, 77818117, 129157678, 125502272, 161690287, 177165896],[2993893, 2993893, 2993893, 2993893, 2993893, 3051077, 3051077, 2817476, 3051077, 3051077, 2501276, 3606299, 1817679, 1837411, 1817679, 1817679, 3606299, 3606299, 3606299, 3606299, 5142642, 3011206, 3113365, 2375312, 2148389]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 127199362, 123599381, 161549018, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3448473, 3448473, 3093700, 3448473, 3448473, 2539256, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5193003, 3065869, 3166622, 2377664, 2169350]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 133646799, 133646799, 151228333, 133646799, 133646799, 160234170, 121288036, 222074376, 222074376, 222074376, 222074376, 121288036, 121288036, 121288036, 121288036, 79768937, 130271509, 129429742, 162068666, 177479062],[2773919, 2773919, 2773919, 2773919, 2773919, 2912667, 2912667, 2549461, 2912667, 2912667, 2399551, 3231310, 1679777, 1679777, 1679777, 1679777, 3231310, 3231310, 3231310, 3231310, 5007753, 2986757, 3005234, 2369014, 2144608]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 138910946, 103503336, 192521743, 192521743, 192521743, 192521743, 103503336, 103503336, 103503336, 103503336, 72962056, 127199362, 123599381, 160748412, 175429710],[3755983, 3755983, 3755983, 3755983, 3755983, 3698850, 3698850, 3311738, 3698850, 3698850, 2797115, 3811287, 1963000, 1963000, 1963000, 1963000, 3811287, 3811287, 3811287, 3811287, 5497175, 3065869, 3166622, 2390991, 2169350]⟩]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 111124251166921819 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 ![5000000000000,1490000000000,0,0] 111124251166921819 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 111124251166921819 ≤ 113470493428516761 := by decide +kernel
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
  | none => ![1452973848712,125306518749,17317182946,553822079]
  | some i => match i.val with
    | 1 => ![440467364379,127883484004,17320482739,406356360]
    | 3 => ![424390968208,127883484004,17320482739,422294688]
    | 4 => ![424390968208,127883484004,17320482739,422294688]
    | 5 => ![1397627568972,102470932654,17290475777,553822079]
    | 7 => ![1405530302232,102470932654,17290475777,553822079]
    | 9 => ![1297204159632,102483472044,17580437777,553241411]
    | 10 => ![1529516244952,103050903802,18085392031,532320191]
    | 12 => ![1372225738941,103165215681,20704141755,521853233]
    | 13 => ![1654686389292,102470932654,17290475777,553822079]
    | 15 => ![1461173542792,102470932654,17290475777,553822079]
    | 16 => ![1594678538941,106439336325,19197430089,500443023]
    | 17 => ![1577561989572,102470932654,17290475777,553822079]
    | 18 => ![1705542171192,106283725402,22462334923,445740659]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[73529549, 73529549, 73529549, 73529549, 73529549, 74761620, 74761620, 69002955, 74761620, 74761620, 117892432, 89237780, 187224499, 187224499, 187224499, 187224499, 89237780, 89237780, 89237780, 89237780, 67253149, 123213798, 119726616, 154396786, 169722927],[5452019, 5452019, 5452019, 5452019, 5452019, 5353982, 5353982, 5821760, 5353982, 5353982, 3326343, 4459024, 2026953, 2026953, 2026953, 2026953, 4459024, 4459024, 4459024, 4459024, 5980518, 3177413, 3275009, 2496719, 2241602]⟩,
⟨66736,127882704001,17319407027,130984629,2971103,96672027,4099944,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5554359, 5554359, 5554359, 5554359, 5554359, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,130984629,2971103,96672027,4099944,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5554359, 5554359, 5554359, 5554359, 5554359, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,102470152651,14639098760,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 105402943, 105402943, 104926952, 105402943, 105402943, 141236546, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74705146, 123213798, 119726616, 155842167, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3742014, 3742014, 3758557, 3742014, 3742014, 2746067, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5358475, 3177413, 3275009, 2472660, 2241602]⟩,
⟨49888,102470152651,12497496746,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 105402943, 105402943, 105520256, 105402943, 105402943, 141622086, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 74828220, 123213798, 119726616, 155866038, 169722927],[3497357, 3497357, 3497357, 3497357, 3497357, 3742014, 3742014, 3737937, 3742014, 3742014, 2737604, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5349377, 3177413, 3275009, 2472262, 2241602]⟩,
⟨53272,102482692041,15567619940,0,0,0,0,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515182, 97387662, 105515183, 105515183, 136337368, 100716505, 189183704, 189183704, 189183704, 189183704, 100716505, 100716505, 100716505, 100716505, 73141212, 123226270, 120068552, 155538828, 170045107],[3799753, 3799753, 3799753, 3799753, 3799753, 3738113, 3738113, 4069705, 3738113, 3738113, 2853607, 3929044, 2003300, 2003300, 2003300, 2003300, 3929044, 3929044, 3929044, 3929044, 5482919, 3177064, 3265439, 2477709, 2236239]⟩,
⟨58946,103050123799,18084345675,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 110594260, 110594260, 114828514, 110594260, 110594260, 147670774, 102437139, 192415707, 192415707, 192415707, 192415707, 102437139, 102437139, 102437139, 102437139, 76759105, 123790613, 120632628, 156240550, 170576592],[3201273, 3201273, 3201273, 3201273, 3201273, 3561589, 3561589, 3414426, 3561589, 3561589, 2608680, 3856339, 1964280, 1964280, 1964280, 1964280, 3856339, 3856339, 3856339, 3856339, 5215867, 3161270, 3249653, 2466028, 2227941]⟩,
⟨51784,103164435678,12867232451,0,0,0,0,[109778010, 109778010, 109778010, 109778010, 109778010, 111617465, 111617465, 103019904, 111617465, 111617465, 139997309, 105969898, 202924354, 210292054, 210292054, 210292054, 105969898, 105969898, 105969898, 105969898, 74309552, 123904303, 123752557, 155765438, 170895883],[3589958, 3589958, 3589958, 3589958, 3589958, 3526027, 3526027, 3831714, 3526027, 3526027, 2773269, 3722309, 1837411, 1776764, 1776764, 1776764, 3722309, 3722309, 3722309, 3722309, 5389953, 3158088, 3162335, 2473937, 2224086]⟩,
⟨46746,102470152651,10439902779,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 105402943, 105402943, 124225675, 105402943, 105402943, 153777232, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 78708432, 123213798, 119726616, 156618639, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3742014, 3742014, 3149094, 3742014, 3742014, 2507032, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5081081, 3177413, 3275009, 2459735, 2241602]⟩,
⟨49416,102470152651,12321278152,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 105402942, 105402942, 109697666, 105402942, 105402942, 144336649, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75694773, 123213799, 119726616, 156034114, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3742014, 3742014, 3592750, 3742014, 3742014, 2678018, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5289459, 3177413, 3275009, 2469465, 2241602]⟩,
⟨48940,106438556322,12062584594,0,0,0,0,[127574225, 127574225, 127574225, 127574225, 127574225, 129711877, 129711877, 119720557, 129711877, 129711877, 150849719, 106534207, 200111551, 200111551, 200111551, 200111551, 106534207, 106534207, 106534207, 106534207, 77773900, 125528463, 121975771, 156437379, 171452015],[3055377, 3055377, 3055377, 3055377, 3055377, 2999041, 2999041, 3275179, 2999041, 2999041, 2555764, 3702697, 1871369, 1871369, 1871369, 1871369, 3702697, 3702697, 3702697, 3702697, 5145699, 3112632, 3212062, 2462752, 2217372]⟩,
⟨54848,102470152651,15187934139,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 105402942, 105402943, 118435549, 105402943, 105402943, 150014695, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77507340, 123213798, 119726616, 156385677, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3742014, 3742014, 3311142, 3742014, 3742014, 2569663, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5164130, 3177413, 3275009, 2463613, 2241602]⟩,
⟨50132,106282945399,11657413515,0,0,0,0,[136443323, 136443323, 136443323, 136443323, 136443323, 129133696, 129133696, 128043659, 129133696, 129133696, 156258233, 118278481, 202924354, 202924354, 202924354, 222171740, 118278481, 118278481, 118278481, 118278481, 79500426, 127005842, 125825898, 156772254, 171729174],[2851281, 2851281, 2851281, 2851281, 2851281, 3011732, 3011732, 3042239, 3011732, 3011732, 2465734, 3315538, 1837411, 1837411, 1837411, 1678976, 3315538, 3315538, 3315538, 3315538, 5026319, 3071285, 3104308, 2457178, 2214026]⟩,
⟨57995,125305738746,17316095677,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 116824825, 116824825, 109082072, 116824825, 116824825, 143936624, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75567075, 123213798, 119726616, 156009346, 169722927],[3372649, 3372649, 3372649, 3372649, 3372649, 3356222, 3356222, 3614145, 3356222, 3356222, 2686798, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5298289, 3177413, 3275009, 2469877, 2241602]⟩]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 109877917550058172 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 ![5000000000000,1490000000000,0,0] 109877917550058172 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 109877917550058172 ≤ 112324591551510948 := by decide +kernel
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
  | none => ![1357721596572,99693793518,17720337349,541254299]
  | some i => match i.val with
    | 1 => ![440467756697,127883484004,17320482739,406356265]
    | 3 => ![440467756697,127883484004,17320482739,406356265]
    | 4 => ![440467756697,127883484004,17320482739,406356265]
    | 5 => ![1397627568972,99852611421,17290475777,533941915]
    | 7 => ![1405530302232,100417833082,17290475777,507918187]
    | 9 => ![1297204159632,99693793518,17580437777,553241411]
    | 10 => ![1529516244952,101868879501,18346984226,474742082]
    | 12 => ![1414330208092,100497800822,19613722299,504236243]
    | 13 => ![1821676032832,100512438671,17290475777,503565602]
    | 15 => ![1461173542792,100512438671,17290475777,503565602]
    | 16 => ![1614171738941,103092157035,19004397377,455589154]
    | 17 => ![1577561989572,100512438671,17290475777,503565602]
    | 18 => ![1749596938941,103258931590,22914595371,445432439]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5554359, 5554359, 5554359, 5554359, 5554359, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003235, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5554359, 5554359, 5554359, 5554359, 5554359, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[72243406, 72243406, 72243406, 72243406, 72243406, 73453927, 73453927, 67795989, 73453927, 73453927, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213799, 119726616, 154348225, 169722927],[5554359, 5554359, 5554359, 5554359, 5554359, 5458036, 5458036, 5931267, 5458036, 5458036, 3348293, 4488997, 2026953, 2026953, 2026953, 2026953, 4488997, 4488997, 4488997, 4488997, 6003234, 3177413, 3275009, 2497528, 2241602]⟩,
⟨53888,99851831418,15219932345,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 109267190, 109267190, 104926952, 109267190, 109267190, 141236546, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74705146, 123213798, 119726616, 155842167, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3607711, 3607711, 3758557, 3607711, 3607711, 2746067, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5358475, 3177413, 3275009, 2472660, 2241602]⟩,
⟨49888,100417053079,12942296945,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 114326485, 114326485, 105520256, 114326485, 114326485, 141622086, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74828220, 123213798, 119726616, 155866038, 169722927],[3497357, 3497357, 3497357, 3497357, 3497357, 3431875, 3431875, 3737937, 3431875, 3431875, 2737604, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5349377, 3177413, 3275009, 2472262, 2241602]⟩,
⟨53272,99693013515,16155720180,0,0,0,0,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515182, 97387662, 105515182, 105515182, 136337368, 100716505, 189183704, 189183704, 189183704, 189183704, 100716505, 100716505, 100716505, 100716505, 73141212, 123213798, 120068552, 155538828, 170045107],[3799753, 3799753, 3799753, 3799753, 3799753, 3738113, 3738113, 4069705, 3738113, 3738113, 2853607, 3929044, 2003300, 2003300, 2003300, 2003300, 3929044, 3929044, 3929044, 3929044, 5482919, 3177413, 3265439, 2477709, 2236239]⟩,
⟨58946,101868099498,18345937870,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 122132022, 122132022, 114828514, 122132022, 122132022, 147670774, 103378118, 194183222, 194183222, 194183222, 194183222, 103378118, 103378118, 103378118, 103378118, 76759105, 124463666, 120941110, 156240550, 170867250],[3201273, 3201273, 3201273, 3201273, 3201273, 3207689, 3207689, 3414426, 3207689, 3207689, 2608680, 3816578, 1942941, 1942941, 1942941, 1942941, 3816578, 3816578, 3816578, 3816578, 5215867, 3142433, 3241019, 2466028, 2224432]⟩,
⟨51784,100497020819,13462389529,0,0,0,0,[113146379, 113146379, 113146379, 113146379, 113146379, 115042276, 115042276, 106180911, 115042276, 115042276, 142051393, 107524722, 202924354, 202924354, 202924354, 202924354, 107524722, 107524722, 107524722, 107524722, 74965265, 124013430, 122466685, 155892619, 171001144],[3472889, 3472889, 3472889, 3472889, 3472889, 3406997, 3406997, 3714976, 3406997, 3406997, 2728180, 3668271, 1837411, 1837411, 1837411, 1837411, 3668271, 3668271, 3668271, 3668271, 5339901, 3155034, 3198323, 2471820, 2222815]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 146945236, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81309029, 123213799, 119726616, 157123048, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2620757, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 4910038, 3177413, 3275009, 2451338, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 109697666, 115173299, 115173299, 144336649, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75694773, 123213799, 119726616, 156034114, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3592750, 3402443, 3402443, 2678018, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5289459, 3177413, 3275009, 2469465, 2241602]⟩,
⟨48940,103091377032,12758834762,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 121184024, 128407599, 128407599, 151800708, 105839843, 198807273, 198807273, 198807273, 198807273, 105839843, 105839843, 105839843, 105839843, 78077478, 125294200, 121748137, 156496260, 171500748],[3011732, 3011732, 3011732, 3011732, 3011732, 3032054, 3032054, 3234221, 3032054, 3032054, 2539934, 3726830, 1887116, 1887116, 1887116, 1887116, 3726830, 3726830, 3726830, 3726830, 5124708, 3119189, 3218433, 2461772, 2216784]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 118435549, 115173299, 115173299, 146945236, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77507340, 123213798, 119726616, 156385677, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3311142, 3402443, 3402443, 2620757, 3973118, 2026953, 2026953, 2026953, 2026953, 3973118, 3973118, 3973118, 3973118, 5164130, 3177413, 3275009, 2463613, 2241602]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 129227473, 129227473, 131351067, 129227473, 129227473, 158407451, 119905315, 202924354, 225227551, 225227551, 225227551, 119905315, 119905315, 119905315, 119905315, 80186508, 126759535, 126359224, 156905325, 171839311],[2773919, 2773919, 2773919, 2773919, 2773919, 3009674, 3009674, 2963060, 3009674, 3009674, 2429958, 3270008, 1837411, 1653822, 1653822, 1653822, 3270008, 3270008, 3270008, 3270008, 4978880, 3078178, 3089382, 2454962, 2212696]⟩,
⟨51867,99693013515,17719283784,0,0,0,0,[108617687, 108617687, 108617687, 108617687, 108617687, 107845611, 107845611, 101931013, 107845611, 107845611, 139289726, 101133721, 189967395, 189967395, 189967395, 189967395, 101133721, 101133721, 101133721, 101133721, 74083675, 123213798, 120205329, 155721627, 170173981],[3630285, 3630285, 3630285, 3630285, 3630285, 3657119, 3657119, 3877725, 3657119, 3657119, 2788801, 3911415, 1993838, 1993838, 1993838, 1993838, 3911415, 3911415, 3911415, 3911415, 5407927, 3177413, 3261611, 2474666, 2234094]⟩]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 107920356319040846 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 ![5000000000000,1490000000000,0,0] 107920356319040846 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 107920356319040846 ≤ 110295199589652258 := by decide +kernel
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
  | none => ![1452973649067,119573284664,18399307206,466436007]
  | some i => match i.val with
    | 1 => ![440467486572,127883484004,17320482739,406356231]
    | 3 => ![428800147481,128760083670,17320482739,417923368]
    | 4 => ![428800147481,128760082678,17320482739,417923368]
    | 5 => ![1397627369327,104252616628,17290475777,503566011]
    | 7 => ![1405530433647,104252616628,17290475777,503566011]
    | 9 => ![1295880051047,104252616628,17596282277,521180000]
    | 10 => ![1529516376367,104680439382,17724761721,489396779]
    | 12 => ![1366802685196,104644946234,19073158379,493891313]
    | 13 => ![1821676164247,104252616628,17290475777,503566011]
    | 15 => ![1461173343147,104252616628,17290475777,503566011]
    | 16 => ![1614171885196,106344401565,19004397377,448744679]
    | 17 => ![1577562120987,104252616628,17290475777,503566011]
    | 18 => ![1684651885196,108285186512,23070939899,411082231]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[71932410, 71932410, 71932410, 71932410, 71932410, 86691035, 86691035, 96258289, 86691035, 86691035, 94079873, 86137629, 130388725, 130388725, 130388725, 130388725, 86137629, 86137629, 86137629, 86137629, 64592751, 115463910, 112196064, 154383468, 169722927],[5579105, 5579105, 5579105, 5579105, 5579105, 4590079, 4590079, 4117426, 4590079, 4590079, 4214564, 4622979, 2984184, 2984184, 2984184, 2984184, 4622979, 4622979, 4622979, 4622979, 6233398, 3394310, 3505918, 2496941, 2241602]⟩,
⟨66736,127882704001,17319407027,132345487,2941231,97676396,4057504,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411047, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,132345487,2941231,97676396,4057504,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3394310, 3505918, 2497528, 2241602]⟩,
⟨53888,104251836625,14243860056,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 118397947, 98102845, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 3312195, 4039485, 2335333, 2335333, 2335333, 2335333, 4039485, 4039485, 4039485, 4039485, 5545427, 3394310, 3505918, 2471878, 2241602]⟩,
⟨49888,104251836625,12111498230,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 118783487, 98102844, 164626363, 164626363, 164626363, 164626363, 98102844, 98102844, 98102844, 98102844, 72478733, 115463910, 112196064, 155913024, 169722927],[3497357, 3497357, 3497357, 3497357, 3497357, 3402443, 3402443, 3093700, 3402443, 3402443, 3301405, 4039485, 2326439, 2326439, 2326439, 2326439, 4039485, 4039485, 4039485, 4039485, 5535634, 3394310, 3505918, 2471480, 2241602]⟩,
⟨53272,104251836625,15194661427,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 113434172, 98102844, 157212552, 157212552, 157212552, 157212552, 98102844, 98102844, 98102844, 98102844, 70771104, 115463910, 112556686, 155581814, 170062712],[3804229, 3804229, 3804229, 3804229, 3804229, 3460083, 3460083, 3098249, 3460083, 3460083, 3462887, 4039485, 2449848, 2449848, 2449848, 2449848, 4039485, 4039485, 4039485, 4039485, 5671512, 3394310, 3493384, 2476994, 2235946]⟩,
⟨58946,104679659379,17723715365,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 129180603, 118593940, 118593941, 124832175, 99569278, 173009460, 173009460, 173009460, 173009460, 99569278, 99569278, 99569278, 99569278, 74409618, 115889405, 112676805, 156287536, 170175892],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306710, 3010703, 3306710, 3306709, 3132119, 3977521, 2198569, 2198569, 2198569, 2198569, 3977521, 3977521, 3977521, 3977521, 5381991, 3382402, 3489209, 2465246, 2234062]⟩,
⟨51784,104644166231,12537073043,0,0,0,0,[109344155, 109344155, 109344155, 109344155, 109344155, 118310156, 118310156, 131366908, 118310156, 118310156, 116894138, 104516568, 162007846, 162007846, 162007846, 162007846, 104516568, 104516568, 104516568, 104516568, 71875608, 115854105, 114298676, 155796042, 170921213],[3605036, 3605036, 3605036, 3605036, 3605036, 3314652, 3314652, 2962712, 3314652, 3314652, 3354282, 3772820, 2370026, 2370026, 2370026, 2370026, 3772820, 3772820, 3772820, 3772820, 5583625, 3383390, 3432841, 2473428, 2223780]⟩,
⟨46746,104251836625,10055789108,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 139085259, 98102845, 184274262, 184274262, 184274262, 184274262, 98102845, 98102845, 98102845, 98102845, 78959542, 115463910, 112196064, 157170034, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2793289, 4039485, 2062571, 2062571, 2062571, 2062571, 4039485, 4039485, 4039485, 4039485, 5063718, 3394310, 3505918, 2450556, 2241602]⟩,
⟨49416,104251836625,11937505027,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 121498049, 98102844, 168388574, 168388574, 168388574, 168388574, 98102844, 98102844, 98102844, 98102844, 73345286, 115463910, 112196064, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 3225432, 4039485, 2263813, 2263813, 2263813, 2263813, 4039485, 4039485, 4039485, 4039485, 5466681, 3394310, 3505918, 2468682, 2241602]⟩,
⟨48940,106343621562,12082332070,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 138717698, 128407599, 128407599, 128962109, 104269213, 178733286, 178733286, 178733286, 178733286, 104269213, 104269213, 104269213, 104269213, 75727992, 117544312, 114217586, 156543246, 171539636],[3011732, 3011732, 3011732, 3011732, 3011732, 3032054, 3032054, 2801357, 3032054, 3032054, 3016535, 3781417, 2129466, 2129466, 2129466, 2129466, 3781417, 3781417, 3781417, 3781417, 5287162, 3336086, 3435659, 2460990, 2216314]⟩,
⟨54848,104251836625,14791013738,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3066520, 4039485, 2159350, 2159350, 2159350, 2159350, 4039485, 4039485, 4039485, 4039485, 5326584, 3394310, 3505918, 2462830, 2241602]⟩,
⟨50132,108284406509,11220878014,0,0,0,0,[134772103, 134772103, 134772103, 134772103, 134772103, 139800985, 139800985, 155229472, 139800985, 139800985, 132400497, 118897078, 183498674, 183498674, 183498674, 183498674, 118897078, 118897078, 118897078, 118897078, 76825607, 119474535, 119013041, 156756138, 171715836],[2887966, 2887966, 2887966, 2887966, 2887966, 2777578, 2777578, 2482859, 2777578, 2777578, 2940024, 3298226, 2071934, 2071934, 2071934, 2071934, 3298226, 3298226, 3298226, 3298226, 5211268, 3282064, 3294980, 2457446, 2214187]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 121098024, 101995378, 167834165, 167834165, 167834165, 167834165, 101995378, 101995378, 101995378, 101995378, 73217589, 116777168, 113472154, 156056331, 170925287],[3372649, 3372649, 3372649, 3372649, 3372649, 3151590, 3151590, 2902639, 3151590, 3151590, 3236627, 3875006, 2273042, 2273042, 2273042, 2273042, 3875006, 3875006, 3875006, 3875006, 5476842, 3357556, 3461567, 2469095, 2223731]⟩]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 109737933006141819 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 ![5000000000000,1490000000000,0,0] 109737933006141819 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 109737933006141819 ≤ 112184607007594595 := by decide +kernel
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
  | none => ![1452973649068,119573284664,18399307206,466436007]
  | some i => match i.val with
    | 1 => ![440467486573,127883484004,17320482739,406356231]
    | 3 => ![428800147482,127883484004,17320482739,417923368]
    | 4 => ![428800147482,127883484004,17320482739,417923368]
    | 5 => ![1397627369328,104252616628,17290475776,503565482]
    | 7 => ![1405530433648,104252616628,17290475776,503565482]
    | 9 => ![1295880051048,104252616628,17596282276,521180000]
    | 10 => ![1529516376368,104680439382,17724761721,489397098]
    | 12 => ![1366710685197,104648786983,18368726176,493925631]
    | 13 => ![1821676164248,104252616628,17290475776,503565482]
    | 15 => ![1461173343148,104252616628,17290475776,503565482]
    | 16 => ![1620689969308,106883649614,18940179376,450551167]
    | 17 => ![1577562120988,104252616628,17290475776,503565482]
    | 18 => ![1684651885197,108285186512,21402812317,411082231]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[71932410, 71932410, 71932410, 71932410, 71932410, 86691035, 86691035, 96258289, 86691035, 86691035, 66074852, 80019043, 91575546, 91575546, 91575546, 91575546, 80019043, 80019043, 80019043, 80019043, 60535205, 103521926, 103936882, 154383468, 169722927],[5579105, 5579105, 5579105, 5579105, 5579105, 4590079, 4590079, 4117426, 4590079, 4590079, 6087425, 4990460, 4340999, 4340999, 4340999, 4340999, 4990460, 4990460, 4990460, 4990460, 6665234, 3810501, 3792967, 2496941, 2241602]⟩,
⟨66736,127882704001,17319407027,132345487,2941231,97676396,4057504,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,132345487,2941231,97676396,4057504,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3817419, 3792967, 2497528, 2241602]⟩,
⟨53888,104251836625,14243860056,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103936882, 103936882, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3792967, 3792967, 2471878, 2241602]⟩,
⟨49888,104251836625,12111498230,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204921, 115173299, 115173299, 90778466, 91816083, 125813185, 125813185, 125813185, 125813185, 91816083, 91816083, 91816083, 91816083, 68421187, 103936882, 103936882, 155913024, 169722927],[3497357, 3497357, 3497357, 3497357, 3497357, 3402443, 3402443, 3093700, 3402443, 3402443, 4381240, 4328855, 3104664, 3104664, 3104664, 3104664, 4328855, 4328855, 4328855, 4328855, 5874543, 3792967, 3792967, 2471480, 2241602]⟩,
⟨53272,104251836625,15194661427,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816082, 91816082, 91816082, 91816082, 66713558, 103936882, 104297503, 155581814, 170062712],[3804229, 3804229, 3804229, 3804229, 3804229, 3460083, 3460083, 3098249, 3460083, 3460083, 4665098, 4328855, 3312155, 3312155, 3312155, 3312155, 4328855, 4328855, 4328855, 4328855, 6029475, 3792967, 3780434, 2476994, 2235946]⟩,
⟨58946,104679659379,17723715365,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 129180603, 118593941, 118593941, 96827154, 93282516, 134196281, 134196281, 134196281, 134196281, 93282516, 93282516, 93282516, 93282516, 70352072, 104754687, 104417623, 156287536, 170175892],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 3010703, 3306709, 3306709, 4093389, 4254820, 2900605, 2900605, 2900605, 2900605, 4254820, 4254820, 4254820, 4254820, 5704855, 3764544, 3776259, 2465246, 2234062]⟩,
⟨51784,104648006980,12536216090,0,0,0,0,[109336797, 109336797, 109336797, 109336797, 109336797, 118303938, 118303938, 131360003, 118303938, 118303938, 88884631, 94698049, 123188449, 123188449, 123188449, 123188449, 94698049, 94698049, 94698049, 94698049, 67816630, 104694182, 105208403, 155795764, 170920983],[3605292, 3605292, 3605292, 3605292, 3605292, 3314826, 3314826, 2962863, 3314826, 3314826, 4476854, 4183354, 3178123, 3178123, 3178123, 3178123, 4183354, 4183354, 4183354, 4183354, 5929394, 3766647, 3748775, 2473432, 2223783]⟩,
⟨46746,104251836625,10055789108,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 103936882, 103936882, 157170034, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3544699, 4328855, 2504154, 2504154, 2504154, 2504154, 4328855, 4328855, 4328855, 4328855, 5344276, 3792967, 3792967, 2450556, 2241602]⟩,
⟨49416,104251836625,11937505027,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816082, 91816082, 91816082, 69287740, 103936882, 103936882, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3792967, 3792967, 2468682, 2241602]⟩,
⟨48940,106882869611,11970162535,0,0,0,0,[129655151, 129655151, 129655151, 129655151, 129655151, 127971475, 127971475, 138246557, 127971475, 127971475, 101275080, 97750270, 140360824, 140360824, 140360824, 140360824, 97750270, 97750270, 97750270, 97750270, 71771956, 108966238, 105882287, 156562935, 171555931],[3000286, 3000286, 3000286, 3000286, 3000286, 3044260, 3044260, 2811699, 3044260, 3044260, 3905442, 4054383, 2765290, 2765290, 2765290, 2765290, 4054383, 4054383, 4054383, 4054383, 5591873, 3618171, 3725354, 2460662, 2216118]⟩,
⟨54848,104251836625,14791013738,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3792967, 3792967, 2462830, 2241602]⟩,
⟨50132,108284406509,11220878014,0,0,0,0,[134772103, 134772103, 134772103, 134772103, 134772103, 139800985, 139800985, 155229472, 139800985, 139800985, 104395477, 106609855, 144685495, 144685495, 144685495, 144685495, 106609855, 106609855, 106609855, 106609855, 72768061, 111645348, 108786727, 156756138, 171715836],[2887966, 2887966, 2887966, 2887966, 2887966, 2777578, 2777578, 2482859, 2777578, 2777578, 3777029, 3700068, 2670360, 2670360, 2670360, 2670360, 3700068, 3700068, 3700068, 3700068, 5512612, 3525058, 3624410, 2457446, 2214187]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 108277427, 105212972, 156056331, 170925287],[3372649, 3372649, 3372649, 3372649, 3372649, 3151590, 3151590, 2902639, 3151590, 3151590, 4264388, 4140653, 3014887, 3014887, 3014887, 3014887, 4140653, 4140653, 4140653, 4140653, 5807507, 3642111, 3748617, 2469095, 2223731]⟩]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 107391089286189578 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 ![5000000000000,1490000000000,0,0] 107391089286189578 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 107391089286189578 ≤ 109837763287642354 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80
