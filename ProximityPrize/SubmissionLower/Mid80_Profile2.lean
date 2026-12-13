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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737715962074,23155674228,572337721,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41312798189,8233817692,685815684],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,417262243601,0,2188740356],
![3491344688469,0,58637477778,0],
![41655117377370,0,0,0],
![0,908091102520,61422439242,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369679201659,100536561657,17744370534,496233515]
  | some i => match i.val with
    | 1 => ![440573480003,125921350584,17774384673,406453841]
    | 3 => ![440573480003,125921350584,17774384673,406453841]
    | 4 => ![440573480003,125921350584,17774384673,406453841]
    | 5 => ![1473360289390,100536561657,17744370534,472390618]
    | 7 => ![1533183280943,100878159007,18087459055,458633529]
    | 9 => ![1493450520088,100540479380,17760985820,468069879]
    | 10 => ![1584956934638,101043355252,18539493826,446728259]
    | 12 => ![1440012228356,101734237774,21082152092,480059450]
    | 13 => ![1821575612035,100536561657,17744370534,468239088]
    | 15 => ![1461524040732,100536561657,17744370534,475112547]
    | 16 => ![1654628013565,101638324462,18850943047,439116082]
    | 17 => ![1577940751878,100536561657,17744370534,468239088]
    | 18 => ![1750016707078,103283713734,22558418915,416766419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 90219103, 90219103, 121998984, 90219103, 90219103, 79277319, 95481128, 90219103, 90219103, 90219103, 90219103, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 103358207, 100432974, 149811416, 162860960],[3328579, 3328579, 3328579, 3328579, 3328579, 3191809, 3191809, 2912984, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5780562, 3818318, 3941953, 2573653, 2356380]⟩,
⟨49888,100853174055,12847812147,0,0,0,0,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 103774476, 100837463, 149992074, 163242078],[3194638, 3194638, 3194638, 3194638, 3194638, 3098857, 3098857, 2858013, 3098857, 3098857, 3556673, 4099094, 3098857, 3098857, 3098857, 3098857, 4099094, 4099094, 4099094, 4099094, 5702108, 3800724, 3924857, 2570645, 2350034]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 103378366, 100452563, 149872086, 162879417],[3283598, 3283598, 3283598, 3283598, 3283598, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4150644, 3160593, 3160593, 3160593, 3160593, 4150644, 4150644, 4150644, 4150644, 5752175, 3817466, 3941125, 2572643, 2356073]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 104290628, 101339006, 150148424, 163714643],[3078719, 3078719, 3078719, 3078719, 3078719, 3018411, 3018411, 2789852, 3018411, 3018411, 3468889, 4073876, 3018411, 3018411, 3018411, 3018411, 4073876, 4073876, 4073876, 4073876, 5637951, 3781563, 3903659, 2568042, 2342166]⟩,
⟨51784,101709047412,13191960577,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 120875261, 120875261, 158023658, 120875261, 120875261, 106215494, 99807087, 120875261, 120875261, 120875261, 120875261, 99807087, 99807087, 99807087, 99807087, 68952808, 106238303, 104368504, 149710709, 164241406],[3403244, 3403244, 3403244, 3403244, 3403244, 3243625, 3243625, 2436920, 3243625, 3243625, 3714648, 3968406, 3243625, 3243625, 3243625, 3243625, 3968406, 3968406, 3968406, 3968406, 5827681, 3713855, 3778856, 2575330, 2333396]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729132, 123729133, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481129, 95481129, 74893624, 103358207, 100432974, 150862983, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3133038, 4151242, 2728765, 2728765, 2728765, 2728765, 4151242, 4151242, 4151242, 4151242, 5346113, 3818318, 3941953, 2556144, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 103358207, 100432974, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3210200, 3210200, 2912984, 3210200, 3210200, 3678174, 4151242, 3210200, 3210200, 3210200, 3210200, 4151242, 4151242, 4151242, 4151242, 5797286, 3818318, 3941953, 2574248, 2356380]⟩,
⟨48940,101613157114,13066320790,0,0,0,0,[132338444, 132338444, 132338444, 132338444, 132338444, 131204183, 131204183, 141738825, 131204183, 131204183, 116683067, 99460652, 132787559, 132787559, 132787559, 132787559, 99460652, 99460652, 99460652, 99460652, 72294306, 104700813, 101737582, 150358822, 164090190],[2942078, 2942078, 2942078, 2942078, 2942078, 2966982, 2966982, 2735685, 2966982, 2966982, 3360980, 3983048, 2932218, 2932218, 2932218, 2932218, 3983048, 3983048, 3983048, 3983048, 5551615, 3767303, 3886814, 2564539, 2335914]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 103358207, 100432974, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3480786, 4151242, 3029313, 3029313, 3029313, 3029313, 4151242, 4151242, 4151242, 4151242, 5646645, 3818318, 3941953, 2568394, 2356380]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 168796599, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 109199496, 106108944, 150646884, 165016231],[2774572, 2774572, 2774572, 2774572, 2774572, 2815971, 2815971, 2257553, 2815971, 2815971, 3230741, 3758901, 2815971, 2815971, 2815971, 2815971, 3758901, 3758901, 3758901, 3758901, 5433411, 3610914, 3718352, 2559742, 2320495]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 103358206, 100432974, 149498312, 162860960],[3598799, 3598799, 3598799, 3598799, 3598799, 3352909, 3352909, 2912984, 3352909, 3352909, 3842540, 4151242, 3352909, 3352909, 3352909, 3352909, 4151242, 4151242, 4151242, 4151242, 5927059, 3818318, 3941953, 2578866, 2356380]⟩]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 105225881197035621 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 ![5000000000000,1490000000000,0,0] 105225881197035621 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 105225881197035621 ≤ 107572135728460986 := by decide +kernel
end p_27_25_25_0_0_v

namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23155674228,572337721,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4147979579,8233817692,685815684],
![0,37164818612,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175535181639,298931601801,61609504300,469047756],
![3491344688470,118324074530,0,1594109567],
![0,0,0,0],
![43743093049890,704055808763,41378222393,0],
![16794677047302,204041861031,23249442839,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039195437,100621822718,18105971971,464617959]
  | some i => match i.val with
    | 1 => ![440573468958,125921350584,17774384673,406453841]
    | 3 => ![440573468958,125921350584,17774384673,406453841]
    | 4 => ![440573468958,125921350584,17774384673,406453841]
    | 5 => ![1397962799897,100536561657,17744370508,482264553]
    | 7 => ![1472087042207,101676115613,18204966924,456408641]
    | 9 => ![1418053361735,100540479380,17760985794,474611815]
    | 10 => ![1529883460299,101043355252,18539493826,446728259]
    | 12 => ![1355273472786,102348672632,19564060085,498526442]
    | 13 => ![1821575596054,100536561657,17744370508,468238805]
    | 15 => ![1461524024751,100536561657,17744370508,468238805]
    | 16 => ![1614559130183,103075062123,19247725826,430406412]
    | 17 => ![1577940735898,100536561657,17744370508,468238805]
    | 18 => ![1750016691098,103283713734,22785872095,403167432]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481129, 94404051, 94404051, 94404051, 94404051, 95481129, 95481129, 95481129, 95481129, 60353500, 103358207, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 103936882, 103936882, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5887095, 3793860, 3793860, 2472460, 2242129]⟩,
⟨49888,101650939197,12674977815,0,0,0,0,[117738667, 117738667, 117738667, 117738667, 117738667, 126840528, 126840528, 137024804, 126840528, 126840528, 111457293, 97137555, 126840528, 126840528, 126840528, 126840528, 97137555, 97137555, 97137555, 97137555, 69452202, 106114675, 104479908, 156112998, 170234578],[3331430, 3331430, 3331430, 3331430, 3331430, 3076636, 3076636, 2839186, 3076636, 3076636, 3532425, 4081234, 3076636, 3076636, 3076636, 3076636, 4081234, 4081234, 4081234, 4081234, 5782361, 3718153, 3774983, 2468733, 2233610]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 103944369, 103956471, 155949823, 169741384],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4150644, 3160593, 3160593, 3160593, 3160593, 4150644, 4150644, 4150644, 4150644, 5858708, 3793600, 3793179, 2471449, 2241822]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 104905411, 104842913, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3434430, 4073876, 2992356, 2992356, 2992356, 2992356, 4073876, 4073876, 4073876, 4073876, 5706197, 3760191, 3762364, 2465826, 2228465]⟩,
⟨51784,102323334841,13054899966,0,0,0,0,[108395822, 108395822, 108395822, 108395822, 108395822, 120356764, 120356764, 146945236, 120356764, 120356764, 105759881, 102026401, 120356764, 120356764, 120356764, 120356764, 102026401, 102026401, 102026401, 102026401, 67633452, 107399995, 106082619, 155760235, 170891577],[3638852, 3638852, 3638852, 3638852, 3638852, 3258140, 3258140, 2621374, 3258140, 3258140, 3730487, 3874607, 3258140, 3258140, 3258140, 3258140, 3874607, 3874607, 3874607, 3874607, 5947414, 3673471, 3719267, 2474606, 2224662]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729133, 133663588, 123729133, 123729133, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 103936882, 103936882, 157168410, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3030095, 4151242, 2636881, 2636881, 2636881, 2636881, 4151242, 4151242, 4151242, 4151242, 5346113, 3793860, 3793860, 2451160, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3550335, 4151242, 3093048, 3093048, 3093048, 3093048, 4151242, 4151242, 4151242, 4151242, 5797286, 3793860, 3793860, 2469264, 2242129]⟩,
⟨48940,103049550040,12767535237,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 133884505, 133884505, 144634356, 133884505, 133884505, 118406159, 100887586, 134748471, 134748471, 134748471, 134748471, 100887586, 100887586, 100887586, 100887586, 71670446, 108788193, 105709281, 156543246, 171392921],[3012441, 3012441, 3012441, 3012441, 3012441, 2908133, 2908133, 2672112, 2908133, 2908133, 3312745, 3922739, 2889164, 2889164, 2889164, 2889164, 3922739, 3922739, 3922739, 3922739, 5601268, 3625212, 3732246, 2461569, 2218608]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3362742, 4151242, 2933790, 2933790, 2933790, 2933790, 4151242, 4151242, 4151242, 4151242, 5646645, 3793860, 3793860, 2463410, 2242129]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 109186945, 109881014, 156952311, 171878198],[2774572, 2774572, 2774572, 2774572, 2774572, 2724087, 2724087, 2229916, 2724087, 2724087, 3127798, 3758901, 2724087, 2724087, 2724087, 2724087, 3758901, 3758901, 3758901, 3758901, 5433411, 3611350, 3587222, 2454758, 2212748]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 104099823, 104363196, 156076615, 170124610],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 3552853, 4138226, 3095356, 3095356, 3095356, 3095356, 4138226, 4138226, 4138226, 4138226, 5799384, 3788196, 3779040, 2469338, 2235441]⟩]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 107793916910164656 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 ![5000000000000,1490000000000,0,0] 107793916910164656 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 107793916910164656 ≤ 110168772450606491 := by decide +kernel
end p_27_25_8_0_0_v

namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737715962074,23155674228,572337721,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5450074525,8233817692,685815684],
![0,35862723666,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,417255676329,61609504300,465681459],
![3491344688469,0,0,1506422812],
![0,0,0,91053054],
![43743093049890,908097669792,41378222393,0],
![16794677047302,0,23249442839,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369679185678,100536561657,17744370508,496234081]
  | some i => match i.val with
    | 1 => ![440573468958,125921350584,17774384673,406453841]
    | 3 => ![440573468958,125921350584,17774384673,406453841]
    | 4 => ![440573468958,125921350584,17774384673,406453841]
    | 5 => ![1473360273409,100536561657,17744370508,472390618]
    | 7 => ![1533183264962,102110148462,18087459029,458633529]
    | 9 => ![1493450835247,100540479380,17760985794,468069879]
    | 10 => ![1584956918657,101043355252,18539493826,446728259]
    | 12 => ![1425299474994,102348672632,19564060085,483442950]
    | 13 => ![1821575596054,100536561657,17744370508,468238803]
    | 15 => ![1461524024751,100536561657,17744370508,475112547]
    | 16 => ![1688939674431,102607445034,18511173596,446774996]
    | 17 => ![1577940735898,100536561657,17744370508,468238803]
    | 18 => ![1750016691098,103283713734,23276903898,416766419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,125890356708,17769044132,135946601,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,125890356708,17769044132,135946601,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481129, 122726252, 122726252, 122726252, 122726252, 95481129, 95481129, 95481129, 95481129, 69472026, 103936882, 103936882, 156116843, 169722927],[3328579, 3328579, 3328579, 3328579, 3328579, 3191809, 3191809, 2912984, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5780562, 3793860, 3793860, 2468669, 2242129]⟩,
⟨49888,102084867903,12580967969,0,0,0,0,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 106944153, 104341370, 156297501, 170104045],[3194638, 3194638, 3194638, 3194638, 3194638, 3098857, 3098857, 2858013, 3098857, 3098857, 3556673, 4099094, 3098857, 3098857, 3098857, 3098857, 4099094, 4099094, 4099094, 4099094, 5702108, 3689317, 3779799, 2465661, 2235784]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 103944369, 103956471, 156177514, 169741384],[3283598, 3283598, 3283598, 3283598, 3283598, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4150644, 3160593, 3160593, 3160593, 3160593, 4150644, 4150644, 4150644, 4150644, 5752175, 3793600, 3793179, 2467658, 2241822]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 104905411, 104842913, 156453851, 170576610],[3078719, 3078719, 3078719, 3078719, 3078719, 3018411, 3018411, 2789852, 3018411, 3018411, 3468889, 4073876, 3018411, 3018411, 3018411, 3018411, 4073876, 4073876, 4073876, 4073876, 5637951, 3760191, 3762364, 2463057, 2228465]⟩,
⟨51784,102323334841,13054899966,0,0,0,0,[113996536, 113996536, 113996536, 113996536, 113996536, 120058608, 120058608, 146945236, 120058608, 120058608, 105497885, 102026401, 120058608, 120058608, 120058608, 120058608, 102026401, 102026401, 102026401, 102026401, 68723730, 107399995, 106082619, 155971704, 171066600],[3444153, 3444153, 3444153, 3444153, 3444153, 3266486, 3266486, 2621374, 3266486, 3266486, 3739594, 3874607, 3266486, 3266486, 3266486, 3266486, 3874607, 3874607, 3874607, 3874607, 5848470, 3673471, 3719267, 2471085, 2222548]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481128, 95481128, 74893624, 103936882, 103936882, 157168410, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3133038, 4151242, 2728765, 2728765, 2728765, 2728765, 4151242, 4151242, 4151242, 4151242, 5346113, 3793860, 3793860, 2451160, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 103936882, 103936882, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3210200, 3210200, 2912984, 3210200, 3210200, 3678174, 4151242, 3210200, 3210200, 3210200, 3210200, 4151242, 4151242, 4151242, 4151242, 5797286, 3793860, 3793860, 2469264, 2242129]⟩,
⟨48940,102582045152,12864781404,0,0,0,0,[135082705, 135082705, 135082705, 135082705, 135082705, 128908993, 128908993, 139259350, 128908993, 128908993, 118356560, 98238752, 134692026, 134692026, 134692026, 134692026, 98238752, 98238752, 98238752, 98238752, 72828525, 107894533, 104840914, 156767866, 170574726],[2881826, 2881826, 2881826, 2881826, 2881826, 3018732, 3018732, 2790124, 3018732, 3018732, 3314133, 4034691, 2890404, 2890404, 2890404, 2890404, 4034691, 4034691, 4034691, 4034691, 5509097, 3656279, 3762433, 2457829, 2228488]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481129, 95481128, 95481128, 71100308, 103936882, 103936882, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3480786, 4151242, 3029313, 3029313, 3029313, 3029313, 4151242, 4151242, 4151242, 4151242, 5646645, 3793860, 3793860, 2463410, 2242129]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 174039783, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 109186945, 110459922, 156952311, 171878198],[2774572, 2774572, 2774572, 2774572, 2774572, 2815971, 2815971, 2186645, 2815971, 2815971, 3230741, 3758901, 2815971, 2815971, 2815971, 2815971, 3758901, 3758901, 3758901, 3758901, 5433411, 3611350, 3567097, 2454758, 2212748]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 103936882, 103936882, 155803739, 169722927],[3598799, 3598799, 3598799, 3598799, 3598799, 3352909, 3352909, 2912984, 3352909, 3352909, 3842540, 4151242, 3352909, 3352909, 3352909, 3352909, 4151242, 4151242, 4151242, 4151242, 5927059, 3793860, 3793860, 2473882, 2242129]⟩]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 107313955439739655 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 ![5000000000000,1490000000000,0,0] 107313955439739655 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 107313955439739655 ≤ 109660209971165020 := by decide +kernel
end p_27_25_9_0_0_v

namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1257189299768,31836238789,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41323503201,0,597592632],
![0,0,8279218852,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1944643167244,417262243601,0,567052891],
![3491344688469,0,58637477778,1621687466],
![0,0,0,0],
![41655117377370,908091102520,38575886611,0],
![16137207159945,0,22846552631,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1129254470184,113073699666,19635909423,499929375]
  | some i => match i.val with
    | 1 => ![440573480004,123586488507,18301321231,407624245]
    | 3 => ![440573480004,123586488507,18301321231,407624245]
    | 4 => ![440573480004,123586488507,18301321231,407624245]
    | 5 => ![1072010665273,91845292084,18271307093,556462139]
    | 7 => ![1138468035795,93252740970,19684571282,496730799]
    | 9 => ![1001774331298,91859914819,18333322973,563974382]
    | 10 => ![1173270631528,93703186506,20163936620,477613988]
    | 12 => ![1015880872055,91941098537,21159495831,556122398]
    | 13 => ![1376391071503,91845292084,18271307093,556462139]
    | 15 => ![1108946291156,91845292084,18271307093,556462139]
    | 16 => ![1112158343864,91845292084,18271307093,556462139]
    | 17 => ![1198202944253,91845292084,18271307093,556462139]
    | 18 => ![1190416531122,94149714123,22388003398,469761300]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353501, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 4208675, 4151242, 3679736, 3679736, 3679736, 3679736, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 4208675, 4151242, 3679736, 3679736, 3679736, 3679736, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 94216138, 95481128, 107219764, 107219764, 107219764, 107219764, 95481128, 95481128, 95481128, 95481128, 60353500, 103358206, 100432974, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 4208675, 4151242, 3679736, 3679736, 3679736, 3679736, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 113603304, 95481128, 129282729, 129282729, 129282729, 129282729, 95481128, 95481128, 95481128, 95481128, 66542346, 103358206, 100432974, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3172320, 3172320, 2920258, 3172320, 3172320, 3457823, 4151242, 3009169, 3009169, 3009169, 3009169, 4151242, 4151242, 4151242, 4151242, 6046432, 3818318, 3941953, 2583114, 2356380]⟩,
⟨49888,93229585679,14499448373,0,0,0,0,[109441754, 109441754, 109441754, 109441754, 109441754, 132971458, 132971458, 143647998, 132971458, 132971458, 116844663, 100564777, 132971458, 132971458, 132971458, 132971458, 100564777, 100564777, 100564777, 100564777, 67577065, 105073321, 102099548, 149443872, 164020558],[3602492, 3602492, 3602492, 3602492, 3602492, 2928180, 2928180, 2693768, 2928180, 2928180, 3356457, 3936382, 2928180, 2928180, 2928180, 2928180, 3936382, 3936382, 3936382, 3936382, 5952531, 3754354, 3871515, 2579772, 2337073]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841373, 133784840, 123841372, 123841372, 110177639, 95533945, 125384257, 125384257, 125384257, 125384257, 95533945, 95533945, 95533945, 95533945, 65448792, 103433451, 100506090, 149031074, 162929850],[4116578, 4116578, 4116578, 4116578, 4116578, 3160593, 3160593, 2910322, 3160593, 3160593, 3576910, 4149010, 3117402, 3117402, 3117402, 3117402, 4149010, 4149010, 4149010, 4149010, 6146998, 3815138, 3938863, 2586645, 2355233]⟩,
⟨58946,93679923134,20158052080,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 134903189, 134903189, 146949484, 134903189, 134903189, 118542114, 102191769, 134903189, 134903189, 134903189, 134903189, 102191769, 102191769, 102191769, 102191769, 68118931, 105622233, 102632925, 149548971, 164107544],[3486187, 3486187, 3486187, 3486187, 3486187, 2885767, 2885767, 2621304, 2885767, 2885767, 3308939, 3867617, 2885767, 2885767, 2885767, 2885767, 3867617, 3867617, 3867617, 3867617, 5903356, 3735272, 3848972, 2578023, 2335625]⟩,
⟨51784,91918257964,15376494272,0,0,0,0,[97657353, 97657353, 97657353, 97657353, 97657353, 126167229, 126167229, 154411430, 126167229, 126167229, 110865651, 95827178, 126167229, 126167229, 126167229, 126167229, 95827178, 95827178, 95827178, 95827178, 65668422, 104132527, 103838451, 149073674, 163714164],[4059264, 4059264, 4059264, 4059264, 4059264, 3095484, 3095484, 2497063, 3095484, 3095484, 3552993, 4136617, 3095484, 3095484, 3095484, 3095484, 4136617, 4136617, 4136617, 4136617, 6125741, 3787059, 3798020, 2585936, 2342174]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 128449016, 95481128, 146177434, 146177434, 146177434, 146177434, 95481128, 95481128, 95481128, 95481128, 71281451, 103358206, 100432974, 150162370, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3031608, 4151242, 2638232, 2638232, 2638232, 2638232, 4151242, 4151242, 4151242, 4151242, 5632228, 3818318, 3941953, 2567810, 2356380]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 115404796, 95481128, 131332862, 131332862, 131332862, 131332862, 95481128, 95481129, 95481129, 95481129, 67117425, 103358207, 100432974, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3172320, 3172320, 2920258, 3172320, 3172320, 3396764, 4151242, 2964157, 2964157, 2964157, 2964157, 4151242, 4151242, 4151242, 4151242, 5994243, 3818318, 3941953, 2581257, 2356380]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 123422441, 123422441, 133332273, 123422441, 123422441, 115561450, 95481128, 131511137, 131511137, 131511137, 131511137, 95481128, 95481128, 95481128, 95481128, 67167433, 103358206, 100432974, 149364420, 162860960],[3690415, 3690415, 3690415, 3690415, 3690415, 3172320, 3172320, 2920258, 3172320, 3172320, 3392378, 4151242, 2960243, 2960243, 2960243, 2960243, 4151242, 4151242, 4151242, 4151242, 5989705, 3818318, 3941953, 2581095, 2356380]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 119758147, 95481128, 136287059, 136287059, 136287059, 136287059, 95481128, 95481128, 95481128, 95481128, 68507118, 103358206, 100432974, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3274898, 4151242, 2855383, 2855383, 2855383, 2855383, 4151242, 4151242, 4151242, 4151242, 5868128, 3818318, 3941953, 2576769, 2356380]⟩,
⟨50132,94126343610,14308870606,0,0,0,0,[114435602, 114435602, 114435602, 114435602, 114435602, 135854869, 135854869, 163376341, 135854869, 135854869, 119378374, 103804608, 135854869, 135854869, 135854869, 135854869, 103804608, 103804608, 103804608, 103804608, 68385886, 108353398, 105286792, 149600750, 164150398],[3428889, 3428889, 3428889, 3428889, 3428889, 2864872, 2864872, 2347799, 2864872, 2864872, 3285529, 3799451, 2864872, 2864872, 2864872, 2864872, 3799451, 3799451, 3799451, 3799451, 5879130, 3640327, 3746933, 2577160, 2334911]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 116395289, 100292523, 132460061, 132460061, 132460061, 132460061, 100292523, 100292523, 100292523, 100292523, 67433614, 104981468, 102010295, 149416048, 163997530],[3633282, 3633282, 3633282, 3633282, 3633282, 2939408, 2939408, 2705898, 2939408, 2939408, 3369036, 3947889, 2939408, 2939408, 2939408, 2939408, 3947889, 3947889, 3947889, 3947889, 5965549, 3757547, 3875287, 2580236, 2337456]⟩]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 105659110446453199 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 ![5000000000000,1490000000000,0,0] 105659110446453199 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 105659110446453199 ≤ 108105796717736398 := by decide +kernel
end p_27_26_24_0_0_v

namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1223166744394,31836238789,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![88178072105,2971794073,10027358141,0],
![0,61315123325,0,531892812],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,251855542634,0,539356123],
![4093671169650,148608567194,66866832610,1354192356],
![0,0,0,0],
![42880160894602,699210051870,33795311340,0],
![16794677047302,202715770228,23826886292,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985570761,94561382606,18702228684,537138548]
  | some i => match i.val with
    | 1 => ![440573468958,123586488507,18301321231,407624245]
    | 3 => ![440573468958,123586488507,18301321231,407624245]
    | 4 => ![440573468958,123586488507,18301321231,407624245]
    | 5 => ![1072010649291,91845292084,18271307068,548294549]
    | 7 => ![1150219889634,93346912776,19501579599,505524734]
    | 9 => ![1007999737059,91859914819,18333322948,560509094]
    | 10 => ![1173270620482,92945629627,20331590505,477613749]
    | 12 => ![1002505646722,91917039929,21450209352,563567394]
    | 13 => ![1376391055521,91845292084,18271307068,548294549]
    | 15 => ![1108946275175,91845292084,18271307068,548294549]
    | 16 => ![1112158327882,91845292084,18271307068,548294549]
    | 17 => ![1198202928271,91845292084,18271307068,548294549]
    | 18 => ![1201508195874,93716005109,22265967390,464987823]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 115463911, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 115463910, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 115463911, 112196064, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 116244660, 101767891, 132288643, 132288643, 132288643, 132288643, 101767891, 101767891, 101767891, 101767891, 70599892, 115463910, 112196064, 155548606, 169722927],[3831211, 3831211, 3831211, 3831211, 3831211, 3172320, 3172320, 2920258, 3172320, 3172320, 3373253, 3885533, 2943172, 2943172, 2943172, 2943172, 3885533, 3885533, 3885533, 3885533, 5686474, 3395109, 3506743, 2478130, 2242129]⟩,
⟨49888,93323734889,14479051122,0,0,0,0,[110571478, 110571478, 110571478, 110571478, 110571478, 131735323, 131735323, 142312611, 131735323, 131735323, 120059203, 106193453, 136629666, 136629666, 136629666, 136629666, 106193453, 106193453, 106193453, 106193453, 71817585, 116957001, 113646897, 155784788, 170911898],[3563219, 3563219, 3563219, 3563219, 3563219, 2955321, 2955321, 2723087, 2955321, 2955321, 3266470, 3715414, 2847861, 2847861, 2847861, 2847861, 3715414, 3715414, 3715414, 3715414, 5589557, 3353312, 3456307, 2474197, 2224416]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841372, 133784840, 123841372, 123841372, 113122632, 101990919, 128735716, 128735716, 128735716, 128735716, 101990919, 101990919, 101990919, 101990919, 69603266, 115478450, 112269179, 155355301, 169791817],[4091284, 4091284, 4091284, 4091284, 4091284, 3160593, 3160593, 2910322, 3160593, 3160593, 3474532, 3876106, 3023582, 3023582, 3023582, 3023582, 3876106, 3876106, 3876106, 3876106, 5768651, 3394702, 3504201, 2481348, 2240982]⟩,
⟨58946,92922548025,20325665738,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 148172941, 133014760, 133014760, 121183470, 108613412, 137909103, 137909103, 137909103, 137909103, 108613412, 108613412, 108613412, 108613412, 72176477, 116557997, 114593672, 155854398, 170969511],[3486187, 3486187, 3486187, 3486187, 3486187, 2927229, 2927229, 2600933, 2927229, 2927229, 3234997, 3631288, 2819770, 2819770, 2819770, 2819770, 3631288, 3631288, 3631288, 3631288, 5560993, 3364481, 3423394, 2473038, 2223721]⟩,
⟨51784,91894205129,15381860972,0,0,0,0,[96371576, 96371576, 96371576, 96371576, 96371576, 123536401, 123536401, 156532799, 123536401, 123536401, 112854648, 103327433, 128430744, 128430744, 128430744, 128430744, 103327433, 103327433, 103327433, 103327433, 69517719, 115535251, 115944262, 155338709, 170542701],[4113608, 4113608, 4113608, 4113608, 4113608, 3169130, 3169130, 2461743, 3169130, 3169130, 3483848, 3819619, 3032120, 3032120, 3032120, 3032120, 3819619, 3819619, 3819619, 3819619, 5776415, 3393112, 3381662, 2481624, 2228875]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422441, 133332273, 123422441, 123422441, 131090373, 101767891, 149183348, 149183348, 149183348, 149183348, 101767891, 101767891, 101767891, 101767891, 75338997, 115463910, 112196064, 156467797, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2969481, 3885533, 2584110, 2584110, 2584110, 2584110, 3885533, 3885533, 3885533, 3885533, 5315310, 3395109, 3506743, 2462825, 2242129]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 118046152, 101767890, 134338776, 134338776, 134338776, 134338776, 101767890, 101767890, 101767891, 101767890, 71174971, 115463910, 112196064, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3172320, 3172320, 2920258, 3172320, 3172320, 3322823, 3885533, 2898160, 2898160, 2898160, 2898160, 3885533, 3885533, 3885533, 3885533, 5640703, 3395109, 3506743, 2476272, 2242129]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 123422442, 123422442, 133332273, 123422442, 123422442, 118202806, 101767890, 134517051, 134517051, 134517051, 134517051, 101767890, 101767890, 101767890, 101767890, 71224979, 115463910, 112196064, 155669847, 169722927],[3690415, 3690415, 3690415, 3690415, 3690415, 3172320, 3172320, 2920258, 3172320, 3172320, 3318437, 3885533, 2894245, 2894245, 2894245, 2894245, 3885533, 3885533, 3885533, 3885533, 5636723, 3395109, 3506743, 2476111, 2242129]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 122399504, 101767890, 139292973, 139292973, 139292973, 139292973, 101767890, 101767891, 101767891, 101767890, 72564664, 115463910, 112196064, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 3200956, 3885533, 2789386, 2789386, 2789386, 2789386, 3885533, 3885533, 3885533, 3885533, 5530098, 3395109, 3506743, 2471785, 2242129]⟩,
⟨50132,93692738661,14403443492,0,0,0,0,[115501859, 115501859, 115501859, 115501859, 115501859, 134582089, 134582089, 162485809, 134582089, 134582089, 122560714, 112214111, 139476433, 139476433, 139476433, 139476433, 112214111, 112214111, 112214111, 112214111, 72616126, 117323996, 116906010, 155939672, 171040088],[3394047, 3394047, 3394047, 3394047, 3394047, 2892817, 2892817, 2362626, 2892817, 2892817, 3196443, 3506116, 2785358, 2785358, 2785358, 2785358, 3506116, 3506116, 3506116, 3506116, 5526002, 3343038, 3354739, 2471618, 2222868]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 115170427, 103231579, 131066145, 131066145, 131066145, 131066145, 103231579, 103231579, 103231579, 103231579, 70256971, 115957728, 112675905, 155482093, 170175044],[3920697, 3920697, 3920697, 3920697, 3920697, 3095356, 3095356, 2855047, 3095356, 3095356, 3403344, 3823670, 2970013, 2970013, 2970013, 2970013, 3823670, 3823670, 3823670, 3823670, 5713767, 3381285, 3490062, 2479237, 2234602]⟩]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 107351440447161081 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 ![5000000000000,1490000000000,0,0] 107351440447161081 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 107351440447161081 ≤ 109726295987602916 := by decide +kernel
end p_27_27_0_0_0_v

namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,33989867949,0,0],
![1376008987674,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41473820840,0,566378248],
![0,0,8732573192,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2029631683870,307026286835,61609504300,600768502],
![3491344688469,110229389495,0,1371335769],
![43743093049890,0,0,91053054],
![0,706410434690,40432353957,0],
![16794677047302,201687235104,24195311275,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750357198007,89541345284,17817952727,587676239]
  | some i => match i.val with
    | 1 => ![440573468959,125595306909,17847966892,406961275]
    | 3 => ![440573468959,125595306909,17847966892,406961275]
    | 4 => ![440573468959,125595306909,17847966892,406961275]
    | 5 => ![766363485814,89541345284,17817952727,587676239]
    | 7 => ![966170052344,92031707310,19245155881,538062270]
    | 9 => ![792435750756,91741119800,17842200786,587676239]
    | 10 => ![828843075407,96585172705,19526128162,529234168]
    | 12 => ![688482596975,89541345284,18307942997,642952871]
    | 13 => ![1024560203478,89541345284,17817952727,587676239]
    | 15 => ![829478003544,89541345284,17817952727,587676239]
    | 16 => ![634924964458,91376080427,17817952727,699511685]
    | 17 => ![835421956750,90599728340,17842730358,587676239]
    | 18 => ![670503082927,89541345284,20740947274,661031482]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353501, 103358207, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3854486, 3854486, 2992896, 3854486, 3854486, 4418000, 4151242, 3854486, 3854486, 3854486, 3854486, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3854486, 3854486, 2992896, 3854486, 3854486, 4418000, 4151242, 3854486, 3854486, 3854486, 3854486, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 102502457, 102502457, 130023911, 102502457, 102502457, 90070947, 95481129, 102502457, 102502457, 102502457, 102502457, 95481129, 95481129, 95481129, 95481129, 60353500, 103358206, 103936882, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3854486, 3854486, 2992896, 3854486, 3854486, 4418000, 4151242, 3854486, 3854486, 3854486, 3854486, 4151242, 4151242, 4151242, 4151242, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,89519080514,17512091413,0,0,0,0,[94590002, 94590002, 94590002, 94590002, 94590002, 118912827, 118912827, 130023911, 118912827, 118912827, 104491065, 95481128, 118912827, 118912827, 118912827, 118912827, 95481128, 95481129, 95481129, 95481129, 64956746, 103936882, 103936882, 155241065, 169722927],[4189795, 4189795, 4189795, 4189795, 4189795, 3298561, 3298561, 2992896, 3298561, 3298561, 3774595, 4151242, 3298561, 3298561, 3298561, 3298561, 4151242, 4151242, 4151242, 4151242, 6197503, 3793860, 3793860, 2483250, 2242129]⟩,
⟨49888,92008844997,14763919568,0,0,0,0,[119251580, 119251580, 119251580, 119251580, 119251580, 130003144, 130003144, 140441353, 130003144, 130003144, 114236347, 100614904, 130003144, 130003144, 130003144, 130003144, 100614904, 100614904, 100614904, 100614904, 68067672, 108696196, 105619888, 155844456, 170961282],[3289078, 3289078, 3289078, 3289078, 3289078, 2993352, 2993352, 2764172, 2993352, 2993352, 3435816, 3934264, 2993352, 2993352, 2993352, 2993352, 3934264, 3934264, 3934264, 3934264, 5908008, 3628410, 3735353, 2473204, 2223820]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[97808022, 97808022, 97808022, 97808022, 97808022, 120359971, 120359971, 130023911, 120359971, 120359971, 105762699, 95481129, 120359971, 120359971, 120359971, 120359971, 95481129, 95481129, 95481129, 95481129, 65362682, 106964169, 103936882, 155319800, 169722927],[4052896, 4052896, 4052896, 4052896, 4052896, 3258050, 3258050, 2992896, 3258050, 3258050, 3730389, 4151242, 3258050, 3258050, 3258050, 3258050, 4151242, 4151242, 4151242, 4151242, 6155837, 3688621, 3793860, 2481939, 2242129]⟩,
⟨58946,96561217822,19520396659,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122380763, 122380763, 142295065, 122380763, 122380763, 107538409, 101528424, 122380763, 122380763, 122380763, 122380763, 101528424, 101528424, 101528424, 101528424, 65929531, 108382314, 105919368, 155429745, 170618047],[3862973, 3862973, 3862973, 3862973, 3862973, 3201481, 3201481, 2723473, 3201481, 3201481, 3668659, 3895654, 3201481, 3201481, 3201481, 3201481, 3895654, 3895654, 3895654, 3895654, 6102046, 3639322, 3724942, 2480109, 2227965]⟩,
⟨51784,89519080514,15911801870,0,0,0,0,[84977376, 84977376, 84977376, 84977376, 84977376, 114590027, 114590027, 133599626, 114590027, 114590027, 100692535, 95481129, 114590027, 114590027, 114590027, 114590027, 95481129, 95481129, 95481129, 95481129, 63744164, 103936882, 104514562, 155005874, 170267230],[4693061, 4693061, 4693061, 4693061, 4693061, 3423521, 3423521, 2914388, 3423521, 3423521, 3930982, 4151242, 3423521, 3423521, 3423521, 3423521, 4151242, 4151242, 4151242, 4151242, 6321967, 3793860, 3773778, 2487166, 2233067]⟩,
⟨46746,89519080514,13232027496,0,0,0,0,[126458483, 126458483, 126458483, 126458483, 126458483, 119115948, 119115948, 130023911, 119115948, 119115948, 117084230, 95481128, 133244090, 133244090, 133244090, 133244090, 95481128, 95481128, 95481128, 95481128, 68976784, 103936882, 103936882, 156020787, 169722927],[3087330, 3087330, 3087330, 3087330, 3087330, 3292875, 3292875, 2992896, 3292875, 3292875, 3349750, 4151242, 2922194, 2922194, 2922194, 2922194, 4151242, 4151242, 4151242, 4151242, 5825505, 3793860, 3793860, 2470268, 2242129]⟩,
⟨49416,89519080514,15110927439,0,0,0,0,[102380079, 102380079, 102380079, 102380079, 102380079, 119115948, 119115948, 130023911, 119115948, 119115948, 107569395, 95481128, 122416026, 122416026, 122416026, 122416026, 95481128, 95481128, 95481128, 95481128, 65939422, 103936882, 103936882, 155431663, 169722927],[3859658, 3859658, 3859658, 3859658, 3859658, 3292875, 3292875, 2992896, 3292875, 3292875, 3667582, 4151242, 3200494, 3200494, 3200494, 3200494, 4151242, 4151242, 4151242, 4151242, 6101148, 3793860, 3793860, 2480077, 2242129]⟩,
⟨48940,90421509606,15394306768,0,0,0,0,[78366912, 78366912, 78366912, 78366912, 78366912, 111617301, 111617301, 130023911, 111617301, 111617301, 98080341, 95481128, 111617301, 111617301, 111617301, 111617301, 95481128, 95481128, 95481128, 95481128, 62910290, 105661922, 103936882, 154844137, 169722927],[5105897, 5105897, 5105897, 5105897, 5105897, 3526863, 3526863, 2992896, 3526863, 3526863, 4041387, 4151242, 3526863, 3526863, 3526863, 3526863, 4151242, 4151242, 4151242, 4151242, 6407559, 3733892, 3793860, 2489859, 2242129]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 107859302, 95481128, 122745945, 122745945, 122745945, 122745945, 95481128, 95481128, 95481128, 95481128, 66031967, 105959550, 103936882, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3258050, 3258050, 2992896, 3258050, 3258050, 3657504, 4151242, 3191258, 3191258, 3191258, 3191258, 4151242, 4151242, 4151242, 4151242, 6092750, 3723545, 3793860, 2479778, 2242129]⟩,
⟨50132,89519080514,15313753436,0,0,0,0,[82758200, 82758200, 82758200, 82758200, 82758200, 113592063, 113592063, 151356945, 113592063, 113592063, 99815604, 95481128, 113592063, 113592063, 113592063, 113592063, 95481128, 95481128, 95481128, 95481128, 63464227, 103936882, 107383374, 154951578, 170222292],[4825021, 4825021, 4825021, 4825021, 4825021, 3458213, 3458213, 2547920, 3458213, 3458213, 3968046, 4151242, 3458213, 3458213, 3458213, 3458213, 4151242, 4151242, 4151242, 4151242, 6350701, 3793860, 3674048, 2488070, 2233815]⟩,
⟨45067,89519080514,14715101231,0,0,0,0,[92614411, 92614411, 92614411, 92614411, 92614411, 118024404, 118024404, 130023911, 118024404, 118024404, 103710389, 95481128, 118024404, 118024404, 118024404, 118024404, 95481128, 95481128, 95481128, 95481128, 64707535, 103936882, 103936882, 155192728, 169722927],[4289560, 4289560, 4289560, 4289560, 4289560, 3323431, 3323431, 2992896, 3323431, 3323431, 3803433, 4151242, 3323431, 3323431, 3323431, 3323431, 4151242, 4151242, 4151242, 4151242, 6223083, 3793860, 3793860, 2484055, 2242129]⟩]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 101740529791272641 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 ![5000000000000,1490000000000,0,0] 101740529791272641 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 101740529791272641 ≤ 104086784322698006 := by decide +kernel
end p_27_27_11_0_0_v

namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1385146699367,33632565217,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![232415048792,3572793946,0,492267580],
![0,60864441091,10480712481,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2048684597493,262265729994,0,1728827635],
![4093671169650,138198379834,66866832610,0],
![0,0,0,164720844],
![40792185222082,901925822097,28276463083,0],
![16137207159945,0,23168482040,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750072765195,89898648016,17817952752,587919780]
  | some i => match i.val with
    | 1 => ![440573480003,125595306909,17847966892,406961275]
    | 3 => ![440573480003,125595306909,17847966892,406961275]
    | 4 => ![440573480003,125595306909,17847966892,406961275]
    | 5 => ![757225708550,89898648016,17817952752,587919780]
    | 7 => ![958765860434,91657947321,19259397088,537810461]
    | 9 => ![783297973492,91741119800,17842200786,587919780]
    | 10 => ![828843086450,96553578546,19533120223,529234275]
    | 12 => ![679344815474,89898648016,19472465320,652140926]
    | 13 => ![1043240789499,89898648016,17817952752,587919780]
    | 15 => ![844293860992,89898648016,17817952752,587919780]
    | 16 => ![661365141314,89898648016,17817952752,670219537]
    | 17 => ![835421972730,90599728340,17842730358,587919780]
    | 18 => ![661365301426,89898648016,20841464953,670219537]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3833050, 3833050, 2992896, 3833050, 3833050, 3881964, 4257265, 3382624, 3382624, 3382624, 3382624, 4257265, 4257265, 4257265, 4257265, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3833050, 3833050, 2992896, 3833050, 3833050, 3881964, 4257265, 3382624, 3382624, 3382624, 3382624, 4257265, 4257265, 4257265, 4257265, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3833050, 3833050, 2992896, 3833050, 3833050, 3881964, 4257265, 3382624, 3382624, 3382624, 3382624, 4257265, 4257265, 4257265, 4257265, 6253516, 3395109, 3506743, 2603100, 2356380]⟩,
⟨53888,89876297514,17432848412,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912827, 130023911, 118912827, 118912827, 115826770, 101767890, 131813076, 131813076, 131813076, 131813076, 101767891, 101767890, 101767890, 101767890, 68872021, 115463910, 112196064, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2992896, 3298561, 3298561, 3384951, 3885533, 2953613, 2953613, 2953613, 2953613, 3885533, 3885533, 3885533, 3885533, 5835013, 3395109, 3506743, 2588694, 2356380]⟩,
⟨49888,91635174688,14844874545,0,0,0,0,[118337663, 118337663, 118337663, 118337663, 118337663, 130099346, 130099346, 140545279, 130099346, 130099346, 125656586, 106952881, 142999595, 142999595, 142999595, 142999595, 106952881, 106952881, 106952881, 106952881, 72009932, 117213216, 113895860, 149516668, 164080809],[3314662, 3314662, 3314662, 3314662, 3314662, 2991240, 2991240, 2761891, 2991240, 2991240, 3109778, 3689014, 2708004, 2708004, 2708004, 2708004, 3689014, 3689014, 3689014, 3689014, 5574249, 3346139, 3447652, 2578560, 2336070]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[96680180, 96680180, 96680180, 96680180, 96680180, 120359971, 120359971, 130023911, 120359971, 120359971, 117098404, 101767890, 133260220, 133260220, 133260220, 133260220, 101767890, 101767890, 101767890, 101767890, 69277957, 115463910, 112196064, 148986778, 162860960],[4100564, 4100564, 4100564, 4100564, 4100564, 3258050, 3258050, 2992896, 3258050, 3258050, 3349354, 3885533, 2921840, 2921840, 2921840, 2921840, 3885533, 3885533, 3885533, 3885533, 5798174, 3395109, 3506743, 2587383, 2356380]⟩,
⟨58946,96529631244,19527387042,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122887954, 122887954, 142346089, 122887954, 122887954, 119319793, 107840331, 135788203, 135788203, 135788203, 135788203, 107840331, 107840331, 107840331, 107840331, 69987077, 117512622, 114186793, 149124318, 163756080],[3862973, 3862973, 3862973, 3862973, 3862973, 3187283, 3187283, 2722352, 3187283, 3187283, 3287169, 3658163, 2866336, 2866336, 2866336, 2866336, 3658163, 3658163, 3658163, 3658163, 5735247, 3337758, 3437539, 2585093, 2341476]⟩,
⟨51784,89876297514,15832099148,0,0,0,0,[83849534, 83849534, 83849534, 83849534, 83849534, 114590027, 114590027, 142100291, 114590027, 114590027, 112028240, 101767890, 127490276, 127490276, 127490276, 127490276, 101767891, 101767891, 101767891, 101767891, 67659439, 115463910, 114147083, 148672852, 163382424],[4760126, 4760126, 4760126, 4760126, 4760126, 3423521, 3423521, 2727749, 3423521, 3423521, 3512577, 3885533, 3058447, 3058447, 3058447, 3058447, 3885533, 3885533, 3885533, 3885533, 5945055, 3395109, 3438919, 2592610, 2347698]⟩,
⟨46746,89876297514,13155014998,0,0,0,0,[128764178, 128764178, 128764178, 128764178, 128764178, 119115948, 119115948, 130023911, 119115948, 119115948, 129776733, 101767890, 147688401, 147688401, 147688401, 147688401, 101767890, 101767890, 101767890, 101767890, 73325181, 115463910, 112196064, 149771773, 162860960],[3022786, 3022786, 3022786, 3022786, 3022786, 3292875, 3292875, 2992896, 3292875, 3292875, 2998323, 3885533, 2609001, 2609001, 2609001, 2609001, 3885533, 3885533, 3885533, 3885533, 5469568, 3395109, 3506743, 2574313, 2356380]⟩,
⟨49416,89876297514,15033983218,0,0,0,0,[104208733, 104208733, 104208733, 104208733, 104208733, 119115948, 119115948, 130023911, 119115948, 119115948, 120073391, 101767890, 136645812, 136645812, 136645812, 136645812, 101767890, 101767890, 101767890, 101767890, 70227643, 115463910, 112196064, 149170978, 162860960],[3784410, 3784410, 3784410, 3784410, 3784410, 3292875, 3292875, 2992896, 3292875, 3292875, 3266073, 3885533, 2847507, 2847507, 2847507, 2847507, 3885533, 3885533, 3885533, 3885533, 5716101, 3395109, 3506743, 2584316, 2356380]⟩,
⟨48940,89876297514,15507716890,0,0,0,0,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 130023911, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 112196064, 148618556, 162860960],[4892087, 4892087, 4892087, 4892087, 4892087, 3458213, 3458213, 2992896, 3458213, 3458213, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5970460, 3395109, 3506743, 2593514, 2356380]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 119640685, 101767890, 136153385, 136153385, 136153385, 136153385, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3258050, 3258050, 2992896, 3258050, 3258050, 3278186, 3885533, 2858318, 2858318, 2858318, 2858318, 3885533, 3885533, 3885533, 3885533, 5727095, 3395109, 3506743, 2584762, 2356380]⟩,
⟨50132,89876297514,15235841404,0,0,0,0,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 152090592, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 115761082, 148618556, 163337486],[4892087, 4892087, 4892087, 4892087, 4892087, 3458213, 3458213, 2535705, 3458213, 3458213, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5970460, 3395109, 3386790, 2593514, 2348446]⟩,
⟨45067,89876297514,14646932911,0,0,0,0,[92579285, 92579285, 92579285, 92579285, 92579285, 118515798, 118515798, 130023911, 118515798, 118515798, 115477893, 101767890, 131416047, 131416047, 131416047, 131416047, 101767890, 101767890, 101767890, 101767890, 68760651, 115463910, 112196064, 148886442, 162860960],[4291333, 4291333, 4291333, 4291333, 4291333, 3309675, 3309675, 2992896, 3309675, 3309675, 3394718, 3885533, 2962330, 2962330, 2962330, 2962330, 3885533, 3885533, 3885533, 3885533, 5845119, 3395109, 3506743, 2589054, 2356380]⟩]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 101831743677696307 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 ![5000000000000,1490000000000,0,0] 101831743677696307 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 101831743677696307 ≤ 104177998209121672 := by decide +kernel
end p_27_27_19_0_0_v

namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,33632565217,0,0],
![1385146699367,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![232415048792,3572793946,0,0],
![0,60864441091,10480712481,492267580],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2048684597493,400464109828,0,572908776],
![4093671169650,0,66866832610,1155918859],
![0,0,0,164720844],
![42880160894602,700307888480,33473381932,0],
![16794677047302,201617933619,24148815701,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750072749214,89898648016,17817952728,587919780]
  | some i => match i.val with
    | 1 => ![440573468958,125595306909,17847966892,406961275]
    | 3 => ![440573468958,125595306909,17847966892,406961275]
    | 4 => ![440573468958,125595306909,17847966892,406961275]
    | 5 => ![757225692569,89898648016,17817952728,587919780]
    | 7 => ![958765849390,91657947321,19259397088,537810461]
    | 9 => ![783297957511,91741119800,17842200786,587919780]
    | 10 => ![828843075406,96553578546,19533120223,529234275]
    | 12 => ![679344804430,89898648016,19472481458,652140926]
    | 13 => ![1043240773518,89898648016,17817952728,587919780]
    | 15 => ![844293845012,89898648016,17817952728,587919780]
    | 16 => ![661365125333,89898648016,17817952728,670219537]
    | 17 => ![835421956749,90599728340,17842730358,587919780]
    | 18 => ![661365290382,89898648016,20841481091,670219537]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411047, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3833050, 3833050, 2992896, 3833050, 3833050, 3881964, 4257265, 3382624, 3382624, 3382624, 3382624, 4257265, 4257265, 4257265, 4257265, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411046, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3833050, 3833050, 2992896, 3833050, 3833050, 3881964, 4257265, 3382624, 3382624, 3382624, 3382624, 4257265, 4257265, 4257265, 4257265, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,125564391264,17842608695,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 103009648, 103009648, 130023911, 103009648, 103009648, 101852330, 93253934, 115909897, 115909897, 115909897, 115909897, 93253934, 93253934, 93253934, 93253934, 64411047, 115463910, 112196064, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 3833050, 3833050, 2992896, 3833050, 3833050, 3881964, 4257265, 3382624, 3382624, 3382624, 3382624, 4257265, 4257265, 4257265, 4257265, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,89876297514,17432848412,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 118912827, 118912827, 130023911, 118912827, 118912827, 115826770, 101767890, 131813076, 131813076, 131813076, 131813076, 101767891, 101767891, 101767891, 101767891, 68872021, 115463910, 112196064, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3298561, 3298561, 2992896, 3298561, 3298561, 3384951, 3885533, 2953613, 2953613, 2953613, 2953613, 3885533, 3885533, 3885533, 3885533, 5835013, 3395109, 3506743, 2483710, 2242129]⟩,
⟨49888,91635174688,14844874545,0,0,0,0,[118337663, 118337663, 118337663, 118337663, 118337663, 130099346, 130099346, 140545279, 130099346, 130099346, 125656586, 106952881, 142999595, 142999595, 142999595, 142999595, 106952881, 106952881, 106952881, 106952881, 72009932, 117213216, 113895860, 155822096, 170942776],[3314662, 3314662, 3314662, 3314662, 3314662, 2991240, 2991240, 2761891, 2991240, 2991240, 3109778, 3689014, 2708004, 2708004, 2708004, 2708004, 3689014, 3689014, 3689014, 3689014, 5574249, 3346139, 3447652, 2473576, 2224044]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[96680180, 96680180, 96680180, 96680180, 96680180, 120359971, 120359971, 130023911, 120359971, 120359971, 117098404, 101767890, 133260220, 133260220, 133260220, 133260220, 101767890, 101767890, 101767890, 101767890, 69277957, 115463910, 112196064, 155292205, 169722927],[4100564, 4100564, 4100564, 4100564, 4100564, 3258050, 3258050, 2992896, 3258050, 3258050, 3349354, 3885533, 2921840, 2921840, 2921840, 2921840, 3885533, 3885533, 3885533, 3885533, 5798174, 3395109, 3506743, 2482399, 2242129]⟩,
⟨58946,96529631244,19527387042,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 122887954, 122887954, 142346089, 122887954, 122887954, 119319793, 107840331, 135788203, 135788203, 135788203, 135788203, 107840331, 107840331, 107840331, 107840331, 69987077, 117512622, 114186793, 155429745, 170618047],[3862973, 3862973, 3862973, 3862973, 3862973, 3187283, 3187283, 2722352, 3187283, 3187283, 3287169, 3658163, 2866336, 2866336, 2866336, 2866336, 3658163, 3658163, 3658163, 3658163, 5735247, 3337758, 3437539, 2480109, 2227965]⟩,
⟨51784,89876297514,15832099148,0,0,0,0,[83849534, 83849534, 83849534, 83849534, 83849534, 114590027, 114590027, 142100291, 114590027, 114590027, 112028240, 101767890, 127490276, 127490276, 127490276, 127490276, 101767891, 101767891, 101767891, 101767891, 67659439, 115463910, 114147083, 154978279, 170244391],[4760126, 4760126, 4760126, 4760126, 4760126, 3423521, 3423521, 2727749, 3423521, 3423521, 3512577, 3885533, 3058447, 3058447, 3058447, 3058447, 3885533, 3885533, 3885533, 3885533, 5945055, 3395109, 3438919, 2487625, 2233447]⟩,
⟨46746,89876297514,13155014998,0,0,0,0,[128764178, 128764178, 128764178, 128764178, 128764178, 119115948, 119115948, 130023911, 119115948, 119115948, 129776733, 101767890, 147688401, 147688401, 147688401, 147688401, 101767890, 101767890, 101767890, 101767890, 73325181, 115463910, 112196064, 156077200, 169722927],[3022786, 3022786, 3022786, 3022786, 3022786, 3292875, 3292875, 2992896, 3292875, 3292875, 2998323, 3885533, 2609001, 2609001, 2609001, 2609001, 3885533, 3885533, 3885533, 3885533, 5469568, 3395109, 3506743, 2469329, 2242129]⟩,
⟨49416,89876297514,15033983218,0,0,0,0,[104208733, 104208733, 104208733, 104208733, 104208733, 119115948, 119115948, 130023911, 119115948, 119115948, 120073391, 101767890, 136645812, 136645812, 136645812, 136645812, 101767891, 101767890, 101767890, 101767890, 70227643, 115463910, 112196064, 155476405, 169722927],[3784410, 3784410, 3784410, 3784410, 3784410, 3292875, 3292875, 2992896, 3292875, 3292875, 3266073, 3885533, 2847507, 2847507, 2847507, 2847507, 3885533, 3885533, 3885533, 3885533, 5716101, 3395109, 3506743, 2479332, 2242129]⟩,
⟨48940,89876297514,15507716890,0,0,0,0,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 130023911, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767890, 101767890, 101767890, 101767890, 67379502, 115463910, 112196064, 154923983, 169722927],[4892087, 4892087, 4892087, 4892087, 4892087, 3458213, 3458213, 2992896, 3458213, 3458213, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5970460, 3395109, 3506743, 2488529, 2242129]⟩,
⟨54848,90577209619,17837422926,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 120359971, 120359971, 130023911, 120359971, 120359971, 119640685, 101767890, 136153385, 136153385, 136153385, 136153385, 101767890, 101767890, 101767890, 101767890, 70089513, 115463910, 112196064, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3258050, 3258050, 2992896, 3258050, 3258050, 3278186, 3885533, 2858318, 2858318, 2858318, 2858318, 3885533, 3885533, 3885533, 3885533, 5727095, 3395109, 3506743, 2479778, 2242129]⟩,
⟨50132,89876297514,15235841404,0,0,0,0,[81630358, 81630358, 81630358, 81630358, 81630358, 113592063, 113592063, 152090592, 113592063, 113592063, 111151309, 101767890, 126492312, 126492312, 126492312, 126492312, 101767891, 101767891, 101767891, 101767891, 67379502, 115463910, 115761082, 154923983, 170199453],[4892087, 4892087, 4892087, 4892087, 4892087, 3458213, 3458213, 2535705, 3458213, 3458213, 3543062, 3885533, 3086383, 3086383, 3086383, 3086383, 3885533, 3885533, 3885533, 3885533, 5970460, 3395109, 3386790, 2488529, 2234195]⟩,
⟨45067,89876297514,14646932911,0,0,0,0,[92579285, 92579285, 92579285, 92579285, 92579285, 118515798, 118515798, 130023911, 118515798, 118515798, 115477893, 101767890, 131416047, 131416047, 131416047, 131416047, 101767890, 101767890, 101767890, 101767890, 68760651, 115463910, 112196064, 155191869, 169722927],[4291333, 4291333, 4291333, 4291333, 4291333, 3309675, 3309675, 2992896, 3309675, 3309675, 3394718, 3885533, 2962330, 2962330, 2962330, 2962330, 3885533, 3885533, 3885533, 3885533, 5845119, 3395109, 3506743, 2484069, 2242129]⟩]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 103875116421711823 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 ![5000000000000,1490000000000,0,0] 103875116421711823 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 103875116421711823 ≤ 106221370953137188 := by decide +kernel
end p_27_27_3_0_0_v

namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1257189299768,31836238789,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![643853043082,3993746820,11529055238,0],
![0,78358121410,0,488118087],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1727856034325,426450066990,0,527988828],
![6101699898751,0,75037468764,1006588801],
![0,0,0,127893948],
![42442277363392,642050360560,53087202272,0],
![17341332898281,215824553544,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1129254625477,113073699666,19635909423,497910170]
  | some i => match i.val with
    | 1 => ![440573235201,123586488507,18301321231,407624245]
    | 3 => ![440573235201,123586488507,18301321231,407624245]
    | 4 => ![440573235201,123586488507,18301321231,407624245]
    | 5 => ![1072010452518,91845292084,18271306542,535354115]
    | 7 => ![1138753704709,93058934089,19677200285,495998320]
    | 9 => ![1001774449682,91859914819,18333323322,563974382]
    | 10 => ![1173270786821,92812647779,20361020538,477614356]
    | 12 => ![1001774449682,91845292084,21324506088,563974382]
    | 13 => ![1376391189887,91845292084,18271306542,535354115]
    | 15 => ![1108946409541,91845292084,18271306542,535354115]
    | 16 => ![1081203546051,92109845148,18577836391,526775384]
    | 17 => ![1198202731498,91845292084,18271306542,535354115]
    | 18 => ![1214622308805,93203214735,22121697800,460156059]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199363, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 3110827, 4167924, 2708940, 2708940, 2708940, 2708940, 4167924, 4167924, 4167924, 4167924, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 3110827, 4167924, 2708940, 2708940, 2708940, 2708940, 4167924, 4167924, 4167924, 4167924, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 107219764, 107219764, 133332273, 107219764, 107219764, 125619131, 95086446, 142956970, 142956970, 142956970, 142956970, 95086446, 95086446, 95086446, 95086446, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3679736, 3679736, 2920258, 3679736, 3679736, 3110827, 4167924, 2708940, 2708940, 2708940, 2708940, 4167924, 4167924, 4167924, 4167924, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422441, 133332273, 123422441, 123422441, 145006297, 107168382, 165019935, 165019935, 165019935, 165019935, 107168382, 107168382, 107168382, 107168382, 73191624, 127199362, 123599381, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3172320, 3172320, 2920258, 3172320, 3172320, 2663945, 3681522, 2320433, 2320433, 2320433, 2320433, 3681522, 3681522, 3681522, 3681522, 5480198, 3066591, 3167367, 2390812, 2169861]⟩,
⟨49888,93035825300,14541426198,0,0,0,0,[109469221, 109469221, 109469221, 109469221, 109469221, 132921592, 132921592, 143594128, 132921592, 132921592, 148261592, 112225484, 168724523, 168724523, 168724523, 168724523, 112225484, 112225484, 112225484, 112225484, 74230791, 128905521, 125257251, 160994494, 176590023],[3601537, 3601537, 3601537, 3601537, 3601537, 2929275, 2929275, 2694951, 2929275, 2929275, 2599457, 3505720, 2258753, 2258753, 2258753, 2258753, 3505720, 3505720, 3505720, 3505720, 5397491, 3018829, 3120957, 2387456, 2155849]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96301306, 96301306, 96301306, 96301306, 96301306, 123841372, 123841372, 133784840, 123841372, 123841372, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127219919, 123672496, 160580834, 175498601],[4116578, 4116578, 4116578, 4116578, 4116578, 3160593, 3160593, 2910322, 3160593, 3160593, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5567234, 3066015, 3165320, 2394344, 2169029]⟩,
⟨58946,92789598085,20355088709,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 134479718, 134479718, 148387707, 134479718, 134479718, 149945107, 113499808, 170640395, 170640395, 170640395, 170640395, 113499808, 113499808, 113499808, 113499808, 74768209, 128559287, 126031685, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 2895065, 2895065, 2597357, 2895065, 2895065, 2571427, 3461420, 2227695, 2227695, 2227695, 2227695, 3461420, 3461420, 3461420, 3461420, 5354786, 3028521, 3099278, 2385721, 2154807]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96301307, 96301307, 96301307, 96301307, 96301307, 123422442, 123422442, 155615372, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72098070, 127199362, 127199363, 160580834, 176247657],[4116578, 4116578, 4116578, 4116578, 4116578, 3172320, 3172320, 2477018, 3172320, 3172320, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5567234, 3066591, 3066590, 2394344, 2159983]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 159852009, 107168383, 170456466, 181914640, 181914640, 181914640, 107168383, 107168383, 107168383, 107168383, 77930729, 127199363, 123599381, 161712130, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2406479, 3681522, 2229916, 2091551, 2091551, 2091551, 3681522, 3681522, 3681522, 3681522, 5136064, 3066590, 3167367, 2375508, 2169861]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 146807789, 107168383, 167070068, 167070068, 167070068, 167070068, 107168383, 107168383, 107168383, 107168383, 73766703, 127199362, 123599381, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3172320, 3172320, 2920258, 3172320, 3172320, 2624392, 3681522, 2286299, 2286299, 2286299, 2286299, 3681522, 3681522, 3681522, 3681522, 5434427, 3066591, 3167367, 2388955, 2169861]⟩,
⟨48940,92086964086,15047873888,0,0,0,0,[103936882, 103936882, 103936882, 103936882, 103936882, 125493093, 125493093, 135569180, 125493093, 125493093, 145454668, 108270744, 165530190, 165530190, 165530190, 165530190, 108270744, 108270744, 108270744, 108270744, 73334754, 127571276, 123960768, 160820700, 175770217],[3793860, 3793860, 3793860, 3793860, 3793860, 3114355, 3114355, 2871145, 3114355, 3114355, 2654101, 3643200, 2311938, 2311938, 2311938, 2311938, 3643200, 3643200, 3643200, 3643200, 5468806, 3056179, 3157251, 2390350, 2165749]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 151161141, 107168382, 170456466, 172024265, 172024265, 170456466, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2551180, 3681522, 2229916, 2210984, 2210984, 2229916, 3681522, 3681522, 3681522, 3681522, 5327939, 3066591, 3167367, 2384467, 2169861]⟩,
⟨50132,93180071327,14515260549,0,0,0,0,[116762535, 116762535, 116762535, 116762535, 116762535, 137198424, 137198424, 161432899, 137198424, 137198424, 151961975, 115026461, 172935630, 172935630, 172935630, 172935630, 115026461, 115026461, 115026461, 115026461, 75412042, 129108353, 128139222, 161223608, 176779649],[3358756, 3358756, 3358756, 3358756, 3358756, 2835374, 2835374, 2380157, 2835374, 2835374, 2537846, 3408349, 2199978, 2199978, 2199978, 2199978, 3408349, 3408349, 3408349, 3408349, 5310258, 3013151, 3040280, 2383642, 2153559]⟩,
⟨57995,113045788486,19630110666,0,0,0,0,[108556055, 108556055, 108556055, 108556055, 108556055, 132460061, 132460061, 143095541, 132460061, 132460061, 147798282, 111874785, 168197268, 168197268, 168197268, 168197268, 111874785, 111874785, 111874785, 111874785, 74082892, 128822624, 125176701, 160965808, 176566281],[3633282, 3633282, 3633282, 3633282, 3633282, 2939408, 2939408, 2705898, 2939408, 2939408, 2607171, 3517912, 2267531, 2267531, 2267531, 2267531, 3517912, 3517912, 3517912, 3517912, 5409262, 3021149, 3123212, 2387934, 2156136]⟩]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 113671147509404887 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 ![5000000000000,1490000000000,0,0] 113671147509404887 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 113671147509404887 ≤ 116117833780688086 := by decide +kernel
end p_27_2_0_0_0_v

namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1223166744394,31836238789,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![671650149455,3948557209,11529055238,490211836],
![0,78403311021,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1734081483326,222591466102,0,527005111],
![6101699898751,203858600889,75037468764,1135466464],
![0,0,0,0],
![42442277363392,857874914103,53087202272,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985705127,94561382606,18702228684,537138548]
  | some i => match i.val with
    | 1 => ![440573235201,123586488507,18301321231,407624245]
    | 3 => ![440573235201,123586488507,18301321231,407624245]
    | 4 => ![440573235201,123586488507,18301321231,407624245]
    | 5 => ![1072010452518,91845292084,18271306542,533260366]
    | 7 => ![1143865396147,93049065807,19665766190,494224344]
    | 9 => ![1007999871425,91859914819,18333323322,560509094]
    | 10 => ![1173270786821,93150688130,20286209287,477613974]
    | 12 => ![1007999931333,91845292084,21324506088,560509094]
    | 13 => ![1376391189887,91845292084,18271306542,533260366]
    | 15 => ![1108946409541,91845292084,18271306542,533260366]
    | 16 => ![1081203546051,92109845148,18577836391,524681636]
    | 17 => ![1198202731498,91845292084,18271306542,533260366]
    | 18 => ![1232548610085,92502265314,21924472669,453676634]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002779, 127199363, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 3119327, 4177638, 2716527, 2716527, 2716527, 2716527, 4177638, 4177638, 4177638, 4177638, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002778, 127199363, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 3119327, 4177638, 2716527, 2716527, 2716527, 2716527, 4177638, 4177638, 4177638, 4177638, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 125315494, 94856610, 142611425, 142611425, 142611425, 142611425, 94856610, 94856610, 94856610, 94856610, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 3119327, 4177638, 2716527, 2716527, 2716527, 2716527, 4177638, 4177638, 4177638, 4177638, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 144702660, 107168383, 164674390, 164674390, 164674390, 164674390, 107168382, 107168383, 107168383, 107168383, 73191624, 127199363, 123599381, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3172320, 3172320, 2920258, 3172320, 3172320, 2670612, 3681522, 2326187, 2326187, 2326187, 2326187, 3681522, 3681522, 3681522, 3681522, 5480198, 3066590, 3167367, 2390812, 2169861]⟩,
⟨49888,93025959386,14543563630,0,0,0,0,[109960608, 109960608, 109960608, 109960608, 109960608, 131382611, 131382611, 143510688, 131382611, 131382611, 148207268, 112184364, 168662701, 168662701, 168662701, 168662701, 112184364, 112184364, 112184364, 112184364, 74310378, 128891648, 125243771, 161009931, 176602799],[3584455, 3584455, 3584455, 3584455, 3584455, 2963065, 2963065, 2696783, 2963065, 2963065, 2600362, 3507150, 2259782, 2259782, 2259782, 2259782, 3507150, 3507150, 3507150, 3507150, 5391156, 3019217, 3121335, 2387199, 2155695]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841373, 133784840, 123841372, 123841372, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72194998, 127219919, 123672496, 160599634, 175498601],[4091284, 4091284, 4091284, 4091284, 4091284, 3160593, 3160593, 2910322, 3160593, 3160593, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5559519, 3066015, 3165320, 2394031, 2169029]⟩,
⟨58946,93127557326,20280295408,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 147841771, 133014760, 133014760, 149641470, 113269972, 170294850, 170294850, 170294850, 170294850, 113269972, 113269972, 113269972, 113269972, 74768209, 129034510, 125943486, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 2927229, 2927229, 2606447, 2927229, 2927229, 2576482, 3469410, 2232607, 2232607, 2232607, 2232607, 3469410, 3469410, 3469410, 3469410, 5354786, 3015218, 3101747, 2385721, 2154807]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123422442, 123422442, 155615372, 123422442, 123422442, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72194998, 127199363, 127199363, 160599634, 176263217],[4091284, 4091284, 4091284, 4091284, 4091284, 3172320, 3172320, 2477018, 3172320, 3172320, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5559519, 3066590, 3066590, 2394031, 2159795]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 159548372, 107168383, 181569095, 181569095, 181569095, 181569095, 107168382, 107168383, 107168383, 107168383, 77930729, 127199363, 123599381, 161712130, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2411534, 3681522, 2095723, 2095723, 2095723, 2095723, 3681522, 3681522, 3681522, 3681522, 5136064, 3066590, 3167367, 2375508, 2169861]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 146504152, 107168382, 166724523, 166724523, 166724523, 166724523, 107168382, 107168382, 107168382, 107168382, 73766703, 127199362, 123599381, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3172320, 3172320, 2920258, 3172320, 3172320, 2631059, 3681522, 2292052, 2292052, 2292052, 2292052, 3681522, 3681522, 3681522, 3681522, 5434427, 3066591, 3167367, 2388955, 2169861]⟩,
⟨48940,92086964086,15047873888,0,0,0,0,[103936882, 103936882, 103936882, 103936882, 103936882, 125493093, 125493093, 135569180, 125493093, 125493093, 145151030, 108270744, 165184645, 165184645, 165184645, 165184645, 108270744, 108270744, 108270744, 108270744, 73334754, 127571276, 123960768, 160820700, 175770217],[3793860, 3793860, 3793860, 3793860, 3793860, 3114355, 3114355, 2871145, 3114355, 3114355, 2660768, 3643200, 2317691, 2317691, 2317691, 2317691, 3643200, 3643200, 3643200, 3643200, 5468806, 3056179, 3157251, 2390350, 2165749]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 150857503, 107168382, 170456466, 171678720, 171678720, 171678720, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2556236, 3681522, 2229916, 2215157, 2215157, 2215157, 3681522, 3681522, 3681522, 3681522, 5327939, 3066591, 3167367, 2384467, 2169861]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 132319170, 132319170, 159993644, 132319170, 132319170, 152532661, 115458438, 170456466, 173585082, 173585082, 173585082, 115458438, 115458438, 115458438, 115458438, 75691147, 128122946, 127906701, 161277743, 176824454],[3310515, 3310515, 3310515, 3310515, 3310515, 2942502, 2942502, 2404120, 2942502, 2942502, 2528345, 3395262, 2229916, 2192136, 2192136, 2192136, 3395262, 3395262, 3395262, 3395262, 5290955, 3040736, 3046789, 2382740, 2153018]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 143628426, 108632071, 163451892, 163451892, 163451892, 163451892, 108632071, 108632071, 108632071, 108632071, 72848703, 127693180, 124079222, 160726426, 175881827],[3920697, 3920697, 3920697, 3920697, 3920697, 3095356, 3095356, 2855047, 3095356, 3095356, 2694198, 3630640, 2346541, 2346541, 2346541, 2346541, 3630640, 3630640, 3630640, 3630640, 5507491, 3052767, 3153935, 2391920, 2164401]⟩]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 111251766365947400 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 ![5000000000000,1490000000000,0,0] 111251766365947400 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 111251766365947400 ≤ 113626621906389235 := by decide +kernel
end p_27_3_0_0_0_v

namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879460,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,31836238789,103309200,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![769733179914,82351868230,11529055238,494383811],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,426450066990,75037468764,1554733861],
![6101699898751,0,0,0],
![0,0,0,107737714],
![42442277363392,641843866965,53087202272,0],
![17341332898281,216031047138,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1064454843586,91845292084,18167997343,529088391]
  | some i => match i.val with
    | 1 => ![440573235201,124044252778,18198012032,407624245]
    | 3 => ![440573235201,124044252778,18198012032,407624245]
    | 4 => ![440573235201,124044252778,18198012032,407624245]
    | 5 => ![1106994342456,91845292084,18167997343,529088391]
    | 7 => ![1211981675204,92776061034,20046128812,476515889]
    | 9 => ![1127084573155,91859914819,18230014123,527352967]
    | 10 => ![1173270786820,94291073009,20033832256,477614312]
    | 12 => ![1029001770564,91845292084,20033102951,548818956]
    | 13 => ![1376514704902,91845292084,18167997343,529088391]
    | 15 => ![1108946409540,91845292084,18167997343,529088391]
    | 16 => ![1117059988452,91845292084,18167997343,529088391]
    | 17 => ![1198202731497,91845292084,18167997343,529088391]
    | 18 => ![1232548610084,92502265314,21855784593,456463829]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,124013709297,18192569845,135946600,2862858,100334165,3946129,[64841801, 64841801, 64841801, 64841801, 64841801, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199363, 123599381, 159592557, 175429710],[6209302, 6209302, 6209302, 6209302, 6209302, 4014288, 4014288, 2920258, 4014288, 4014288, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,124013709297,18192569845,135946601,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 127199362, 123599381, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2920258, 4014288, 4014288, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,124013709297,18192569845,135946601,2862858,100334165,3946129,[64841801, 64841801, 64841801, 64841801, 64841801, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 127199362, 123599381, 159592557, 175429710],[6209302, 6209302, 6209302, 6209302, 6209302, 4014288, 4014288, 2920258, 4014288, 4014288, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133332273, 122726252, 122726252, 145384611, 107168382, 165450463, 165450463, 165450463, 165450463, 107168383, 107168383, 107168383, 107168383, 73736308, 127199363, 123599381, 160898585, 175429710],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2920258, 3191809, 3191809, 2655639, 3681522, 2313265, 2313265, 2313265, 2313265, 3681522, 3681522, 3681522, 3681522, 5436847, 3066590, 3167367, 2389053, 2169861]⟩,
⟨49888,92753020118,14602695414,0,0,0,0,[116508670, 116508670, 116508670, 116508670, 116508670, 128553593, 128553593, 147040293, 128553593, 128553593, 150505210, 113923774, 170456466, 171277804, 171277804, 171277804, 113923774, 113923774, 113923774, 113923774, 75370925, 128507853, 125814002, 161215633, 176773049],[3365862, 3365862, 3365862, 3365862, 3365862, 3028681, 3028681, 2619792, 3028681, 3028681, 2562101, 3446682, 2229916, 2219998, 2219998, 2219998, 3446682, 3446682, 3446682, 3446682, 5313102, 3029961, 3105372, 2383774, 2153639]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841372, 133784840, 123841373, 123841373, 146364489, 107391411, 166565583, 166565583, 166565583, 166565583, 107391411, 107391411, 107391411, 107391411, 74049108, 127219919, 123672496, 160959255, 175498601],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2910322, 3160593, 3160593, 2634125, 3673769, 2294699, 2294699, 2294699, 2294699, 3673769, 3673769, 3673769, 3673769, 5411951, 3066015, 3165320, 2388043, 2169029]⟩,
⟨58946,94267668578,20027978933,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 146753946, 126404937, 126404937, 148617144, 112494617, 169129148, 169129148, 169129148, 169129148, 112494617, 112494617, 112494617, 112494617, 74768209, 129430879, 125767740, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2625574, 3088829, 3088829, 2593537, 3496364, 2252016, 2252016, 2252016, 2252016, 3496364, 3496364, 3496364, 3496364, 5354786, 3005916, 3106667, 2385721, 2154807]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[98918669, 98918669, 98918669, 98918669, 98918669, 118397252, 118397252, 146945236, 118397252, 118397252, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72521987, 127199363, 125798645, 160663056, 176315709],[4005955, 4005955, 4005955, 4005955, 4005955, 3312994, 3312994, 2621374, 3312994, 3312994, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5533494, 3066590, 3105802, 2392975, 2159162]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422442, 123422442, 133332273, 123422442, 123422442, 158530072, 107168383, 170456466, 170456466, 180410249, 180410249, 107168383, 107168383, 107168383, 107168383, 77932652, 127199363, 123599381, 161712503, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2428489, 3681522, 2229916, 2229916, 2109717, 2109717, 3681522, 3681522, 3681522, 3681522, 5135931, 3066590, 3167367, 2375502, 2169861]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133332273, 122834610, 122834610, 145479827, 107168382, 165558821, 165558821, 165558821, 165558821, 107168382, 107168382, 107168383, 107168383, 73766703, 127199363, 123599381, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3188776, 3188776, 2920258, 3188776, 3188776, 2653549, 3681522, 2311461, 2311461, 2311461, 2311461, 3681522, 3681522, 3681522, 3681522, 5434427, 3066590, 3167367, 2388955, 2169861]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[107383788, 107383788, 107383788, 107383788, 107383788, 123284951, 123284951, 133332273, 123284951, 123284951, 145875550, 107168383, 166009162, 166009162, 166009162, 166009162, 107168383, 107168383, 107168383, 107168383, 73893027, 127199363, 123599381, 160928982, 175429710],[3674034, 3674034, 3674034, 3674034, 3674034, 3176169, 3176169, 2920258, 3176169, 3176169, 2644860, 3681522, 2303963, 2303963, 2303963, 2303963, 3681522, 3681522, 3681522, 3681522, 5424373, 3066590, 3167367, 2388547, 2169861]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 149833178, 107168382, 170456466, 170456466, 170513018, 170513018, 107168382, 107168382, 107168382, 107168382, 75156396, 127199362, 123599381, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2573291, 3681522, 2229916, 2229916, 2229233, 2229233, 3681522, 3681522, 3681522, 3681522, 5327939, 3066591, 3167367, 2384467, 2169861]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 129695169, 129695169, 160246289, 129695169, 129695169, 151508336, 114683083, 172419380, 170456466, 170456466, 172419380, 114683083, 114683083, 114683083, 114683083, 75691147, 128122946, 127947518, 161277743, 176824454],[3310515, 3310515, 3310515, 3310515, 3310515, 3000114, 3000114, 2399914, 3000114, 3000114, 2545399, 3420286, 2206213, 2229916, 2229916, 2206213, 3420286, 3420286, 3420286, 3420286, 5290955, 3040736, 3045647, 2382740, 2153018]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[102326819, 102326819, 102326819, 102326819, 102326819, 120365094, 120365094, 133332273, 120365094, 120365094, 143309813, 107168382, 163089305, 163089305, 163089305, 163089305, 107168382, 107168382, 107168382, 107168382, 73073983, 127199362, 123599381, 160770121, 175429710],[3861909, 3861909, 3861909, 3861909, 3861909, 3257907, 3257907, 2920258, 3257907, 3257907, 2701193, 3681522, 2352578, 2352578, 2352578, 2352578, 3681522, 3681522, 3681522, 3681522, 5489561, 3066591, 3167367, 2391192, 2169861]⟩]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 110504888343737408 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 ![5000000000000,1490000000000,0,0] 110504888343737408 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 110504888343737408 ≤ 112851142875162773 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![128954230426,2387975508,1193404937,1455109],
![0,61888236879,8788552044,610492921],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,253769681337,70151725531,448815568],
![5634206682068,185232606065,0,1192281270],
![43076230816130,0,0,143425502],
![0,863387644523,35408525802,0],
![17341332898281,0,24066116801,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322497112,111502783733,19932413319,462165166]
  | some i => match i.val with
    | 1 => ![440573028004,123953488137,18346722392,406453817]
    | 3 => ![437032656513,124262124484,18346722392,409963737]
    | 4 => ![437032656513,124262124484,18346722392,409963737]
    | 5 => ![1397962934264,100536561657,18316707703,482264553]
    | 7 => ![1410503185403,100536561657,18316707703,477487724]
    | 9 => ![1293878518678,100540479380,18333322989,522375996]
    | 10 => ![1529883263527,100717763973,19085207698,446731189]
    | 12 => ![1360314848726,101887739752,21643236208,496605455]
    | 13 => ![1820891265169,100536561657,18316707703,468239086]
    | 15 => ![1461524159118,100536561657,18316707703,468239086]
    | 16 => ![1658425308075,101703822376,19116775573,445847361]
    | 17 => ![1577940539125,100536561657,18316707703,468239086]
    | 18 => ![1731807185494,103995737161,22770769263,384499585]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 97030180, 88838871, 110422198, 110422198, 110422198, 110422198, 88838871, 88838871, 88838871, 88838871, 64466172, 119449474, 116068829, 159603249, 175429710],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 4085772, 4480218, 3568409, 3568409, 3568409, 3568409, 4480218, 4480218, 4480218, 4480218, 6247857, 3283538, 3378175, 2410620, 2169861]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767890, 101767890, 101767890, 101767890, 72355659, 119449474, 116068829, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 3219284, 3885533, 2805745, 2805745, 2805745, 2805745, 3885533, 3885533, 3885533, 3885533, 5546732, 3283538, 3378175, 2385142, 2169861]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 122356402, 101767890, 139243922, 139243922, 139243922, 139243922, 101767890, 101767890, 101767890, 101767890, 72550905, 119449474, 116068829, 161171355, 175429710],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 3202163, 3885533, 2790463, 2790463, 2790463, 2790463, 3885533, 3885533, 3885533, 3885533, 5531193, 3283538, 3378175, 2384512, 2169861]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841372, 116668210, 101827644, 132770651, 132770651, 132770651, 132770651, 101827644, 101827644, 101827644, 101827644, 70735099, 119454982, 116088418, 160819163, 175448167],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 3361396, 3883007, 2932589, 2932589, 2932589, 2932589, 3883007, 3883007, 3883007, 3883007, 5675712, 3283384, 3377627, 2390376, 2169638]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 119704212, 116974861, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3780632, 2644979, 2644979, 2644979, 2644979, 3780632, 3780632, 3780632, 3780632, 5383258, 3276407, 3352812, 2378509, 2159552]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 129300569, 129300569, 157941318, 129300569, 129300569, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 121348983, 119991056, 161019792, 176610961],[3624836, 3624836, 3624836, 3624836, 3624836, 3008778, 3008778, 2438291, 3008778, 3008778, 3270688, 3590531, 2851626, 2851626, 2851626, 2851626, 3590531, 3590531, 3590531, 3590531, 5593386, 3230364, 3268378, 2387035, 2155596]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142372483, 101767890, 162022605, 162022605, 162022605, 162022605, 101767890, 101767890, 101767890, 101767890, 78940515, 119449474, 116068829, 162410676, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2721773, 3885533, 2370339, 2370339, 2370339, 2370339, 3885533, 3885533, 3885533, 3885533, 5066226, 3283538, 3378175, 2363877, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 119449474, 116068829, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3283538, 3378175, 2381946, 2169861]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 134448442, 104645140, 153004894, 153004894, 153004894, 153004894, 104645140, 104645140, 104645140, 104645140, 76410972, 120420197, 117012078, 161920049, 176318461],[2935411, 2935411, 2935411, 2935411, 2935411, 3012441, 3012441, 2784795, 3012441, 3012441, 2895752, 3769239, 2520482, 2520482, 2520482, 2520482, 3769239, 3769239, 3769239, 3769239, 5241172, 3256364, 3351770, 2372046, 2159128]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767891, 101767891, 101767891, 75157854, 119449474, 116068829, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3283538, 3378175, 2376093, 2169861]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 166169509, 149920347, 149920347, 138027543, 117786995, 157077980, 157077980, 157077980, 157077980, 117786995, 117786995, 117786995, 117786995, 77553507, 124312441, 121320375, 162141653, 177539469],[2806548, 2806548, 2806548, 2806548, 2806548, 2571839, 2571839, 2301293, 2571839, 2571839, 2817170, 3330077, 2452666, 2452666, 2452666, 2452666, 3330077, 3330077, 3330077, 3330077, 5162153, 3147406, 3231165, 2368356, 2144384]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 124444852, 107482316, 141620619, 141620619, 141620619, 141620619, 107482316, 107482316, 107482316, 107482316, 73217589, 121377400, 117942190, 161300664, 176843424],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 3143699, 3670609, 2738281, 2738281, 2738281, 2738281, 3670609, 3670609, 3670609, 3670609, 5478131, 3229569, 3325733, 2382359, 2152789]⟩]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 114051076663841867 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 ![5000000000000,1490000000000,0,0] 114051076663841867 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 114051076663841867 ≤ 116497762935125066 := by decide +kernel
end p_27_8_0_0_0_v

namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41312798189,331529165,685815684],
![0,0,7902288527,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2019441880940,301467636959,0,469313597],
![4904546064763,158985715053,70147549359,1213202410],
![44066497107542,0,2757731751,0],
![0,648472983135,58469226313,0],
![17341332898281,216427010976,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322497111,111502783733,19932413319,462168348]
  | some i => match i.val with
    | 1 => ![440573028003,123385315426,18346722392,406453817]
    | 3 => ![437032656512,123385315426,18346722392,409963737]
    | 4 => ![437032656512,123385315426,18346722392,409963737]
    | 5 => ![1397962934263,100536561657,18316707702,482264553]
    | 7 => ![1410503185402,100536561657,18316707702,477487724]
    | 9 => ![1293878518677,100540479380,18333322988,522376772]
    | 10 => ![1529883263526,100717763973,19085207697,460548800]
    | 12 => ![1371967644725,101401102259,19406307543,492166686]
    | 13 => ![1820891265168,100536561657,18316707702,468239461]
    | 15 => ![1461524159117,100536561657,18316707702,468239461]
    | 16 => ![1658425308074,101703822376,19116775572,445847736]
    | 17 => ![1577940539124,100536561657,18316707702,468239461]
    | 18 => ![1731807185493,103995737161,22499880257,384499541]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 90740626, 95481128, 103264565, 103264565, 103264565, 103264565, 95481128, 95481128, 95481128, 95481128, 60408626, 107387053, 117254177, 159603249, 175429710],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 4384183, 4151242, 3822276, 3822276, 3822276, 3822276, 4151242, 4151242, 4151242, 4151242, 6681394, 3673921, 3344993, 2410620, 2169861]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481128, 103068045, 103068045, 103068045, 103068045, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117254177, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4392903, 4151242, 3830582, 3830582, 3830582, 3830582, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3344993, 2410798, 2169861]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353500, 107343770, 117254177, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4392903, 4151242, 3830582, 3830582, 3830582, 3830582, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3344993, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729132, 123729132, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481128, 95481129, 95481129, 95481129, 68298113, 113581567, 117254177, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 3395352, 4151242, 2962897, 2962897, 2962897, 2962897, 4151242, 4151242, 4151242, 4151242, 5887095, 3458578, 3344993, 2385142, 2169861]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481129, 132086289, 132086289, 132086289, 132086289, 95481129, 95481129, 95481129, 95481129, 68493359, 113734866, 117254177, 161171355, 175429710],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 3378231, 4151242, 2947615, 2947615, 2947615, 2947615, 4151242, 4151242, 4151242, 4151242, 5869376, 3453249, 3344993, 2384512, 2169861]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 112309167, 117273766, 160819163, 175448167],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 3569922, 4150644, 3110998, 3110998, 3110998, 3110998, 4150644, 4150644, 4150644, 4150644, 6034162, 3502811, 3344444, 2390376, 2169638]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 115194255, 117578126, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3215235, 4123580, 2802130, 2802130, 2802130, 2802130, 4123580, 4123580, 4123580, 4123580, 5706197, 3402658, 3335924, 2378509, 2159552]⟩,
⟨51784,101375991830,13266272372,0,0,0,0,[109731026, 109731026, 109731026, 109731026, 109731026, 129947364, 129947364, 141614962, 129947364, 129947364, 114187332, 98603814, 129947364, 129947364, 129947364, 129947364, 98603814, 98603814, 98603814, 98603814, 67893373, 113263781, 118538774, 161054982, 176640086],[3592436, 3592436, 3592436, 3592436, 3592436, 2994577, 2994577, 2738405, 2994577, 2994577, 3437520, 4019262, 2994577, 2994577, 2994577, 2994577, 4019262, 4019262, 4019262, 4019262, 5923826, 3469626, 3309032, 2386449, 2155245]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481129, 95481129, 95481129, 95481129, 74882969, 117323388, 117254177, 162410676, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2859865, 4151242, 2489512, 2489512, 2489512, 2489512, 4151242, 4151242, 4151242, 4151242, 5346850, 3343055, 3344993, 2363877, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 118555323, 95481128, 134918222, 134918222, 134918222, 134918222, 95481128, 95481129, 95481129, 95481129, 69287740, 114358583, 117254177, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3308569, 4151242, 2885437, 2885437, 2885437, 2885437, 4151242, 4151242, 4151242, 4151242, 5797286, 3431567, 3344993, 2381946, 2169861]⟩,
⟨48940,101678639312,13052699771,0,0,0,0,[132642141, 132642141, 132642141, 132642141, 132642141, 129133696, 129133696, 139502095, 129133696, 129133696, 128158887, 98358378, 145847261, 145847261, 145847261, 145847261, 98358378, 98358378, 98358378, 98358378, 72353426, 116765639, 118197426, 161920049, 176318461],[2935411, 2935411, 2935411, 2935411, 2935411, 3012441, 3012441, 2784795, 3012441, 3012441, 3039730, 4029636, 2645481, 2645481, 2645481, 2645481, 4029636, 4029636, 4029636, 4029636, 5546910, 3358669, 3318588, 2372046, 2159128]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481129, 95481129, 95481129, 71100308, 115781740, 117254177, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3149620, 4151242, 2743565, 2743565, 2743565, 2743565, 4151242, 4151242, 4151242, 4151242, 5646645, 3386212, 3344993, 2376093, 2169861]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 164192689, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 117662712, 122186355, 162141653, 177539469],[2806548, 2806548, 2806548, 2806548, 2806548, 2571839, 2571839, 2334207, 2571839, 2571839, 2955262, 3697607, 2571839, 2571839, 2571839, 2571839, 3697607, 3697607, 3697607, 3697607, 5455976, 3333556, 3206923, 2368356, 2144384]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 114258320, 119127538, 161300664, 176843424],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 3319767, 3909722, 2895432, 2895432, 2895432, 2895432, 3909722, 3909722, 3909722, 3909722, 5808874, 3435052, 3292551, 2382359, 2152789]⟩]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 111809903460728115 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 ![5000000000000,1490000000000,0,0] 111809903460728115 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 111809903460728115 ≤ 114256589732011314 := by decide +kernel
end p_27_8_8_0_0_v

namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23209097348,488458557,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![285047531125,64222789266,9981956980,611948028],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,251605315736,70151725531,448561965],
![5634206682068,187396971667,0,1335960376],
![43076230816130,0,0,0],
![0,646175162902,35409979429,0],
![17341332898281,217212481622,24064663173,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460038998665,100568399597,18189850609,460105002]
  | some i => match i.val with
    | 1 => ![440573235202,126426490086,17858263835,406453841]
    | 3 => ![440573235202,126426490086,17858263835,406453841]
    | 4 => ![440573235202,126426490086,17858263835,406453841]
    | 5 => ![1397962934264,100536561657,17828249146,482264553]
    | 7 => ![1471401717903,100994195538,18358496174,456618850]
    | 9 => ![1418053164963,100536561657,17844864432,474611815]
    | 10 => ![1529883263527,100664340852,18623372990,446731190]
    | 12 => ![1359514256630,101880089911,21277253150,496910353]
    | 13 => ![1821475064027,100536561657,17828249146,468239087]
    | 15 => ![1461524159118,100536561657,17828249146,468239087]
    | 16 => ![1605325440865,101878946939,19383632448,429264318]
    | 17 => ![1577940539125,100536561657,17828249146,468239087]
    | 18 => ![1682336915478,105930135873,24077308682,415374441]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125518776331,17852903168,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,125518776331,17852903168,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449474, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,125518776331,17852903168,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 121744775, 101767890, 138547879, 138547879, 138547879, 138547879, 101767891, 101767891, 101767891, 101767891, 72355659, 119449474, 116068829, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 3219284, 3885533, 2805745, 2805745, 2805745, 2805745, 3885533, 3885533, 3885533, 3885533, 5546732, 3283538, 3378175, 2385142, 2169861]⟩,
⟨49888,100969182743,12822679081,0,0,0,0,[117683862, 117683862, 117683862, 117683862, 117683862, 126802494, 126802494, 137533076, 126802494, 126802494, 125326649, 103674796, 142624121, 142624121, 142624121, 142624121, 103674796, 103674796, 103674796, 103674796, 73499079, 120092824, 116693970, 161355261, 176018732],[3332964, 3332964, 3332964, 3332964, 3332964, 3077700, 3077700, 2828026, 3077700, 3077700, 3119015, 3804937, 2716248, 2716248, 2716248, 2716248, 3804937, 3804937, 3804937, 3804937, 5455728, 3265529, 3360675, 2381450, 2162748]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 122724653, 101767890, 139662999, 139662999, 139662999, 139662999, 101767891, 101767891, 101767891, 101767891, 72668460, 119449475, 116088418, 161194155, 175448167],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 3191854, 3885533, 2781262, 2781262, 2781262, 2781262, 3885533, 3885533, 3885533, 3885533, 5521836, 3283538, 3377627, 2384132, 2169638]⟩,
⟨58946,100639407204,18617858096,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 128179003, 104067721, 145870153, 145870153, 145870153, 145870153, 104067721, 104067721, 104067721, 104067721, 74409618, 119629109, 116974861, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3789312, 2644979, 2644979, 2644979, 2644979, 3789312, 3789312, 3789312, 3789312, 5383258, 3278510, 3352812, 2378509, 2159552]⟩,
⟨51784,101854864553,13159425667,0,0,0,0,[108734981, 108734981, 108734981, 108734981, 108734981, 120592134, 120592134, 158835084, 120592134, 120592134, 119869483, 109750074, 136413760, 136413760, 136413760, 136413760, 109750074, 109750074, 109750074, 109750074, 71757021, 121338229, 120135450, 161017374, 176608960],[3627062, 3627062, 3627062, 3627062, 3627062, 3251551, 3251551, 2423410, 3251551, 3251551, 3271781, 3591774, 2852602, 2852602, 2852602, 2852602, 3591774, 3591774, 3591774, 3591774, 5594378, 3230665, 3264335, 2387075, 2155620]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 142400968, 101767891, 162055021, 162055021, 162055021, 162055021, 101767891, 101767891, 101767891, 101767891, 78949608, 119449474, 116068829, 162412439, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2721147, 3885533, 2369799, 2369799, 2369799, 2369799, 3885533, 3885533, 3885533, 3885533, 5065597, 3283538, 3378175, 2363848, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767891, 101767891, 101767891, 101767891, 73345286, 119449474, 116068829, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3283538, 3378175, 2381946, 2169861]⟩,
⟨48940,101853721855,13016280673,0,0,0,0,[128395180, 128395180, 128395180, 128395180, 128395180, 134235954, 134235954, 145014023, 134235954, 134235954, 131858578, 107361450, 150057580, 150057580, 150057580, 150057580, 107361450, 107361450, 107361450, 107361450, 75584226, 121336622, 117902567, 161759694, 177157499],[3033115, 3033115, 3033115, 3033115, 3033115, 2900417, 2900417, 2663776, 2900417, 2900417, 2952614, 3674811, 2569554, 2569554, 2569554, 2569554, 3674811, 3674811, 3674811, 3674811, 5298350, 3230710, 3326842, 2374716, 2148996]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 119449474, 116068829, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3283538, 3378175, 2376093, 2169861]⟩,
⟨50132,105903938737,11740078056,0,0,0,0,[134554597, 134554597, 134554597, 134554597, 134554597, 138510477, 138510477, 179268537, 138510477, 138510477, 135614687, 123079284, 154332104, 154332104, 154332104, 154332104, 123079284, 123079284, 123079284, 123079284, 76783266, 127031851, 123436610, 161992258, 177415823],[2893421, 2893421, 2893421, 2893421, 2893421, 2806566, 2806566, 2123504, 2806566, 2806566, 2870146, 3181927, 2498384, 2498384, 2498384, 2498384, 3181927, 3181927, 3181927, 3181927, 5215423, 3071280, 3171924, 2370844, 2145877]⟩,
⟨51867,100543488969,17558034153,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 124772447, 102459934, 141993428, 141993428, 141993428, 141993428, 102459934, 102459934, 102459934, 102459934, 73322165, 119494233, 116495144, 161320947, 175831393],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 3134529, 3856283, 2730095, 2730095, 2730095, 2730095, 3856283, 3856283, 3856283, 3856283, 5469808, 3282285, 3366241, 2382021, 2165010]⟩]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 112069729237294663 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 ![5000000000000,1490000000000,0,0] 112069729237294663 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 112069729237294663 ≤ 114444584777736498 := by decide +kernel
end p_27_9_0_0_0_v

namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305371313288,64276212386,1197402805,611948028],
![0,0,8784554176,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324621,251552927891,70151725531,1641096838],
![5634206682068,187449359511,0,0],
![0,0,0,143425502],
![43076230816130,863387644523,35410014614,0],
![17341332898281,0,24064627988,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314605530547,100536561657,17816426148,514016853]
  | some i => match i.val with
    | 1 => ![440573235201,126478877931,17846440838,406453841]
    | 3 => ![440573235201,126478878923,17846440838,406453841]
    | 4 => ![440573235201,126478877931,17846440838,406453841]
    | 5 => ![1418286618277,100536561657,17816426148,474522881]
    | 7 => ![1486038412926,101001392608,18355012778,456810324]
    | 9 => ![1438377180115,100540479380,17833041435,467774271]
    | 10 => ![1529883263526,100717763973,18611549992,446731190]
    | 12 => ![1387799933268,100739926099,20926079191,486135869]
    | 13 => ![1821489303023,100536561657,17816426148,468239087]
    | 15 => ![1461524159117,100536561657,17816426148,468239087]
    | 16 => ![1614848349293,101802353165,19283061656,431212466]
    | 17 => ![1577940539124,100536561657,17816426148,468239087]
    | 18 => ![1682221287733,105934652097,24070718436,419060970]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411046, 119449475, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411047, 119449474, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 119449474, 116068829, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767891, 139675955, 139675955, 139675955, 139675955, 101767891, 101767891, 101767891, 101767891, 72672094, 119449474, 116068829, 161194860, 175429710],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 3191535, 3885533, 2780977, 2780977, 2780977, 2780977, 3885533, 3885533, 3885533, 3885533, 5521547, 3283538, 3378175, 2384120, 2169861]⟩,
⟨49888,100976378087,12821120223,0,0,0,0,[118854514, 118854514, 118854514, 118854514, 118854514, 126486829, 126486829, 137593930, 126486829, 126486829, 126040531, 103704786, 143436532, 143436532, 143436532, 143436532, 103704786, 103704786, 103704786, 103704786, 73726967, 120102942, 116703802, 161399462, 176027996],[3300194, 3300194, 3300194, 3300194, 3300194, 3086537, 3086537, 2826690, 3086537, 3086537, 3099030, 3803670, 2698411, 2698411, 2698411, 2698411, 3803670, 3803670, 3803670, 3803670, 5437590, 3265245, 3360400, 2380714, 2162636]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 119454982, 116088418, 161255531, 175448167],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 3164105, 3883007, 2756494, 2756494, 2756494, 2756494, 3883007, 3883007, 3883007, 3883007, 5496651, 3283384, 3377627, 2383110, 2169638]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 119704212, 116974861, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3780632, 2644979, 2644979, 2644979, 2644979, 3780632, 3780632, 3780632, 3780632, 5383258, 3276407, 3352812, 2378509, 2159552]⟩,
⟨51784,100714974314,13413759462,0,0,0,0,[110997308, 110997308, 110997308, 110997308, 110997308, 121034072, 121034072, 156358659, 121034072, 121034072, 121249085, 104421002, 137983774, 137983774, 137983774, 137983774, 104421002, 104421002, 104421002, 104421002, 72197423, 119735368, 119735368, 161102794, 176679657],[3548416, 3548416, 3548416, 3548416, 3548416, 3239180, 3239180, 2464642, 3239180, 3239180, 3233161, 3777031, 2818131, 2818131, 2818131, 2818131, 3777031, 3777031, 3777031, 3777031, 5559326, 3275535, 3275535, 2385653, 2154767]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729133, 123729133, 133663588, 123729133, 123729133, 142401658, 101767891, 162055806, 162055806, 162055806, 162055806, 101767891, 101767891, 101767891, 101767891, 78949828, 119449474, 116068829, 162412482, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2721132, 3885533, 2369786, 2369786, 2369786, 2369786, 3885533, 3885533, 3885533, 3885533, 5065582, 3283538, 3378175, 2363847, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767891, 101767890, 101767890, 101767890, 73345286, 119449474, 116068829, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3283538, 3378175, 2381946, 2169861]⟩,
⟨48940,101777146459,13032209199,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 121228945, 117797937, 161788452, 177058914],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 2942416, 3685906, 2560753, 2560753, 2560753, 2560753, 3685906, 3685906, 3685906, 3685906, 5288095, 3233724, 3329771, 2374237, 2150187]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 119449474, 116068829, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3283538, 3378175, 2376093, 2169861]⟩,
⟨50132,105908453877,11739093266,0,0,0,0,[134545359, 134545359, 134545359, 134545359, 134545359, 137375990, 137375990, 179306724, 137375990, 137375990, 135609054, 123091640, 154325693, 154325693, 154325693, 154325693, 123091640, 123091640, 123091640, 123091640, 76781468, 127038200, 123442779, 161991909, 177415534],[2893624, 2893624, 2893624, 2893624, 2893624, 2831475, 2831475, 2123043, 2831475, 2831475, 2870270, 3181581, 2498491, 2498491, 2498491, 2498491, 3181581, 3181581, 3181581, 3181581, 5215548, 3071102, 3171751, 2370850, 2145880]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767890, 101767890, 101767890, 101767890, 71057811, 119449474, 116068829, 160881756, 175429710],[3751926, 3751926, 3751926, 3751926, 3751926, 3352909, 3352909, 2912984, 3352909, 3352909, 3333097, 3885533, 2907330, 2907330, 2907330, 2907330, 3885533, 3885533, 3885533, 3885533, 5650028, 3283538, 3378175, 2389333, 2169861]⟩]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 111619302881102310 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 ![5000000000000,1490000000000,0,0] 111619302881102310 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 111619302881102310 ≤ 113965557412527675 := by decide +kernel
end p_27_9_1_0_0_v

namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23155674228,572337721,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41312798189,0,685815684],
![0,0,8233817692,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2175535181639,298931601801,73076954738,465837428],
![4904546064763,161754183385,0,1211873932],
![827243760907,0,0,0],
![43239253346635,864667560937,58297552683,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460038998664,100621822718,18105971446,464620735]
  | some i => match i.val with
    | 1 => ![440573235201,125921350584,17774384673,406453841]
    | 3 => ![440573235201,125921350584,17774384673,406453841]
    | 4 => ![440573235201,125921350584,17774384673,406453841]
    | 5 => ![1397962934263,100536561657,17744369982,486358126]
    | 7 => ![1468659883220,101083314532,18293509844,461601698]
    | 9 => ![1418053164962,100540479380,17760985269,479322774]
    | 10 => ![1529883263526,101043355252,18539493826,446731138]
    | 12 => ![1365414072245,101925195662,19564073692,497755957]
    | 13 => ![1821575399281,100536561657,17744369982,468239035]
    | 15 => ![1461524159117,100536561657,17744369982,468239035]
    | 16 => ![1685580399032,102172232018,18544437853,445847310]
    | 17 => ![1577940539124,100536561657,17744369982,468239035]
    | 18 => ![1750016754741,103283713734,21183996524,403167432]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353501, 107343771, 117456574, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3339327, 2410798, 2169861]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117456574, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3339327, 2410798, 2169861]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 82954716, 95481128, 94404051, 94404051, 94404051, 94404051, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117456574, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 4813335, 4151242, 4199186, 4199186, 4199186, 4199186, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3339327, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68298113, 113581567, 117456574, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5887095, 3458578, 3339327, 2385142, 2169861]⟩,
⟨49888,101058280354,12803376250,0,0,0,0,[117464562, 117464562, 117464562, 117464562, 117464562, 126650304, 126650304, 137670947, 126650304, 126650304, 111290140, 97455978, 126650304, 126650304, 126650304, 126650304, 97455978, 97455978, 97455978, 97455978, 69398843, 114445816, 118103989, 161346981, 176039719],[3339103, 3339103, 3339103, 3339103, 3339103, 3081961, 3081961, 2824999, 3081961, 3081961, 3538236, 4067775, 3081961, 3081961, 3081961, 3081961, 4067775, 4067775, 4067775, 4067775, 5787203, 3428534, 3321203, 2381588, 2162494]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 68610914, 113827166, 117476163, 161194155, 175448167],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4150644, 3160593, 3160593, 3160593, 3160593, 4150644, 4150644, 4150644, 4150644, 5858708, 3450040, 3338779, 2384132, 2169638]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 114276225, 97311647, 130048527, 130048527, 130048527, 130048527, 97311647, 97311647, 97311647, 97311647, 70352072, 115194255, 118362606, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3434430, 4073876, 2992356, 2992356, 2992356, 2992356, 4073876, 4073876, 4073876, 4073876, 5706197, 3402658, 3313964, 2378509, 2159552]⟩,
⟨51784,101899959481,13149364028,0,0,0,0,[109206864, 109206864, 109206864, 109206864, 109206864, 120919612, 120919612, 146945236, 120919612, 120919612, 106254466, 100496819, 120919612, 120919612, 120919612, 120919612, 100496819, 100496819, 100496819, 100496819, 67791336, 113183665, 119602311, 161035191, 176623706],[3610658, 3610658, 3610658, 3610658, 3610658, 3242384, 3242384, 2621374, 3242384, 3242384, 3713293, 3939254, 3242384, 3242384, 3242384, 3242384, 3939254, 3939254, 3939254, 3939254, 5933085, 3472411, 3279260, 2386779, 2155442]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 128503082, 95481128, 146238962, 146238962, 146238962, 146238962, 95481128, 95481128, 95481128, 95481128, 74893624, 117650147, 117456574, 162412742, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3030095, 4151242, 2636881, 2636881, 2636881, 2636881, 4151242, 4151242, 4151242, 4151242, 5346113, 3333908, 3339327, 2363843, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729132, 133663588, 123729133, 123729133, 110942100, 95481128, 126254228, 126254228, 126254228, 126254228, 95481128, 95481128, 95481128, 95481128, 69287740, 114358583, 117456574, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3550335, 4151242, 3093048, 3093048, 3093048, 3093048, 4151242, 4151242, 4151242, 4151242, 5797286, 3431567, 3339327, 2381946, 2169861]⟩,
⟨48940,102146936563,12955288784,0,0,0,0,[134814038, 134814038, 134814038, 134814038, 134814038, 129133696, 129133696, 139502095, 129133696, 129133696, 121870120, 98358378, 138690524, 138690524, 138690524, 138690524, 98358378, 98358378, 98358378, 98358378, 72776225, 117097603, 118399823, 162002054, 176318461],[2887725, 2887725, 2887725, 2887725, 2887725, 3012441, 3012441, 2784795, 3012441, 3012441, 3215776, 4029636, 2802613, 2802613, 2802613, 2802613, 4029636, 4029636, 4029636, 4029636, 5513259, 3349376, 3312922, 2370681, 2159128]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 116620146, 95481128, 132715954, 132715954, 132715954, 132715954, 95481128, 95481128, 95481128, 95481128, 71100308, 115781740, 117456574, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3362742, 4151242, 2933790, 2933790, 2933790, 2933790, 4151242, 4151242, 4151242, 4151242, 5646645, 3386212, 3339327, 2376093, 2169861]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 158766648, 142267070, 142267070, 125012902, 104942525, 142267070, 142267070, 142267070, 142267070, 104942525, 104942525, 104942525, 104942525, 73779475, 117885316, 121512139, 162196643, 177584982],[2774572, 2774572, 2774572, 2774572, 2774572, 2724087, 2724087, 2424550, 2724087, 2724087, 3127798, 3758901, 2724087, 2724087, 2724087, 2724087, 3758901, 3758901, 3758901, 3758901, 5433411, 3327325, 3225797, 2367441, 2143834]⟩,
⟨51867,100596899271,17547907592,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171801, 126171801, 110869670, 95789088, 126171801, 126171801, 126171801, 126171801, 95789088, 95789088, 95789088, 95789088, 69264619, 114340429, 117770008, 161320947, 175831393],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 3552853, 4138226, 3095356, 3095356, 3095356, 3095356, 4138226, 4138226, 4138226, 4138226, 5799384, 3432198, 3330553, 2382021, 2165010]⟩]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 109711312285281105 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 ![5000000000000,1490000000000,0,0] 109711312285281105 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 109711312285281105 ≤ 112086167825722940 := by decide +kernel
end p_27_9_8_0_0_v

namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737715962074,23155674228,572337721,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41312798189,8233817692,685815684],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,460685010942,0,465681459],
![4904546064763,0,73076031518,1212055740],
![827154724532,0,0,0],
![43239342383011,864668335179,34234062352,0],
![17341332898281,0,24064413553,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369678988904,100536561657,17744369981,496236672]
  | some i => match i.val with
    | 1 => ![440573235200,125921350584,17774384673,406453841]
    | 3 => ![440573235200,125921350584,17774384673,406453841]
    | 4 => ![440573235200,125921350584,17774384673,406453841]
    | 5 => ![1473360407774,100536561657,17744369981,472390618]
    | 7 => ![1533183399327,100878159007,18087458503,458636978]
    | 9 => ![1493450638473,100540479380,17760985268,468069879]
    | 10 => ![1584957053023,101043355252,18539493826,446730745]
    | 12 => ![1468691652916,100536561657,19564004632,473464320]
    | 13 => ![1821575399280,100536561657,17744369981,468239490]
    | 15 => ![1461524159116,100536561657,17744369981,475112547]
    | 16 => ![1641691838024,101765869276,18979045032,436304147]
    | 17 => ![1577940539123,100536561657,17744369981,468239490]
    | 18 => ![1750016754740,103283713734,21183996051,416766419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 90219103, 90219103, 121998984, 90219103, 90219103, 79277319, 95481128, 90219103, 90219103, 90219103, 90219103, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3339357, 2410798, 2169861]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3339357, 2410798, 2169861]⟩,
⟨66736,125890356708,17769044132,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481128, 90219102, 90219102, 90219102, 90219102, 95481128, 95481128, 95481128, 95481128, 60353500, 107343770, 117455485, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3675425, 3339357, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 69472026, 114503277, 117455485, 161361176, 175429710],[3328579, 3328579, 3328579, 3328579, 3328579, 3191809, 3191809, 2912984, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5780562, 3426537, 3339357, 2381351, 2169861]⟩,
⟨49888,100853174055,12847812147,0,0,0,0,[122625199, 122625199, 122625199, 122625199, 122625199, 126046743, 126046743, 136167285, 126046743, 126046743, 110759779, 96714964, 126046743, 126046743, 126046743, 126046743, 96714964, 96714964, 96714964, 96714964, 70403452, 115234596, 117859974, 161541834, 175810828],[3194638, 3194638, 3194638, 3194638, 3194638, 3098857, 3098857, 2858013, 3098857, 3098857, 3556673, 4099094, 3098857, 3098857, 3098857, 3098857, 4099094, 4099094, 4099094, 4099094, 5702108, 3401528, 3328034, 2378343, 2165258]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841373, 123841373, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 114748876, 117475074, 161421846, 175448167],[3283598, 3283598, 3283598, 3283598, 3283598, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4150644, 3160593, 3160593, 3160593, 3160593, 4150644, 4150644, 4150644, 4150644, 5752175, 3417999, 3338809, 2380341, 2169638]⟩,
⟨58946,101018330662,18533999059,0,0,0,0,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920450, 139271728, 128920450, 128920450, 113284962, 97311647, 128920450, 128920450, 128920450, 128920450, 97311647, 97311647, 97311647, 97311647, 71209550, 115867513, 118361517, 161698184, 176283394],[3078719, 3078719, 3078719, 3078719, 3078719, 3018411, 3018411, 2789852, 3018411, 3018411, 3468889, 4073876, 3018411, 3018411, 3018411, 3018411, 4073876, 4073876, 4073876, 4073876, 5637951, 3383811, 3313994, 2375740, 2159552]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[117467084, 117467084, 117467084, 117467084, 117467084, 122467106, 122467106, 146945236, 122467106, 122467106, 107614280, 95481128, 122467106, 122467106, 122467106, 122467106, 95481128, 95481128, 95481128, 95481128, 69399334, 114446202, 117649058, 161347076, 176881838],[3339033, 3339033, 3339033, 3339033, 3339033, 3199064, 3199064, 2621374, 3199064, 3199064, 3666021, 4151242, 3199064, 3199064, 3199064, 3199064, 4151242, 4151242, 4151242, 4151242, 5787158, 3428521, 3333939, 2381586, 2152325]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729132, 123729132, 124825684, 95481128, 142054013, 142054013, 142054013, 142054013, 95481128, 95481128, 95481128, 95481128, 74893624, 117649058, 117455485, 162412742, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3133038, 4151242, 2728765, 2728765, 2728765, 2728765, 4151242, 4151242, 4151242, 4151242, 5346113, 3333939, 3339357, 2363843, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 114358583, 117455485, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3210200, 3210200, 2912984, 3210200, 3210200, 3678174, 4151242, 3210200, 3210200, 3210200, 3210200, 4151242, 4151242, 4151242, 4151242, 5797286, 3431567, 3339357, 2381946, 2169861]⟩,
⟨48940,101740671324,13039796429,0,0,0,0,[131303789, 131303789, 131303789, 131303789, 131303789, 132069527, 132069527, 142673649, 132069527, 132069527, 116052118, 99921338, 132069527, 132069527, 132069527, 132069527, 99921338, 99921338, 99921338, 99921338, 72092893, 116561078, 118911120, 161869516, 176801242],[2964795, 2964795, 2964795, 2964795, 2964795, 2947983, 2947983, 2715161, 2947983, 2947983, 3378643, 3963577, 2947983, 2947983, 2947983, 2947983, 3963577, 3963577, 3963577, 3963577, 5567646, 3364395, 3298609, 2372887, 2153298]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 115781740, 117455485, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3480786, 4151242, 3029313, 3029313, 3029313, 3029313, 4151242, 4151242, 4151242, 4151242, 5646645, 3386212, 3339357, 2376093, 2169861]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 158766648, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 117885316, 121511050, 162196643, 177584982],[2774572, 2774572, 2774572, 2774572, 2774572, 2815971, 2815971, 2424550, 2815971, 2815971, 3230741, 3758901, 2815971, 2815971, 2815971, 2815971, 3758901, 3758901, 3758901, 3758901, 5433411, 3327325, 3225827, 2367441, 2143834]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 113235806, 117455485, 161048071, 175429710],[3598799, 3598799, 3598799, 3598799, 3598799, 3352909, 3352909, 2912984, 3352909, 3352909, 3842540, 4151242, 3352909, 3352909, 3352909, 3352909, 4151242, 4151242, 4151242, 4151242, 5927059, 3470598, 3339357, 2386564, 2169861]⟩]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 109231352384045261 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 ![5000000000000,1490000000000,0,0] 109231352384045261 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 109231352384045261 ≤ 111577606915470626 := by decide +kernel
end p_27_9_9_0_0_v

namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377016288250,0,0,10839373],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1200614178995,93551067473,11074155646,500722778],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,232418009129,0,1718082055],
![4479647004648,157873577825,72771703163,0],
![40239749151029,0,0,0],
![0,706648178467,45057504792,0],
![16137207159945,187483478764,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398621879,127584851929,22018657828,428403854]
  | some i => match i.val with
    | 1 => ![440573157249,126086588198,17737093503,406453761]
    | 3 => ![415824991449,126086588198,17737093503,430989331]
    | 4 => ![415824991449,126086588198,17737093503,430989331]
    | 5 => ![1397962815878,112384068538,17707079365,548233806]
    | 7 => ![1405867776933,112384068538,17707079365,548233806]
    | 9 => ![1302271792043,112386871893,17782450850,546124324]
    | 10 => ![1529883476280,112856219146,17707079365,548233806]
    | 12 => ![1329951007895,112491274619,19065359781,510209690]
    | 13 => ![1615573426313,112384068538,17707079365,548233806]
    | 15 => ![1461524040732,112384068538,17707079365,548233806]
    | 16 => ![1579316441239,114841225360,19576619434,495902193]
    | 17 => ![1577940751878,112384068538,17707079365,548233806]
    | 18 => ![1672940505623,114174752318,22295858243,435004628]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126055554674,17731761909,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213798, 119726616, 148117535, 162860960],[5497168, 5497168, 5497168, 5497168, 5497168, 4564795, 4564795, 4096199, 4564795, 4564795, 3227536, 4324088, 2265455, 2265455, 2265455, 2265455, 4324088, 4324088, 4324088, 4324088, 5969679, 3178161, 3275780, 2601856, 2356380]⟩,
⟨66736,126055554674,17731761909,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,126055554674,17731761909,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 123213798, 119726616, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 129214810, 113402623, 113402623, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74947391, 123213798, 119726616, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3464799, 3464799, 3010660, 3464799, 3464799, 2661225, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342394, 3178161, 3275780, 2577444, 2356380]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 129214810, 113402623, 113402623, 145515745, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75070465, 123213798, 119726616, 149607597, 162860960],[3498180, 3498180, 3498180, 3498180, 3498180, 3464799, 3464799, 3010660, 3464799, 3464799, 2652760, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5333882, 3178161, 3275780, 2577046, 2356380]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 140463017, 103774394, 194672814, 194672814, 194672814, 194672814, 103774394, 103774394, 103774394, 103774394, 73457514, 123216586, 119815476, 149294750, 162944686],[3786218, 3786218, 3786218, 3786218, 3786218, 3460897, 3460897, 3098978, 3460897, 3460897, 2763697, 3800728, 1937487, 1937487, 1937487, 1937487, 3800728, 3800728, 3800728, 3800728, 5459036, 3178083, 3273293, 2582255, 2354986]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 129214810, 118593941, 118593941, 151564432, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77001350, 123213798, 119726616, 149982109, 162860960],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3010660, 3307488, 3307488, 2544465, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5200341, 3178161, 3275780, 2570811, 2356380]⟩,
⟨51784,112463503188,10792412396,0,0,0,0,[106370501, 106370501, 106370501, 106370501, 106370501, 115385875, 115385875, 128119901, 115385875, 115385875, 141813015, 107344283, 196543826, 196543826, 196543826, 196543826, 107344283, 107344283, 107344283, 107344283, 73888466, 123320396, 121328388, 149378337, 163966319],[3709259, 3709259, 3709259, 3709259, 3709259, 3397293, 3397293, 3040821, 3397293, 3397293, 2734056, 3675407, 1914893, 1914893, 1914893, 1914893, 3675407, 3675407, 3675407, 3675407, 5424736, 3175177, 3230941, 2580864, 2337976]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[129214810, 129214810, 129214810, 129214810, 129214810, 113402623, 113402623, 129214810, 113402623, 113402623, 155743831, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 78335514, 123213798, 119726616, 150240882, 162860960],[3010660, 3010660, 3010660, 3010660, 3010660, 3464799, 3464799, 3010660, 3464799, 3464799, 2474879, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5108069, 3178161, 3275780, 2566502, 2356380]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 129214810, 113402623, 113402623, 148230307, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213798, 119726616, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3464799, 3464799, 3010660, 3464799, 3464799, 2599978, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5273951, 3178161, 3275780, 2574248, 2356380]⟩,
⟨48940,114812890076,10320630914,0,0,0,0,[126314939, 126314939, 126314939, 126314939, 126314939, 132242229, 132242229, 142860218, 132242229, 132242229, 153975445, 110227872, 207049651, 207049651, 207049651, 207049651, 110227872, 110227872, 110227872, 110227872, 77771003, 125482513, 121931121, 150131390, 164589583],[3091349, 3091349, 3091349, 3091349, 3091349, 2944191, 2944191, 2711064, 2944191, 2944191, 2504322, 3575164, 1803878, 1803878, 1803878, 1803878, 3575164, 3575164, 3575164, 3575164, 5147111, 3114651, 3214068, 2568325, 2327599]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 129214810, 113402622, 113402622, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77749586, 123213798, 119726616, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3464799, 3464799, 3010660, 3464799, 3464799, 2505439, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5148592, 3178161, 3275780, 2568394, 2356380]⟩,
⟨50132,114146576949,9942289339,0,0,0,0,[133803070, 133803070, 133803070, 133803070, 133803070, 129133696, 129133696, 153863678, 129133696, 129133696, 158541824, 120007027, 202924354, 219728891, 219728891, 219728891, 120007027, 120007027, 120007027, 120007027, 79228700, 124994310, 125137024, 150414123, 164823587],[2909921, 2909921, 2909921, 2909921, 2909921, 3012441, 3012441, 2506183, 3012441, 3012441, 2428293, 3267930, 1837843, 1699484, 1699484, 1699484, 3267930, 3267930, 3267930, 3267930, 5046295, 3128318, 3124323, 2563618, 2323703]⟩,
⟨65075,127553458908,22012248409,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 153199086, 115962883, 202924354, 212324197, 212324197, 212324197, 115962883, 115962883, 115962883, 115962883, 77523171, 128408712, 124774503, 150083320, 164549798],[3126988, 3126988, 3126988, 3126988, 3126988, 2967815, 2967815, 2649992, 2967815, 2967815, 2517249, 3381141, 1837843, 1760450, 1760450, 1760450, 3381141, 3381141, 3381141, 3381141, 5164251, 3032736, 3134471, 2569126, 2328261]⟩]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 112830630868959678 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 ![5000000000000,1490000000000,0,0] 112830630868959678 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 112830630868959678 ≤ 115360306953290667 := by decide +kernel
end p_30_16_16_0_0_v

namespace p_30_24_24_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377016288250,0,0,10839373],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78340163891,31221336292,0,112225065],
![0,20786562027,7974881190,501117632],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,310559796611,59656605099,2139080565],
![3491344688469,107315514207,0,0],
![41655117377370,0,0,0],
![0,908091102520,39153889106,0],
![16137207159945,0,22268550137,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398621879,131442685116,21293513782,428403832]
  | some i => match i.val with
    | 1 => ![440573157249,126753729871,17586531574,406453761]
    | 3 => ![415824991449,126766257239,17586531574,430989331]
    | 4 => ![415824991449,126766257239,17586531574,430989331]
    | 5 => ![1397962815878,112384068538,17556517434,579532494]
    | 7 => ![1405867776933,112384068538,17556517434,579532494]
    | 9 => ![1302271792043,112386871893,17689471235,579243305]
    | 10 => ![1529883476280,112856219146,17556517434,579532494]
    | 12 => ![1309903894188,113328463757,21077168279,515808500]
    | 13 => ![1821800124585,112384068538,17556517434,579532494]
    | 15 => ![1461524040732,112384068538,17556517434,579532494]
    | 16 => ![1684165652898,113618759436,18458852542,541404049]
    | 17 => ![1577940751878,112384068538,17556517434,579532494]
    | 18 => ![1635187478476,115650961638,23189219198,423031817]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103358207, 100432974, 148117535, 162860960],[5497168, 5497168, 5497168, 5497168, 5497168, 4564795, 4564795, 4096199, 4564795, 4564795, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3818318, 3941953, 2601856, 2356380]⟩,
⟨66736,126722536272,17581236107,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨66736,126722536272,17581236107,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 100432974, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3941953, 2603100, 2356380]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 128116082, 113402623, 113402623, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103358207, 100432974, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3464799, 3464799, 3040928, 3464799, 3464799, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3818318, 3941953, 2577444, 2356380]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 128116082, 113402623, 113402623, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 103358207, 100432974, 149607597, 162860960],[3498180, 3498180, 3498180, 3498180, 3498180, 3464799, 3464799, 3040928, 3464799, 3464799, 4382272, 4329874, 3105395, 3105395, 3105395, 3105395, 4329874, 4329874, 4329874, 4329874, 5875926, 3818318, 3941953, 2577046, 2356380]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 103519520, 100589723, 149294750, 163008651],[3786218, 3786218, 3786218, 3786218, 3786218, 3460897, 3460897, 3098978, 3460897, 3460897, 4648560, 4328844, 3301428, 3301428, 3301428, 3301428, 4328844, 4328844, 4328844, 4328844, 6022303, 3811500, 3935328, 2582255, 2353921]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128116082, 118593941, 118593941, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 103358207, 100432974, 149982109, 162860960],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3040928, 3307488, 3307488, 4094353, 4329874, 2901288, 2901288, 2901288, 2901288, 4329874, 4329874, 4329874, 4329874, 5706197, 3818318, 3941953, 2570811, 2356380]⟩,
⟨51784,113300491448,10605662485,0,0,0,0,[104767119, 104767119, 104767119, 104767119, 104767119, 114030752, 114030752, 126615226, 114030752, 114030752, 86097970, 96677872, 119326314, 119326314, 119326314, 119326314, 96677872, 96677872, 96677872, 96677872, 66927061, 105754260, 104584100, 149317798, 163916213],[3764998, 3764998, 3764998, 3764998, 3764998, 3442963, 3442963, 3082943, 3442963, 3442963, 4626426, 4100662, 3286986, 3286986, 3286986, 3286986, 4100662, 4100662, 4100662, 4100662, 6011519, 3730682, 3771361, 2581871, 2338810]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 103358206, 100432974, 150863661, 162860960],[3040928, 3040928, 3040928, 3040928, 3040928, 3464799, 3464799, 3040928, 3464799, 3464799, 3546064, 4329874, 2505096, 2505096, 2505096, 2505096, 4329874, 4329874, 4329874, 4329874, 5345871, 3818318, 3941953, 2556133, 2356380]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 103358207, 100432974, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3464799, 3464799, 3040928, 3464799, 3464799, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3818318, 3941953, 2574248, 2356380]⟩,
⟨48940,113590717473,10574856280,0,0,0,0,[134700894, 134700894, 134700894, 134700894, 134700894, 124689341, 124689341, 134700894, 124689341, 124689341, 104352053, 95061116, 144625312, 144625312, 144625312, 144625312, 95061116, 95061116, 95061116, 95061116, 72754199, 104453011, 101496794, 150448022, 163863314],[2890209, 2890209, 2890209, 2890209, 2890209, 3136855, 3136855, 2890209, 3136855, 3136855, 3779427, 4168994, 2672310, 2672310, 2672310, 2672310, 4168994, 4168994, 4168994, 4168994, 5515013, 3775918, 3896990, 2563053, 2339691]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103358207, 100432974, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3464799, 3464799, 3040928, 3464799, 3464799, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3818318, 3941953, 2568394, 2356380]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 110192769, 107074106, 150300114, 164729227],[2976217, 2976217, 2976217, 2976217, 2976217, 2861270, 2861270, 2553363, 2861270, 2861270, 3877277, 3766935, 2745001, 2745001, 2745001, 2745001, 3766935, 3766935, 3766935, 3766935, 5575706, 3576384, 3684800, 2565516, 2325274]⟩,
⟨65075,131410366437,21287278355,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 105147609, 136461808, 136461808, 136461808, 136461808, 105147609, 105147609, 105147609, 105147609, 70873893, 107855979, 104803451, 150083320, 164549798],[3126988, 3126988, 3126988, 3126988, 3126988, 2967815, 2967815, 2649992, 2967815, 2967815, 4025264, 3751771, 2851547, 2851547, 2851547, 2851547, 3751771, 3751771, 3751771, 3751771, 5664666, 3657619, 3763735, 2569126, 2328261]⟩]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 108645025331271140 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 ![5000000000000,1490000000000,0,0] 108645025331271140 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 108645025331271140 ≤ 111174701415602129 := by decide +kernel
end p_30_24_24_0_0_v

namespace p_30_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377016288250,0,0,10839373],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78340163891,52007898319,0,112225065],
![0,0,7974881190,508241547],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,310559796611,0,1941210322],
![3491344688469,107308946934,62628631620,0],
![43743093049890,0,0,72287211],
![0,908097669792,64627665230,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398610834,129121220920,21729871669,428403693]
  | some i => match i.val with
    | 1 => ![440573141268,126753729871,17586531574,406453761]
    | 3 => ![415824980404,126753729871,17586531574,430989331]
    | 4 => ![415824980404,126753729871,17586531574,430989331]
    | 5 => ![1397962799897,112384068538,17556517411,572408294]
    | 7 => ![1405867760953,112384068538,17556517411,572408294]
    | 9 => ![1302272107201,112386871893,17689471212,572119389]
    | 10 => ![1529883460299,112856219146,17556517411,572408294]
    | 12 => ![1323029336050,112780333974,18720293750,531949834]
    | 13 => ![1821800108604,112384068538,17556517411,572408294]
    | 15 => ![1461524024751,112384068538,17556517411,572408294]
    | 16 => ![1617725816786,114958694746,19116775383,518181794]
    | 17 => ![1577940735898,112384068538,17556517411,572408294]
    | 18 => ![1635187462495,115650961638,22059045034,415910503]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 103705392, 103936882, 154422962, 169722927],[5497168, 5497168, 5497168, 5497168, 5497168, 4564795, 4564795, 4096199, 4564795, 4564795, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3803644, 3793860, 2496871, 2242129]⟩,
⟨66736,126722536272,17581236107,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,126722536272,17581236107,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402623, 113402623, 128116082, 113402623, 113402623, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 103936882, 103936882, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3464799, 3464799, 3040928, 3464799, 3464799, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3793860, 3793860, 2472460, 2242129]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 113402623, 113402623, 128116082, 113402623, 113402623, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 103936882, 103936882, 155913024, 169722927],[3498180, 3498180, 3498180, 3498180, 3498180, 3464799, 3464799, 3040928, 3464799, 3464799, 4382272, 4329874, 3105395, 3105395, 3105395, 3105395, 4329874, 4329874, 4329874, 4329874, 5875926, 3793860, 3793860, 2472062, 2242129]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 103942239, 104093630, 155600178, 169870618],[3786218, 3786218, 3786218, 3786218, 3786218, 3460897, 3460897, 3098978, 3460897, 3460897, 4648560, 4328844, 3301428, 3301428, 3301428, 3301428, 4328844, 4328844, 4328844, 4328844, 6022303, 3793674, 3788411, 2477271, 2239670]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593940, 118593940, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 104839205, 103936882, 156287536, 169722927],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3040928, 3307488, 3307488, 4094353, 4329874, 2901288, 2901288, 2901288, 2901288, 4329874, 4329874, 4329874, 4329874, 5706197, 3762492, 3793860, 2465826, 2242129]⟩,
⟨51784,112752493185,10727932571,0,0,0,0,[105816895, 105816895, 105816895, 105816895, 105816895, 114917986, 114917986, 127600377, 114917986, 114917986, 86738140, 94698049, 120213549, 120213549, 120213549, 120213549, 94698049, 94698049, 94698049, 94698049, 67131419, 104694182, 105309322, 155662862, 170810986],[3728505, 3728505, 3728505, 3728505, 3728505, 3412120, 3412120, 3055365, 3412120, 3412120, 4588359, 4184339, 3262149, 3262149, 3262149, 3262149, 4184339, 4184339, 4184339, 4184339, 5992973, 3767534, 3746150, 2476227, 2225635]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082, 128116082, 128116082, 128116082, 128116082, 113402623, 113402623, 128116082, 113402623, 113402623, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 103936882, 103936882, 157169088, 169722927],[3040928, 3040928, 3040928, 3040928, 3040928, 3464799, 3464799, 3040928, 3464799, 3464799, 3546064, 4329874, 2505096, 2505096, 2505096, 2505096, 4329874, 4329874, 4329874, 4329874, 5345871, 3793860, 3793860, 2451149, 2242129]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402623, 113402623, 128116082, 113402623, 113402623, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816082, 91816082, 91816082, 69287740, 103936882, 103936882, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3464799, 3464799, 3040928, 3464799, 3464799, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3793860, 3793860, 2469264, 2242129]⟩,
⟨48940,114930331276,10296201851,0,0,0,0,[129386967, 129386967, 129386967, 129386967, 129386967, 129133696, 129133696, 139502095, 129133696, 129133696, 101111537, 97427175, 140134163, 140134163, 140134163, 140134163, 97427175, 97427175, 97427175, 97427175, 71719749, 108857232, 105776367, 156552809, 171456131],[3006881, 3006881, 3006881, 3006881, 3006881, 3012441, 3012441, 2784795, 3012441, 3012441, 3913273, 4068993, 2770917, 2770917, 2770917, 2770917, 4068993, 4068993, 4068993, 4068993, 5597344, 3622812, 3729914, 2461410, 2217844]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3464799, 3464799, 3040928, 3464799, 3464799, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3793860, 3793860, 2463410, 2242129]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 110180219, 109245584, 156605541, 171591194],[2976217, 2976217, 2976217, 2976217, 2976217, 2861270, 2861270, 2553363, 2861270, 2861270, 3877277, 3766935, 2745001, 2745001, 2745001, 2745001, 3766935, 3766935, 3766935, 3766935, 5575706, 3576821, 3609312, 2460532, 2216213]⟩,
⟨65075,129089459259,21723531542,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 106716865, 136461808, 136461808, 136461808, 136461808, 106716865, 106716865, 106716865, 106716865, 70873893, 111991375, 108821808, 156388747, 171411765],[3126988, 3126988, 3126988, 3126988, 3126988, 2967815, 2967815, 2649992, 2967815, 2967815, 4025264, 3697219, 2851547, 2851547, 2851547, 2851547, 3697219, 3697219, 3697219, 3697219, 5664666, 3513859, 3624044, 2464141, 2218380]⟩]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 110735745060358200 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 ![5000000000000,1490000000000,0,0] 110735745060358200 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 110735745060358200 ≤ 113265421144689189 := by decide +kernel
end p_30_24_8_0_0_v

namespace p_30_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377016288250,0,0,10839373],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![78340163891,52007898319,0,112225065],
![0,0,7974881190,515322317],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,310559796611,70855654478,1727565621],
![4904546064763,148734822981,0,0],
![514733562393,0,0,0],
![43551763545150,866671793747,61537980263,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398777172,126813816464,22163586795,428403687]
  | some i => match i.val with
    | 1 => ![440573275634,126753729871,17586531574,406453761]
    | 3 => ![415824746646,126753729871,17586531574,430989331]
    | 4 => ![415824746646,126753729871,17586531574,430989331]
    | 5 => ![1397962934262,112384068538,17556516885,565327485]
    | 7 => ![1405867564178,112384068538,17556516885,565327485]
    | 9 => ![1302271910427,112386871893,17571596403,565038619]
    | 10 => ![1529883263525,112856219146,17556516885,565327485]
    | 12 => ![1323029102292,112780333974,18859944605,524866042]
    | 13 => ![1821800242969,112384068538,17556516885,565327485]
    | 15 => ![1461524159116,112384068538,17556516885,565327485]
    | 16 => ![1684165771282,113982959050,18458852893,533966856]
    | 17 => ![1577940539123,112384068538,17556516885,565327485]
    | 18 => ![1635187602356,115650961638,21141963230,456148424]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126722536272,17581236107,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 107646313, 113636232, 159667295, 175429710],[5497168, 5497168, 5497168, 5497168, 5497168, 4564795, 4564795, 4096199, 4564795, 4564795, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3664908, 3456678, 2409554, 2169861]⟩,
⟨66736,126722536272,17581236107,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343771, 113636232, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3456678, 2410798, 2169861]⟩,
⟨66736,126722536272,17581236107,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 113636232, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3456678, 2410798, 2169861]⟩,
⟨53888,112356322830,12446006636,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 113402622, 113402622, 128116082, 113402622, 113402622, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816082, 91816082, 91816082, 68298113, 113581567, 113636232, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3464799, 3464799, 3040928, 3464799, 3464799, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3458578, 3456678, 2385142, 2169861]⟩,
⟨49888,112356322830,10355676386,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 113402622, 113402622, 128116082, 113402622, 113402622, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 113636232, 113636232, 161157356, 175429710],[3498180, 3498180, 3498180, 3498180, 3498180, 3464799, 3464799, 3040928, 3464799, 3464799, 4382272, 4329874, 3105395, 3105395, 3105395, 3105395, 4329874, 4329874, 4329874, 4329874, 5875926, 3456678, 3456678, 2384745, 2169861]⟩,
⟨53272,112359125512,13485540288,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 85725738, 91836471, 118810425, 118810425, 118810425, 118810425, 91836471, 91836471, 91836471, 91836471, 66808236, 112411774, 113654010, 160844510, 175446461],[3786218, 3786218, 3786218, 3786218, 3786218, 3460897, 3460897, 3098978, 3460897, 3460897, 4648560, 4328844, 3301428, 3301428, 3301428, 3301428, 4328844, 4328844, 4328844, 4328844, 6022303, 3499244, 3456060, 2389954, 2169658]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 128116082, 118593941, 118593940, 96827154, 91816082, 134196281, 134196281, 134196281, 134196281, 91816082, 91816082, 91816082, 91816082, 70352072, 115194255, 113636232, 161531868, 175429710],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3040928, 3307488, 3307488, 4094353, 4329874, 2901288, 2901288, 2901288, 2901288, 4329874, 4329874, 4329874, 4329874, 5706197, 3402658, 3456678, 2378509, 2169861]⟩,
⟨51784,112752493185,10727932571,0,0,0,0,[105816895, 105816895, 105816895, 105816895, 105816895, 114917986, 114917986, 127600377, 114917986, 114917986, 86738140, 94698049, 120213549, 120213549, 120213549, 120213549, 94698049, 94698049, 94698049, 94698049, 67131419, 112665524, 115173299, 160907194, 176517769],[3728505, 3728505, 3728505, 3728505, 3728505, 3412120, 3412120, 3055365, 3412120, 3412120, 4588359, 4184339, 3262149, 3262149, 3262149, 3262149, 4184339, 4184339, 4184339, 4184339, 5992973, 3490423, 3403244, 2388910, 2156722]⟩,
⟨46746,112356322830,8308541003,0,0,0,0,[128116082, 128116082, 128116082, 128116082, 128116082, 113402622, 113402622, 128116082, 113402622, 113402622, 111064966, 91816082, 153928984, 153928984, 153928984, 153928984, 91816082, 91816082, 91816082, 91816082, 74897121, 113636232, 113636232, 162413421, 175429710],[3040928, 3040928, 3040928, 3040928, 3040928, 3464799, 3464799, 3040928, 3464799, 3464799, 3546064, 4329874, 2505096, 2505096, 2505096, 2505096, 4329874, 4329874, 4329874, 4329874, 5345871, 3456678, 3456678, 2363831, 2169861]⟩,
⟨49416,112356322830,10191805990,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113402622, 113402622, 128116082, 113402622, 113402622, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816083, 91816082, 91816082, 91816082, 69287740, 113636232, 113636232, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3464799, 3464799, 3040928, 3464799, 3464799, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3456678, 3456678, 2381946, 2169861]⟩,
⟨48940,113954829700,10499116926,0,0,0,0,[134700894, 134700894, 134700894, 134700894, 134700894, 124689341, 124689341, 134700894, 124689341, 124689341, 104352053, 95061116, 144625312, 144625312, 144625312, 144625312, 95061116, 95061116, 95061116, 95061116, 72754199, 117080310, 114700052, 161997782, 176432065],[2890209, 2890209, 2890209, 2890209, 2890209, 3136855, 3136855, 2890209, 3136855, 3136855, 3779427, 4168994, 2672310, 2672310, 2672310, 2672310, 4168994, 4168994, 4168994, 4168994, 5515013, 3349860, 3419696, 2370752, 2157757]⟩,
⟨54848,112356322830,12985510654,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113402622, 113402622, 128116082, 113402622, 113402622, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 113636232, 113636232, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3464799, 3464799, 3040928, 3464799, 3464799, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3456678, 3456678, 2376093, 2169861]⟩,
⟨50132,115622432064,9620392926,0,0,0,0,[130783571, 130783571, 130783571, 130783571, 130783571, 136018963, 136018963, 151030065, 136018963, 136018963, 101963208, 104711422, 141314525, 141314525, 141314525, 141314525, 104711422, 104711422, 104711422, 104711422, 71991623, 116481565, 117863713, 161849874, 177297978],[2976217, 2976217, 2976217, 2976217, 2976217, 2861270, 2861270, 2553363, 2861270, 2861270, 3877277, 3766935, 2745001, 2745001, 2745001, 2745001, 3766935, 3766935, 3766935, 3766935, 5575706, 3366621, 3327930, 2373214, 2147300]⟩,
⟨65075,126782608447,22157142601,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166245, 98461808, 108276617, 136461808, 136461808, 136461808, 136461808, 108276617, 108276617, 108276617, 108276617, 70873893, 115603967, 119032492, 161633080, 177118549],[3126988, 3126988, 3126988, 3126988, 3126988, 2967815, 2967815, 2649992, 2967815, 2967815, 4025264, 3642996, 2851547, 2851547, 2851547, 2851547, 3642996, 3642996, 3642996, 3642996, 5664666, 3391188, 3295211, 2376824, 2149467]⟩]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 112662310314148051 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 ![5000000000000,1490000000000,0,0] 112662310314148051 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 112662310314148051 ≤ 115191986398479040 := by decide +kernel
end p_30_8_8_0_0_v

namespace p_31_0_0_0_0_v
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
![1194533268226,15599940178,11486609494,0],
![0,77906902121,0,556109499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,222969058586,76056596084,1626147455],
![6101699898752,203579271496,0,0],
![42442277363392,0,0,0],
![0,641434282495,28840724363,0],
![17341332898281,216440631610,24246477910,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322497110,119601982253,18403723040,473394083]
  | some i => match i.val with
    | 1 => ![440573275634,127914176041,17324639655,406453761]
    | 3 => ![415824746646,127914176041,17324639655,430989331]
    | 4 => ![415824746646,127914176041,17324639655,430989331]
    | 5 => ![1397962934262,104762705838,17294624966,503686823]
    | 7 => ![1405867564178,104762705838,17294624966,503686823]
    | 9 => ![1296191196626,104762705838,17600505759,521305084]
    | 10 => ![1529883263525,105190631269,17621665795,495278582]
    | 12 => ![1364899984298,105136267648,20441718097,494858834]
    | 13 => ![1748427024942,104762705838,17294624966,503686823]
    | 15 => ![1461524159116,104762705838,17294624966,503686823]
    | 16 => ![1565276827796,107060292723,19496989016,442040240]
    | 17 => ![1577940539123,104762705838,17294624966,503686823]
    | 18 => ![1729647467284,106890080404,22465582588,440070911]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 127199363, 123599381, 159667295, 175429710],[5497168, 5497168, 5497168, 5497168, 5497168, 4544038, 4544038, 4076908, 4544038, 4544038, 3227536, 4324088, 2265455, 2265455, 2265455, 2265455, 4324088, 4324088, 4324088, 4324088, 5969679, 3066590, 3167367, 2409554, 2169861]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 127199362, 123599381, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 2661225, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342394, 3066591, 3167367, 2385142, 2169861]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 145515745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75070465, 127199362, 123599381, 161157356, 175429710],[3498180, 3498180, 3498180, 3498180, 3498180, 3403244, 3403244, 3094429, 3403244, 3403244, 2652760, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5333882, 3066591, 3167367, 2384745, 2169861]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 127199362, 123960002, 160826147, 175769496],[3805125, 3805125, 3805125, 3805125, 3805125, 3460897, 3460897, 3098978, 3460897, 3460897, 2770209, 3770691, 1942450, 1942450, 1942450, 1942450, 3770691, 3770691, 3770691, 3770691, 5466571, 3066591, 3157272, 2390259, 2165758]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 127563858, 123953560, 161531868, 175763426],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3033058, 3307488, 3307488, 2544465, 3771374, 1916053, 1916053, 1916053, 1916053, 3771374, 3771374, 3771374, 3771374, 5200341, 3056387, 3157452, 2378509, 2165831]⟩,
⟨51784,105110260995,12433077372,0,0,0,0,[109165759, 109165759, 109165759, 109165759, 109165759, 118159382, 118159382, 131199494, 118159382, 118159382, 143517607, 108634561, 198906282, 198906282, 198906282, 198906282, 108634561, 108634561, 108634561, 108634561, 74432612, 127724522, 127310060, 161033639, 176622421],[3612087, 3612087, 3612087, 3612087, 3612087, 3319653, 3319653, 2967085, 3319653, 3319653, 2696631, 3630553, 1886364, 1886364, 1886364, 1886364, 3630553, 3630553, 3630553, 3630553, 5381428, 3051889, 3063492, 2386805, 2155458]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 162223586, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80404006, 127199362, 123599381, 162191843, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2366992, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4965010, 3066591, 3167367, 2367521, 2169861]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 148230307, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75937018, 127199362, 123599381, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 2599978, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5273951, 3066591, 3167367, 2381946, 2169861]⟩,
⟨48940,107033824414,11938762273,0,0,0,0,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 129871879, 126196260, 161638751, 177123243],[3122783, 3122783, 3122783, 3122783, 3122783, 2956003, 2956003, 2723825, 2956003, 2956003, 2515724, 3533556, 1785368, 1785368, 1785368, 1785368, 3533556, 3533556, 3533556, 3533556, 5162229, 2996234, 3094671, 2376730, 2149410]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 127199362, 123599381, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2505439, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5148592, 3066591, 3167367, 2376093, 2169861]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 223562123, 223562123, 122100584, 122100584, 122100584, 122100584, 80111611, 129757222, 129696120, 162135131, 177534071],[2810341, 2810341, 2810341, 2810341, 2810341, 2973434, 2973434, 2427718, 2973434, 2973434, 2382243, 3209324, 1667924, 1667924, 1667924, 1667924, 3209324, 3209324, 3209324, 3209324, 4985232, 2998751, 3000093, 2368465, 2144449]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136476, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 128512620, 124875470, 161300664, 176632070],[3373443, 3373443, 3373443, 3373443, 3373443, 3152332, 3152332, 2903322, 3152332, 3152332, 2606638, 3673614, 1852265, 1852265, 1852265, 1852265, 3673614, 3673614, 3673614, 3673614, 5282782, 3029828, 3131645, 2382359, 2155341]⟩]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 113539740003283583 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 ![5000000000000,1490000000000,0,0] 113539740003283583 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 113539740003283583 ≤ 115986426274566782 := by decide +kernel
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
![578947174405,75423426754,775066924,0],
![0,0,9761854176,608875669],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,254312185508,71170852851,460011332],
![5634206682068,184858714918,0,1131939031],
![43076230816130,0,0,149508736],
![0,647746771483,34837334899,0],
![17341332898281,215640873041,24637307704,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985705126,101883223943,17314011999,537138548]
  | some i => match i.val with
    | 1 => ![440573235200,130360133085,16772630953,407624245]
    | 3 => ![440573235200,130360133085,16772630953,407624245]
    | 4 => ![440573235200,130360133085,16772630953,407624245]
    | 5 => ![1072010452517,96537379499,16742616263,524878901]
    | 7 => ![1122861220553,97518028698,17878548063,500689720]
    | 9 => ![1015510445389,96547842900,16828881516,556328495]
    | 10 => ![1173270786820,97376529718,19350994014,477613642]
    | 12 => ![972562228324,96575249019,17413217769,581593933]
    | 13 => ![1378218748535,96537379499,16742616263,514374689]
    | 15 => ![1108946409540,96537379499,16742616263,514374689]
    | 16 => ![1184688930363,96537379499,16742616263,514374689]
    | 17 => ![1198202731497,96537379499,16742616263,514374689]
    | 18 => ![1177979713877,97755705743,19521932205,475455402]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411047, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095931, 113095931, 112897832, 98102844, 156469220, 156469220, 156469220, 156469220, 98102844, 98102844, 98102844, 98102844, 70599892, 119449474, 116068829, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3475461, 3475461, 3207195, 3475461, 3475461, 3482347, 4040436, 2462801, 2462801, 2462801, 2462801, 4040436, 4040436, 4040436, 4040436, 5686474, 3283538, 3378175, 2390812, 2169861]⟩,
⟨49888,97493849983,13575603452,0,0,0,0,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 115377990, 102189093, 159906561, 159906561, 159906561, 159906561, 102189093, 102189093, 102189093, 102189093, 71391617, 120828087, 117408425, 160946501, 176550301],[3654648, 3654648, 3654648, 3654648, 3654648, 3246531, 3246531, 2983136, 3246531, 3246531, 3397514, 3867730, 2405570, 2405570, 2405570, 2405570, 3867730, 3867730, 3867730, 3867730, 5623460, 3244946, 3340675, 2388255, 2156329]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 110142115, 98325873, 152649971, 152649971, 152649971, 152649971, 98325873, 98325873, 98325873, 98325873, 69720201, 119464184, 116141944, 160622315, 175498601],[4060769, 4060769, 4060769, 4060769, 4060769, 3460897, 3460897, 3194526, 3460897, 3460897, 3578145, 4031009, 2526391, 2526391, 2526391, 2526391, 4031009, 4031009, 4031009, 4031009, 5758040, 3283127, 3376128, 2393653, 2169029]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 117836642, 106604546, 163314096, 163314096, 163314096, 163314096, 106604546, 106604546, 106604546, 106604546, 72176477, 120629166, 119112619, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 3227079, 3227079, 2820334, 3227079, 3227079, 3328688, 3701123, 2348835, 2348835, 2348835, 2348835, 3701123, 3701123, 3701123, 3701123, 5560993, 3250514, 3292968, 2385721, 2154807]⟩,
⟨51784,96551296517,14342764675,0,0,0,0,[93493099, 93493099, 93493099, 93493099, 93493099, 110611688, 110611688, 122818834, 110611688, 110611688, 108047377, 98925993, 149746797, 149746797, 149746797, 149746797, 98925993, 98925993, 98925993, 98925993, 69051511, 119502712, 116859443, 160492616, 176174644],[4245187, 4245187, 4245187, 4245187, 4245187, 3561821, 3561821, 3189218, 3561821, 3561821, 3650965, 4005645, 2574729, 2574729, 2574729, 2574729, 4005645, 4005645, 4005645, 4005645, 5818724, 3282048, 3356043, 2395813, 2160865]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095932, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102844, 98102844, 75367455, 119449474, 116068829, 161717649, 175429710],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 3048861, 4040436, 2148870, 2148870, 2148870, 2148870, 4040436, 4040436, 4040436, 4040436, 5313342, 3283538, 3378175, 2375416, 2169861]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102844, 98102844, 98102844, 98102844, 71174971, 119449474, 116068829, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3475461, 3475461, 3207195, 3475461, 3475461, 3419721, 4040436, 2421231, 2421231, 2421231, 2421231, 4040436, 4040436, 4040436, 4040436, 5640703, 3283538, 3378175, 2388955, 2169861]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 118393546, 98102845, 164085930, 164085930, 164085930, 164085930, 98102845, 98102845, 98102845, 98102845, 72354255, 119449474, 116068829, 161133213, 175429710],[3448030, 3448030, 3448030, 3448030, 3448030, 3475461, 3475461, 3207195, 3475461, 3475461, 3313098, 4040436, 2335984, 2335984, 2335984, 2335984, 4040436, 4040436, 4040436, 4040436, 5546844, 3283538, 3378175, 2385147, 2169861]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 3294646, 4040436, 2320775, 2320775, 2320775, 2320775, 4040436, 4040436, 4040436, 4040436, 5530098, 3283538, 3378175, 2384467, 2169861]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 118066314, 108099130, 163632408, 163632408, 163632408, 163632408, 108099130, 108099130, 108099130, 108099130, 72249794, 121162218, 119345913, 161112952, 176688064],[3470451, 3470451, 3470451, 3470451, 3470451, 3142231, 3142231, 2812574, 3142231, 3142231, 3322258, 3649166, 2343536, 2343536, 2343536, 2343536, 3649166, 3649166, 3649166, 3649166, 5555158, 3235592, 3286437, 2385484, 2154665]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 111823599, 100071712, 154980400, 154980400, 154980400, 154980400, 100071712, 100071712, 100071712, 100071712, 70256971, 120113728, 116714283, 160726426, 176037871],[3920697, 3920697, 3920697, 3920697, 3920697, 3384433, 3384433, 3095354, 3384433, 3384433, 3519691, 3957222, 2487590, 2487590, 2487590, 2487590, 3957222, 3957222, 3957222, 3957222, 5713767, 3264943, 3360106, 2391920, 2162517]⟩]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 107236325116963083 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 ![5000000000000,1490000000000,0,0] 107236325116963083 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 107236325116963083 ≤ 109611180657404918 := by decide +kernel
end p_31_11_0_0_0_v

namespace p_31_11_1_0_0_v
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
![698783207512,75423426754,775066924,0],
![0,0,9761854176,608875669],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,249849924592,71170852851,437882831],
![5634206682068,189320975832,0,1144518698],
![43076230816130,0,0,159057570],
![0,647320849172,34837334899,0],
![17341332898281,216066795353,24637307704,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033715168034,95426662925,16742616263,547561871]
  | some i => match i.val with
    | 1 => ![440573235200,130360133085,16772630953,407624245]
    | 3 => ![440573235200,130360133085,16772630953,407624245]
    | 4 => ![440573235200,130360133085,16772630953,407624245]
    | 5 => ![1118849797203,95426662925,16742616263,517953681]
    | 7 => ![1207492197988,96524282375,18014077583,490348955]
    | 9 => ![1135346502542,96547842900,16828881516,512639263]
    | 10 => ![1173270786820,99833871941,18807162939,499933071]
    | 12 => ![1045320943632,95426662925,19609773010,543525534]
    | 13 => ![1378218748535,95426662925,16742616263,514375013]
    | 15 => ![1108946409540,95426662925,16742616263,521397333]
    | 16 => ![1184688930363,95426662925,16742616263,514375013]
    | 17 => ![1198202731497,95426662925,16767394420,514375013]
    | 18 => ![1198090342084,96230840506,19060885244,492982063]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616475, 129599840, 129599840, 129599840, 129599840, 85616475, 85616475, 85616475, 85616475, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 119449474, 116068829, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102845, 98102845, 98102845, 98102845, 71329163, 119449474, 116068829, 160934387, 175429710],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 3402991, 4040436, 2410085, 2410085, 2410085, 2410085, 4040436, 4040436, 4040436, 4040436, 5628431, 3283538, 3378175, 2388457, 2169861]⟩,
⟨49888,96500342102,13790845084,0,0,0,0,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 119505754, 102676494, 165627380, 165627380, 165627380, 165627380, 102676494, 102676494, 102676494, 102676494, 72709298, 120992526, 117568209, 161202076, 176761828],[3377943, 3377943, 3377943, 3377943, 3377943, 3313149, 3313149, 2961421, 3313149, 3313149, 3281963, 3847130, 2310320, 2310320, 2310320, 2310320, 3847130, 3847130, 3847130, 3847130, 5518586, 3240343, 3336202, 2384000, 2153774]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 115986943, 98325873, 160750531, 160750531, 160750531, 160750531, 98325873, 98325873, 98325873, 98325873, 71586010, 119524719, 116141944, 160984205, 175498601],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 3380467, 4031009, 2391518, 2391518, 2391518, 2391518, 4031009, 4031009, 4031009, 4031009, 5607989, 3281432, 3376128, 2387628, 2169029]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 117836642, 105431741, 163314096, 163314096, 163314096, 163314096, 105431741, 105431741, 105431741, 105431741, 72176477, 121922088, 118471463, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 3328688, 3741894, 2348835, 2348835, 2348835, 2348835, 3741894, 3741894, 3741894, 3741894, 5560993, 3214321, 3310917, 2385721, 2154807]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 119449474, 119449474, 160712339, 176356497],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 3527600, 4040436, 2492840, 2492840, 2492840, 2492840, 4040436, 4040436, 4040436, 4040436, 5719547, 3283538, 3283538, 2392154, 2158669]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102845, 98102844, 75367455, 119449474, 116068829, 161717649, 175429710],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 3048861, 4040436, 2148870, 2148870, 2148870, 2148870, 4040436, 4040436, 4040436, 4040436, 5313342, 3283538, 3378175, 2375416, 2169861]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 114699324, 98102844, 158965974, 158965974, 158965974, 158965974, 98102845, 98102844, 98102844, 98102844, 71174971, 119449474, 116068829, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 3419721, 4040436, 2421231, 2421231, 2421231, 2421231, 4040436, 4040436, 4040436, 4040436, 5640703, 3283538, 3378175, 2388955, 2169861]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 118393546, 98102844, 164085930, 164085930, 164085930, 164085930, 98102844, 98102844, 98102844, 98102844, 72354255, 119449474, 116068829, 161133213, 175429710],[3448030, 3448030, 3448030, 3448030, 3448030, 3475461, 3475461, 3207195, 3475461, 3475461, 3313098, 4040436, 2335984, 2335984, 2335984, 2335984, 4040436, 4040436, 4040436, 4040436, 5546844, 3283538, 3378175, 2385147, 2169861]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 119449474, 116068829, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 3294646, 4040436, 2320775, 2320775, 2320775, 2320775, 4040436, 4040436, 4040436, 4040436, 5530098, 3283538, 3378175, 2384467, 2169861]⟩,
⟨50132,96206970642,13855068352,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 117756164, 117756164, 130751776, 117756164, 117756164, 119047185, 106441085, 164991832, 164991832, 164991832, 164991832, 106441085, 106441085, 106441085, 106441085, 72562912, 120580001, 118802356, 161173683, 176738329],[3403244, 3403244, 3403244, 3403244, 3403244, 3330940, 3330940, 2976915, 3330940, 3330940, 3294800, 3706806, 2320901, 2320901, 2320901, 2320901, 3706806, 3706806, 3706806, 3706806, 5530237, 3251891, 3301654, 2384473, 2154058]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 111030027, 98102844, 153880560, 153880560, 153880560, 153880560, 98102845, 98102845, 98102845, 98102845, 70003644, 119449474, 116068829, 160677291, 175429710],[3986804, 3986804, 3986804, 3986804, 3986804, 3699721, 3699721, 3312518, 3699721, 3699721, 3547278, 4040436, 2505902, 2505902, 2505902, 2505902, 4040436, 4040436, 4040436, 4040436, 5733929, 3283538, 3378175, 2392738, 2169861]⟩]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 106449273322968666 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 ![5000000000000,1490000000000,0,0] 106449273322968666 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 106449273322968666 ≤ 108795527854394031 := by decide +kernel
end p_31_11_1_0_0_v

namespace p_31_11_8_0_0_v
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
![4762488545,29132454294,8788781811,129374726],
![0,22883104072,0,559965148],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,459658305980,0,1686961498],
![4904546064763,0,72023943260,0],
![627404544884,0,0,0],
![43439092562659,866308107357,35732383779,0],
![17341332898281,0,24637307704,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985705125,101883223943,17314011999,537138548]
  | some i => match i.val with
    | 1 => ![440573235199,130360133085,16772630953,407624245]
    | 3 => ![440573235199,130360133085,16772630953,407624245]
    | 4 => ![440573235199,130360133085,16772630953,407624245]
    | 5 => ![1072010452516,96537379499,16742616262,524878901]
    | 7 => ![1122861220552,97289598883,17878547990,500689720]
    | 9 => ![1015510445388,96547842900,16828881516,556328495]
    | 10 => ![1173270786819,97376529718,19350994014,477614125]
    | 12 => ![963980179192,96933644936,17543611274,587301489]
    | 13 => ![1378218748534,96537379499,16742616262,514374986]
    | 15 => ![1108946409539,96537379499,16742616262,514374986]
    | 16 => ![1184688930362,96537379499,16742616262,514374986]
    | 17 => ![1198202731496,96537379499,16742616262,514374986]
    | 18 => ![1177979713876,97755705743,18475163320,475964906]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 115013600, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3408796, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 115013600, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3408796, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 107343770, 115013600, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3408796, 2410798, 2169861]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 84892811, 91816082, 117656041, 117656041, 117656041, 117656041, 91816083, 91816083, 91816083, 91816083, 66542346, 112203008, 115013600, 160792938, 175429710],[3831211, 3831211, 3831211, 3831211, 3831211, 3475461, 3475461, 3207195, 3475461, 3475461, 4698089, 4329874, 3333743, 3333743, 3333743, 3333743, 4329874, 4329874, 4329874, 4329874, 6046432, 3506502, 3408796, 2390812, 2169861]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 112824639, 116353196, 160946501, 176550301],[3654648, 3654648, 3654648, 3654648, 3654648, 3246531, 3246531, 2983136, 3246531, 3246531, 4554244, 4133440, 3237519, 3237519, 3237519, 3237519, 4133440, 4133440, 4133440, 4133440, 5974583, 3484892, 3370215, 2388255, 2156329]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 111512309, 115086715, 160622315, 175498601],[4060769, 4060769, 4060769, 4060769, 4060769, 3460897, 3460897, 3194526, 3460897, 3460897, 4861954, 4326031, 3449706, 3449706, 3449706, 3449706, 4326031, 4326031, 4326031, 4326031, 6126265, 3530513, 3406254, 2393653, 2169029]⟩,
⟨58946,97352384955,19345304533,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 121466338, 121466338, 137883425, 121466338, 121466338, 89831621, 96297731, 124500917, 124500917, 124500917, 124500917, 96297731, 96297731, 96297731, 96297731, 68118931, 113440881, 116523531, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 3227079, 3227079, 2820334, 3227079, 3227079, 4430086, 4116729, 3142130, 3142130, 3142130, 3142130, 4116729, 4116729, 4116729, 4116729, 5903356, 3463469, 3365446, 2385721, 2154807]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[92668101, 92668101, 92668101, 92668101, 92668101, 110031567, 110031567, 122174691, 110031567, 110031567, 79623779, 94698049, 110353497, 110353497, 110353497, 110353497, 94698049, 94698049, 94698049, 94698049, 64860345, 110882367, 115900916, 160466700, 176153194],[4286848, 4286848, 4286848, 4286848, 4286848, 3581988, 3581988, 3207250, 3581988, 3581988, 5018971, 4184339, 3570797, 3570797, 3570797, 3570797, 4184339, 4184339, 4184339, 4184339, 6207398, 3552412, 3382876, 2396244, 2161124]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 115343839, 115013600, 161717649, 175429710],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 3967536, 4329874, 2809984, 2809984, 2809984, 2809984, 4329874, 4329874, 4329874, 4329874, 5629963, 3398470, 3408796, 2375416, 2169861]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 86694304, 91816082, 120152795, 120152795, 120152795, 120152795, 91816082, 91816082, 91816082, 91816082, 67117425, 112654537, 115013600, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3475461, 3475461, 3207195, 3475461, 3475461, 4590966, 4329874, 3263850, 3263850, 3263850, 3263850, 4329874, 4329874, 4329874, 4329874, 5994243, 3490805, 3408796, 2388955, 2169861]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 90388526, 91816082, 125272752, 125272752, 125272752, 125272752, 91816082, 91816082, 91816082, 91816082, 68296709, 113580464, 115013600, 161133213, 175429710],[3448030, 3448030, 3448030, 3448030, 3448030, 3475461, 3475461, 3207195, 3475461, 3475461, 4401963, 4329874, 3120523, 3120523, 3120523, 3120523, 4329874, 4329874, 4329874, 4329874, 5887223, 3458617, 3408796, 2385147, 2169861]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816083, 91816082, 91816083, 68507118, 113745670, 115013600, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 4368678, 4329874, 3094951, 3094951, 3094951, 3094951, 4329874, 4329874, 4329874, 4329874, 5868128, 3452873, 3408796, 2384467, 2169861]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 134822241, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 113498446, 117056583, 161112952, 176688064],[3470451, 3470451, 3470451, 3470451, 3470451, 3142231, 3142231, 2887545, 3142231, 3142231, 4418488, 4058844, 3133219, 3133219, 3133219, 3133219, 4058844, 4058844, 4058844, 4058844, 5896702, 3461468, 3350524, 2385484, 2154665]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 111933760, 115659054, 160726426, 176037871],[3920697, 3920697, 3920697, 3920697, 3920697, 3384433, 3384433, 3095354, 3384433, 3384433, 4761967, 4230449, 3375421, 3375421, 3375421, 3375421, 4230449, 4230449, 4230449, 4230449, 6077553, 3515862, 3389646, 2391920, 2162517]⟩]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 104866253476567696 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 ![5000000000000,1490000000000,0,0] 104866253476567696 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 104866253476567696 ≤ 107241109017009531 := by decide +kernel
end p_31_11_8_0_0_v

namespace p_31_11_9_0_0_v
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
![124598521653,26894903504,8788781811,111296186],
![0,25120654863,0,578043688],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,460027645281,0,1665879529],
![4904546064762,0,72744460398,0],
![696891965340,0,0,0],
![43369605142204,865938768056,35011866641,0],
![17341332898281,0,24637307704,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033715168034,95426662925,16742616262,547565253]
  | some i => match i.val with
    | 1 => ![440573235200,130360133085,16772630953,407624245]
    | 3 => ![440573235200,130360133085,16772630953,407624245]
    | 4 => ![440573235200,130360133085,16772630953,407624245]
    | 5 => ![1118849797203,95426662925,16742616262,517953138]
    | 7 => ![1219027429505,96243289633,17716377209,487122078]
    | 9 => ![1135346502542,96547842900,16828881516,512639432]
    | 10 => ![1173270786820,99833871941,18807162939,499933071]
    | 12 => ![1045320943632,95426662925,17576924748,543525534]
    | 13 => ![1378218748535,95426662925,16742616262,514374857]
    | 15 => ![1108946409540,95426662925,16742616262,521397333]
    | 16 => ![1184688930363,95426662925,16742616262,514374857]
    | 17 => ![1198202731497,95426662925,16767394420,514374857]
    | 18 => ![1207114507364,95877979039,17940960396,499313307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353501, 107343770, 115863063, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3383935, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 107343770, 115863063, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3383935, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 107343770, 115863063, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3675425, 3383935, 2410798, 2169861]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 87177326, 91816082, 120822232, 120822232, 120822232, 120822232, 91816082, 91816082, 91816082, 91816082, 67271617, 112775603, 115863063, 160934387, 175429710],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 4564124, 4329874, 3245110, 3245110, 3245110, 3245110, 4329874, 4329874, 4329874, 4329874, 5980250, 3486596, 3383935, 2388457, 2169861]⟩,
⟨49888,96219416782,13851707032,0,0,0,0,[117185997, 117185997, 117185997, 117185997, 117185997, 119171448, 119171448, 129282665, 119171448, 119171448, 92063340, 95317979, 127593938, 127593938, 127593938, 127593938, 95317979, 95317979, 95317979, 95317979, 68831349, 114000243, 117011090, 161236911, 176511407],[3346901, 3346901, 3346901, 3346901, 3346901, 3291321, 3291321, 3009171, 3291321, 3291321, 4317388, 4158138, 3055545, 3055545, 3055545, 3055545, 4158138, 4158138, 4158138, 4158138, 5838704, 3444024, 3351798, 2383420, 2156798]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 87981922, 92039111, 121937352, 121937352, 121937352, 121937352, 92039111, 92039111, 92039111, 92039111, 67528464, 112977268, 115936178, 160984205, 175498601],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 4523493, 4318611, 3213894, 3213894, 3213894, 3213894, 4318611, 4318611, 4318611, 4318611, 5956941, 3479586, 3381888, 2387628, 2169029]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 89831621, 99144979, 124500917, 124500917, 124500917, 124500917, 99144979, 99144979, 99144979, 99144979, 68118931, 113440881, 118265696, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 4430086, 3996390, 3142130, 3142130, 3142130, 3142130, 3996390, 3996390, 3996390, 3996390, 5903356, 3463469, 3316677, 2385721, 2154807]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 83591062, 91816083, 115851898, 115851898, 115851898, 115851898, 91816083, 91816083, 91816083, 91816083, 66126796, 111876735, 115863063, 160712339, 176356497],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 4775496, 4329874, 3384248, 3384248, 3384248, 3384248, 4329874, 4329874, 4329874, 4329874, 6084144, 3517844, 3383935, 2392154, 2158669]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 115863063, 115863063, 161717649, 175429710],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 3967536, 4329874, 2809984, 2809984, 2809984, 2809984, 4329874, 4329874, 4329874, 4329874, 5629963, 3383935, 3383935, 2375416, 2169861]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 112654537, 115863063, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 4590966, 4329874, 3263850, 3263850, 3263850, 3263850, 4329874, 4329874, 4329874, 4329874, 5994243, 3490805, 3383935, 2388955, 2169861]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 90388526, 91816083, 125272752, 125272752, 125272752, 125272752, 91816083, 91816083, 91816083, 91816083, 68296709, 113580464, 115863063, 161133213, 175429710],[3448030, 3448030, 3448030, 3448030, 3448030, 3475461, 3475461, 3207195, 3475461, 3475461, 4401963, 4329874, 3120523, 3120523, 3120523, 3120523, 4329874, 4329874, 4329874, 4329874, 5887223, 3458617, 3383935, 2385147, 2169861]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816082, 91816082, 91816082, 68507118, 113745670, 115863063, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 4368678, 4329874, 3094951, 3094951, 3094951, 3094951, 4329874, 4329874, 4329874, 4329874, 5868128, 3452873, 3383935, 2384467, 2169861]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 130921564, 118366168, 118366168, 91482303, 94896890, 126788658, 126788658, 126788658, 126788658, 94896890, 94896890, 94896890, 94896890, 68645869, 113854611, 116497530, 161200935, 176760884],[3378960, 3378960, 3378960, 3378960, 3378960, 3313864, 3313864, 2973187, 3313864, 3313864, 4346729, 4175935, 3078088, 3078088, 3078088, 3078088, 4175935, 4175935, 4175935, 4175935, 5855536, 3449086, 3366174, 2384019, 2153786]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644892, 83025006, 91816082, 115067381, 115067381, 115067381, 115067381, 91816083, 91816083, 91816083, 91816083, 65946098, 111734857, 115863063, 160677291, 175429710],[3986804, 3986804, 3986804, 3986804, 3986804, 3699721, 3699721, 3312518, 3699721, 3699721, 4809156, 4329874, 3406926, 3406926, 3406926, 3406926, 4329874, 4329874, 4329874, 4329874, 6100542, 3522776, 3383935, 2392738, 2169861]⟩]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 104078254775111614 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 ![5000000000000,1490000000000,0,0] 104078254775111614 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 104078254775111614 ≤ 106424509306536979 := by decide +kernel
end p_31_11_9_0_0_v

namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![462686600384,0,0,401530100],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,2305395806,0,0],
![0,0,0,0],
![0,0,0,4795337],
![0,0,0,0],
![0,0,0,0],
![399624929975,38217477675,0,698730038],
![0,22805932316,7171815944,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,460342989943,70783261973,421804427],
![4904546064763,0,0,1206390162],
![44066497107542,0,2451568104,0],
![0,866150022800,36121961266,0],
![17341332898281,0,24101800564,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1252324690516,100536561657,17294624966,574612862]
  | some i => match i.val with
    | 1 => ![440573235202,127914176041,17324639655,406453791]
    | 3 => ![440573235202,127914176041,17324639655,406453791]
    | 4 => ![440573235202,127914176041,17324639655,406453791]
    | 5 => ![1397962802816,100536561657,17294624966,553955386]
    | 7 => ![1405867763871,101533734102,17294624966,553955386]
    | 9 => ![1297515622997,100549104056,17584657457,558788266]
    | 10 => ![1529883463218,101249371632,18493900621,521135847]
    | 12 => ![1380361112418,101459426498,19160577141,529777329]
    | 13 => ![1822113369447,100536561657,17294624966,553955386]
    | 15 => ![1461524027670,100536561657,17294624966,553955386]
    | 16 => ![1677510399081,103387668484,18385910911,523413274]
    | 17 => ![1577940738816,100536561657,17294624966,553955386]
    | 18 => ![1674362055714,106241962124,23810248872,435733067]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353501, 107343770, 115185646, 159592557, 175429710],[5555666, 5555666, 5555666, 5555666, 5555666, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3402899, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 115185646, 159592557, 175429710],[5555666, 5555666, 5555666, 5555666, 5555666, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3402899, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956848, 76956848, 76956848, 76956848, 60353500, 107343770, 115185646, 159592557, 175429710],[5555666, 5555666, 5555666, 5555666, 5555666, 5459321, 5459321, 5932663, 5459321, 5459321, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3402899, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 105402942, 105402942, 104926952, 105402942, 105402942, 87674703, 87986220, 146181556, 146181556, 146181556, 146181556, 87986220, 87986220, 87986220, 87986220, 68055868, 113391366, 115185646, 161086499, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3742895, 3742895, 3759442, 3742895, 3742895, 4539007, 4523276, 2638141, 2638141, 2638141, 2638141, 4523276, 4523276, 4523276, 4523276, 5909079, 3465190, 3402899, 2385925, 2169861]⟩,
⟨49888,101508591849,12705817103,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 114326485, 114326485, 105520256, 114326485, 114326485, 88060243, 87986220, 146824374, 146824374, 146824374, 146824374, 87986220, 87986220, 87986220, 87986220, 68178942, 113487998, 115185646, 161110371, 175429710],[3498180, 3498180, 3498180, 3498180, 3498180, 3432682, 3432682, 3738817, 3432682, 3432682, 4519538, 4523276, 2624028, 2624028, 2624028, 2624028, 4523276, 4523276, 4523276, 4523276, 5897910, 3461831, 3402899, 2385527, 2169861]⟩,
⟨53272,100524198058,15980495750,0,0,0,0,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515183, 97387662, 105515183, 105515183, 82775524, 88077439, 138013071, 138013071, 138013071, 138013071, 88077439, 88077439, 88077439, 88077439, 66491934, 112163426, 115527582, 160783161, 175751891],[3800648, 3800648, 3800648, 3800648, 3800648, 3738993, 3738993, 4070663, 3738993, 3738993, 4823991, 4518669, 2817487, 2817487, 2817487, 2817487, 4518669, 4518669, 4518669, 4518669, 6051007, 3507878, 3393327, 2390975, 2165970]⟩,
⟨58946,101224297610,18488416793,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 111781769, 111781769, 114828514, 111781769, 111781769, 94108930, 92203378, 156909456, 156909456, 156909456, 156909456, 92203378, 92203378, 92203378, 92203378, 70109827, 115004053, 116568157, 161484883, 176732343],[3202027, 3202027, 3202027, 3202027, 3202027, 3521145, 3521145, 3415230, 3521145, 3521145, 4214089, 4310316, 2455472, 2455472, 2455472, 2455472, 4310316, 4310316, 4310316, 4310316, 5725478, 3409128, 3364197, 2379292, 2154130]⟩,
⟨51784,101434302075,13253262115,0,0,0,0,[110402355, 110402355, 110402355, 110402355, 110402355, 112252273, 112252273, 103605814, 112252273, 112252273, 86816201, 94698049, 144750161, 144750161, 144750161, 144750161, 94698049, 94698049, 94698049, 94698049, 67781814, 113176189, 116863456, 161033344, 176622177],[3569098, 3569098, 3569098, 3569098, 3569098, 3504789, 3504789, 3807853, 3504789, 3504789, 4583717, 4184339, 2669569, 2669569, 2669569, 2669569, 4184339, 4184339, 4184339, 4184339, 5933950, 3472671, 3355931, 2386810, 2155461]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 105402942, 105402943, 124225675, 105402943, 105402943, 108362015, 87986221, 165271414, 165271414, 165271414, 165271414, 87986221, 87986221, 87986221, 87986221, 74659751, 115566077, 115185646, 162367381, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3742895, 3742895, 3149835, 3742895, 3742895, 3640028, 4523276, 2316246, 2316246, 2316246, 2316246, 4523276, 4523276, 4523276, 4523276, 5363350, 3392249, 3402899, 2364598, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 105402943, 105402943, 109697666, 105402943, 105402943, 90774805, 87986221, 151350411, 151350411, 151350411, 151350411, 87986221, 87986221, 87986221, 87986221, 69045495, 114168381, 115185646, 161278446, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3742895, 3742895, 3593596, 3742895, 3742895, 4382457, 4523276, 2548029, 2548029, 2548029, 2548029, 4523276, 4523276, 4523276, 4523276, 5819270, 3438179, 3402899, 2382729, 2169861]⟩,
⟨48940,103362081394,12702525272,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 125908971, 124196609, 124196609, 101309227, 91910767, 168914636, 168914636, 168914636, 168914636, 91910767, 91910767, 91910767, 91910767, 72408333, 116808750, 116472231, 161930698, 176641959],[2901896, 2901896, 2901896, 2901896, 2901896, 3150649, 3150649, 3102713, 3150649, 3150649, 3904918, 4325092, 2255587, 2255587, 2255587, 2255587, 4325092, 4325092, 4325092, 4325092, 5542540, 3357462, 3366882, 2371869, 2155222]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 105402942, 105402943, 118435549, 105402943, 105402943, 96452852, 87986220, 160817517, 160817517, 160817517, 160817517, 87986220, 87986220, 87986220, 87986220, 70858062, 115566077, 115185646, 161630010, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3742895, 3742895, 3311922, 3742895, 3742895, 4110172, 4523276, 2390403, 2390403, 2390403, 2390403, 4523276, 4523276, 4523276, 4523276, 5665926, 3392249, 3402899, 2376875, 2169861]⟩,
⟨50132,106215690168,11672082447,0,0,0,0,[133916775, 133916775, 133916775, 133916775, 133916775, 136160703, 136160703, 125672649, 136160703, 136160703, 101155661, 109445858, 168658592, 168658592, 168658592, 168658592, 109445858, 109445858, 109445858, 109445858, 72359311, 116770259, 122867696, 161921190, 177357003],[2907425, 2907425, 2907425, 2907425, 2907425, 2858158, 2858158, 3109329, 2858158, 2858158, 3911408, 3602350, 2259850, 2259850, 2259850, 2259850, 3602350, 3602350, 3602350, 3602350, 5546442, 3358539, 3187850, 2372027, 2146587]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[100161887, 100161887, 100161887, 100161887, 100161887, 101840214, 101840214, 93995765, 101840214, 101840214, 80571404, 87986220, 134338103, 134338103, 134338103, 134338103, 87986220, 87986220, 87986220, 87986220, 65788326, 111610981, 115185646, 160646690, 175429710],[3953410, 3953410, 3953410, 3953410, 3953410, 3882476, 3882476, 4219803, 3882476, 3882476, 4955056, 4523276, 2898174, 2898174, 2898174, 2898174, 4523276, 4523276, 4523276, 4523276, 6114860, 3527083, 3402899, 2393247, 2169861]⟩]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 105577991774946756 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 ![5000000000000,1490000000000,0,0] 105577991774946756 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 105577991774946756 ≤ 107924246306372121 := by decide +kernel
end p_31_13_9_0_0_v

namespace p_31_15_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![505127967495,6907309447,0,0],
![0,0,0,3718973],
![0,674395214,0,0],
![0,0,0,0],
![0,0,0,0],
![327047887938,45174226655,0,133466388],
![0,15486900706,8340891526,584474199],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2573464816112,306379671969,0,436596153],
![4904546064763,153161893397,69195851898,1206776746],
![599163698586,0,3600218349,0],
![43467333408957,866951447378,60662521660,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![783404056502,95926470879,16125549383,561708665]
  | some i => match i.val with
    | 1 => ![440573235200,133094363679,16155564074,406961275]
    | 3 => ![440573235200,133094363679,16155564074,406961275]
    | 4 => ![440573235200,133094363679,16155564074,406961275]
    | 5 => ![757225826934,95705419417,16149914114,603033989]
    | 7 => ![912361681066,97045615114,17064692523,508878077]
    | 9 => ![749576836677,99769104622,16149797968,588339376]
    | 10 => ![828843012435,104553396520,17762691353,538124734]
    | 12 => ![689241745424,95637887100,16617248262,642189598]
    | 13 => ![985756423157,96328510942,16125549383,535820646]
    | 15 => ![797097997499,95978821678,16125549383,551921245]
    | 16 => ![657436952351,97281139736,16125549383,674169509]
    | 17 => ![835422091115,98196533582,16150327540,535821102]
    | 18 => ![679571425104,95622535432,16595490041,651913040]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,133061648693,16150611956,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353501, 107343770, 114668364, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 5037494, 5037494, 5476076, 5037494, 5037494, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3420798, 2410798, 2169861]⟩,
⟨66736,133061648693,16150611956,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956848, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343771, 114668364, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 5037494, 5037494, 5476076, 5037494, 5037494, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3420798, 2410798, 2169861]⟩,
⟨66736,133061648693,16150611956,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 79355962, 79355962, 73243408, 79355962, 79355962, 63546279, 76956849, 105951815, 105951815, 105951815, 105951815, 76956849, 76956849, 76956849, 76956849, 60353500, 107343770, 114668364, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 5037494, 5037494, 5476076, 5037494, 5037494, 6342278, 5203418, 3723814, 3723814, 3723814, 3723814, 5203418, 5203418, 5203418, 5203418, 6687748, 3675425, 3420798, 2410798, 2169861]⟩,
⟨53888,95681675624,16145016140,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 100586637, 100586638, 94748519, 102655789, 102655789, 77520718, 87986220, 129251642, 129251642, 129251642, 129251642, 87986220, 87986220, 87986220, 87986220, 64814475, 110846351, 112388384, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 3935458, 3935458, 4182206, 3848006, 3848006, 5164421, 4523276, 3009852, 3009852, 3009852, 3009852, 4523276, 4523276, 4523276, 4523276, 6212106, 3553664, 3500057, 2396392, 2169861]⟩,
⟨49888,97021549751,13677926418,0,0,0,0,[112610160, 112610160, 112610160, 112610160, 112610160, 115271601, 115271601, 106392573, 115271601, 115271601, 85087252, 91363623, 141867454, 141867454, 141867454, 141867454, 91363623, 91363623, 91363623, 91363623, 67229892, 112742842, 115775579, 160926294, 176472952],[3492348, 3492348, 3492348, 3492348, 3492348, 3400492, 3400492, 3708492, 3400492, 3400492, 4686527, 4352722, 2732861, 2732861, 2732861, 2732861, 4352722, 4352722, 4352722, 4352722, 5984037, 3487735, 3386384, 2388592, 2157263]⟩,
⟨53272,99744385779,16144890244,0,0,0,0,[92518092, 92518092, 92518092, 92518092, 92518092, 102033781, 102033781, 94174423, 102033781, 102033781, 77147660, 87986220, 128629634, 128629634, 128629634, 128629634, 87986220, 87986220, 87986220, 87986220, 64695385, 110752847, 114668364, 160434704, 175429710],[4294424, 4294424, 4294424, 4294424, 4294424, 3874295, 3874295, 4210781, 3874295, 3874295, 5190222, 4523276, 3026552, 3026552, 3026552, 3026552, 4523276, 4523276, 4523276, 4523276, 6224330, 3556914, 3420798, 2396777, 2169861]⟩,
⟨58946,104527529722,17757382973,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 108479767, 108479767, 100123893, 108479767, 108479767, 81013741, 93778059, 135075619, 135075619, 135075619, 135075619, 93778059, 93778059, 93778059, 93778059, 65929531, 111721849, 116567104, 160674078, 176324830],[3862973, 3862973, 3862973, 3862973, 3862973, 3635934, 3635934, 3955016, 3635934, 3635934, 4928753, 4230797, 2881982, 2881982, 2881982, 2881982, 4230797, 4230797, 4230797, 4230797, 6102046, 3523228, 3364227, 2392791, 2159051]⟩,
⟨51784,95614159511,14551859905,0,0,0,0,[85071075, 85071075, 85071075, 85071075, 85071075, 97127255, 97127256, 89645832, 97127255, 97127255, 74204893, 88097870, 123723108, 123723108, 123723108, 123723108, 88097870, 88097870, 88097870, 88097870, 63755984, 110015266, 111960116, 160252499, 175975911],[4687489, 4687489, 4687489, 4687489, 4687489, 4081669, 4081669, 4439468, 4081669, 4081669, 5399552, 4517638, 3163904, 3163904, 3163904, 3163904, 4517638, 4517638, 4517638, 4517638, 6320754, 3582555, 3514945, 2399810, 2163265]⟩,
⟨46746,96304617643,11769131935,0,0,0,0,[117673570, 117673570, 117673570, 117673570, 117673570, 108927561, 108927561, 111901370, 108927561, 108927561, 88666975, 87986220, 147835990, 147835990, 147835990, 147835990, 87986220, 87986220, 87986220, 87986220, 68372625, 113640071, 114668364, 161147937, 175429710],[3333252, 3333252, 3333252, 3333252, 3333252, 3620367, 3620367, 3516988, 3620367, 3620367, 4488899, 4523276, 2606543, 2606543, 2606543, 2606543, 4523276, 4523276, 4523276, 4523276, 5880333, 3456544, 3420798, 2384902, 2169861]⟩,
⟨49416,95955012284,13724633526,0,0,0,0,[98383496, 98383496, 98383496, 98383496, 98383496, 105798246, 105798246, 97741222, 105898250, 105898250, 79465436, 87986220, 132494103, 132494103, 132494103, 132494103, 87986220, 87986220, 87986220, 87986220, 65435275, 111333779, 114122210, 160578212, 175429710],[4028574, 4028574, 4028574, 4028574, 4028574, 3729153, 3729153, 4055720, 3725676, 3725676, 5029922, 4523276, 2938661, 2938661, 2938661, 2938661, 4523276, 4523276, 4523276, 4523276, 6148385, 3536719, 3439784, 2394387, 2169861]⟩,
⟨48940,96041113133,14225367324,0,0,0,0,[81145504, 81145504, 81145504, 81145504, 81145504, 94540861, 94540861, 87258660, 94540861, 94540861, 72653662, 87986220, 121136714, 121136714, 121136714, 121136714, 87986220, 87986220, 87986220, 87986220, 63260794, 109626463, 114668364, 160156453, 175429710],[4920918, 4920918, 4920918, 4920918, 4920918, 4192277, 4192277, 4560016, 4192277, 4192277, 5523014, 4523276, 3236306, 3236306, 3236306, 3236306, 4523276, 4523276, 4523276, 4523276, 6371582, 3596071, 3420798, 2401410, 2169861]⟩,
⟨54848,98172192065,16145426187,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 108927561, 108927561, 100617711, 108927561, 108927561, 81334634, 87986220, 135610649, 135610649, 135610649, 135610649, 87986220, 87986220, 87986220, 87986220, 66031967, 111802279, 114668364, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3620367, 3620367, 3934145, 3620367, 3620367, 4909671, 4523276, 2870235, 2870235, 2870235, 2870235, 4523276, 4523276, 4523276, 4523276, 6092750, 3520432, 3420798, 2392460, 2169861]⟩,
⟨50132,95598811527,13987712969,0,0,0,0,[83877498, 83877498, 83877498, 83877498, 83877498, 96340857, 96340858, 88920008, 96340857, 96340857, 73733238, 87986220, 122936710, 122936710, 122936710, 122936710, 87986220, 87986220, 87986220, 87986220, 63605421, 109897050, 111862761, 160223296, 175951741],[4758463, 4758463, 4758463, 4758463, 4758463, 4114906, 4114906, 4476121, 4114906, 4114906, 5437091, 4523276, 3185918, 3185918, 3185918, 3185918, 4523276, 4523276, 4523276, 4523276, 6336208, 3586665, 3518330, 2400297, 2163557]⟩,
⟨45067,95902674047,13496909363,0,0,0,0,[96693273, 96693273, 96693273, 96693273, 96693273, 104784633, 104784633, 96713385, 104784633, 104784633, 78797527, 87986220, 131380486, 131380486, 131380486, 131380486, 87986220, 87986220, 87986220, 87986220, 65222062, 111166373, 113790219, 160536858, 175429710],[4100011, 4100011, 4100011, 4100011, 4100011, 3764390, 3764390, 4099161, 3764390, 3764390, 5076115, 4523276, 2963111, 2963111, 2963111, 2963111, 4523276, 4523276, 4523276, 4523276, 6170270, 3542539, 3451325, 2395076, 2169861]⟩]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 100207200007919984 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 ![5000000000000,1490000000000,0,0] 100207200007919984 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 100207200007919984 ≤ 102553454539345349 := by decide +kernel
end p_31_15_11_0_0_v

namespace p_31_15_15_0_0_v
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
![570499373469,37463542377,0,0],
![0,13627039809,4044411962,720247610],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,458964164623,0,1472141685],
![4904546064762,0,75604827190,0],
![599163698586,0,0,0],
![43467333408957,867664034370,35687892156,0],
![17341332898281,0,24974629504,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![758027184415,90591456146,17613272002,613486952]
  | some i => match i.val with
    | 1 => ![440573235201,126502247276,17643286692,406961275]
    | 3 => ![440573235201,126502247276,17643286692,406961275]
    | 4 => ![440573235201,126502247276,17643286692,406961275]
    | 5 => ![757225826935,90251204677,17613272002,677096279]
    | 7 => ![940919809893,93928175505,18353155032,538137641]
    | 9 => ![729822050247,92712029040,17637520587,634883287]
    | 10 => ![828843012436,96845061257,19468612578,566138700]
    | 12 => ![688069464145,89758480415,19317306484,769211181]
    | 13 => ![1038884106083,91518490465,17613272002,561743145]
    | 15 => ![840644491451,91518490465,17613272002,561743145]
    | 16 => ![664564066829,90868233880,17613272002,688778341]
    | 17 => ![835422091116,91518490465,17638050159,561743601]
    | 18 => ![681729342727,89713239130,20043310327,777668618]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3420798, 2410798, 2169861]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3420798, 2410798, 2169861]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 107343770, 114668364, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3675425, 3420798, 2410798, 2169861]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 110755370, 110755370, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 4168042, 4168042, 5501536, 3797856, 3797856, 5324066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6212106, 3556826, 3556826, 2396392, 2169861]⟩,
⟨49888,93904858148,14353151850,0,0,0,0,[116135011, 116135011, 116135011, 116135011, 116135011, 115173299, 115173299, 86711066, 123475667, 123475667, 84171816, 80546012, 151295887, 151295887, 151295887, 151295887, 80546012, 80546012, 80546012, 80546012, 67674533, 113091957, 115540658, 161012536, 176251605],[3376322, 3376322, 3376322, 3376322, 3376322, 3403244, 3403244, 4589969, 3170830, 3170830, 4740962, 4956566, 2548937, 2548937, 2548937, 2548937, 4956566, 4956566, 4956566, 4956566, 5943685, 3475599, 3392961, 2387156, 2159936]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64387811, 110511352, 114668364, 160375047, 175429710],[4417552, 4417552, 4417552, 4417552, 4417552, 4289728, 4289728, 5665238, 3921645, 3921645, 5425742, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6255901, 3565309, 3420798, 2397770, 2169861]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 111721849, 116824352, 160674078, 176324830],[3862973, 3862973, 3862973, 3862973, 3862973, 3825239, 3825239, 5110601, 3531051, 3531051, 5082485, 4723722, 2426473, 2426473, 2426473, 2426473, 4723722, 4723722, 4723722, 4723722, 6102046, 3523228, 3357025, 2392791, 2159051]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 107630676, 107630676, 160248958, 175972981],[4696094, 4696094, 4696094, 4696094, 4696094, 4515081, 4515081, 5938394, 4110257, 4110257, 5587822, 4750303, 2446869, 2446869, 2446869, 2446869, 4750303, 4750303, 4750303, 4750303, 6322627, 3665451, 3665451, 2399869, 2163300]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 114289541, 114668364, 161308376, 175429710],[3037838, 3037838, 3037838, 3037838, 3037838, 3795518, 3795518, 4216358, 3296755, 3296755, 4474612, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5805266, 3433967, 3420798, 2382230, 2169861]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 111866122, 114668364, 160709717, 175429710],[3801407, 3801407, 3801407, 3801407, 3801407, 3795518, 3795518, 5049338, 3487201, 3487201, 5042675, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6085370, 3518213, 3420798, 2392198, 2169861]⟩,
⟨48940,90845650733,15306080741,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 109713590, 114668364, 160177976, 175429710],[4868609, 4868609, 4868609, 4868609, 4868609, 4653882, 4653882, 6098500, 4222689, 4222689, 5679066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6360192, 3593042, 3420798, 2401051, 2169861]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 111802279, 114668364, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3795518, 3795518, 5076448, 3506606, 3506606, 5060292, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6092750, 3520432, 3420798, 2392460, 2169861]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 107343770, 107343770, 160229813, 175957134],[4742625, 4742625, 4742625, 4742625, 4742625, 4549300, 4549300, 5981579, 4138896, 4138896, 5612433, 4595049, 2458152, 2458152, 2458152, 2458152, 4595049, 4595049, 4595049, 4595049, 6332759, 3675425, 3675425, 2400188, 2163492]⟩,
⟨45067,90568939410,14514754896,0,0,0,0,[93561094, 93561094, 93561094, 93561094, 93561094, 95625648, 95625648, 72983684, 103928017, 103928017, 75251496, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64826954, 110856150, 112913132, 160460223, 175429710],[4241754, 4241754, 4241754, 4241754, 4241754, 4145134, 4145134, 5496748, 3794235, 3794235, 5321362, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6210826, 3553323, 3481815, 2396352, 2169861]⟩]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 98618159219692465 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 ![5000000000000,1490000000000,0,0] 98618159219692465 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 98618159219692465 ≤ 100964413751117830 := by decide +kernel
end p_31_15_15_0_0_v

namespace p_31_15_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136670244650,0,0,0],
![0,0,0,146720664],
![77678993246,22926359887,0,0],
![0,0,0,0],
![0,0,0,0],
![1116447920441,18243574725,5792551251,609531016],
![0,57427656053,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187316,260390326022,0,274148527],
![5634206682068,178269579858,75044566959,1272565774],
![0,0,0,0],
![43076230816130,863387644523,34500013098,0],
![17341332898281,0,24974629504,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![750628204446,91062755827,17613272003,618430027]
  | some i => match i.val with
    | 1 => ![440573235201,126502247276,17643286692,406961275]
    | 3 => ![440573235201,126502247276,17643286692,406961275]
    | 4 => ![440573235201,126502247276,17643286692,406961275]
    | 5 => ![757225826935,91062755827,17613272003,614019309]
    | 7 => ![933128098531,93750000384,18554461335,535402514]
    | 9 => ![729822050247,92712029040,17637520587,634883287]
    | 10 => ![828843012436,96845061257,19468612578,566138700]
    | 12 => ![688069464145,89758480415,19317372083,668235838]
    | 13 => ![1038884106083,91518490465,17613272003,561743475]
    | 15 => ![840644491451,91518490465,17613272003,561743475]
    | 16 => ![664564066829,91062755827,17613272003,688778341]
    | 17 => ![835422091116,91518490465,17638050159,561743475]
    | 18 => ![681729342727,89713239130,20481285384,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 87865806, 80448155, 158106798, 158106798, 158106798, 158106798, 80448155, 80448155, 80448155, 80448155, 64411046, 119449474, 116068829, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 119449474, 116068829, 159592557, 175429710],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3283538, 3378175, 2410798, 2169861]⟩,
⟨53888,91040126006,17174671277,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95539978, 95539978, 72923522, 103842346, 103842346, 101840245, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68872021, 119449474, 116068829, 160457803, 175429710],[4246750, 4246750, 4246750, 4246750, 4246750, 4148755, 4148755, 5501536, 3797856, 3797856, 3882475, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5835013, 3283538, 3378175, 2396392, 2169861]⟩,
⟨49888,93726725779,14391743896,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 114340515, 114340515, 86126241, 122642883, 122642883, 110419630, 87556723, 164464656, 164464656, 164464656, 164464656, 87556723, 87556723, 87556723, 87556723, 71610764, 120591420, 117178455, 160989006, 176475225],[3403244, 3403244, 3403244, 3403244, 3403244, 3432195, 3432195, 4624745, 3194143, 3194143, 3568498, 4544965, 2329679, 2329679, 2329679, 2329679, 4544965, 4544965, 4544965, 4544965, 5606018, 3251571, 3347113, 2387548, 2157235]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 100503681, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68445357, 119449474, 116068829, 160375047, 175429710],[4417552, 4417552, 4417552, 4417552, 4417552, 4289728, 4289728, 5665238, 3921645, 3921645, 3938964, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5873733, 3283538, 3378175, 2397770, 2169861]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 105333268, 90748502, 170460023, 170460023, 170460023, 170460023, 90748502, 90748502, 90748502, 90748502, 69987077, 121668258, 118224817, 160674078, 176324830],[3862973, 3862973, 3862973, 3862973, 3862973, 3825239, 3825239, 5110601, 3531051, 3531051, 3745317, 4383785, 2229873, 2229873, 2229873, 2229873, 4383785, 4383785, 4383785, 4383785, 5735247, 3221426, 3317821, 2392791, 2159051]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 98467237, 90154611, 169620376, 169620376, 169620376, 169620376, 90154611, 90154611, 90154611, 90154611, 67795276, 119513075, 118078274, 160248958, 175972981],[4696094, 4696094, 4696094, 4696094, 4696094, 4515081, 4515081, 5938394, 4110257, 4110257, 4025035, 4413776, 2243837, 2243837, 2243837, 2243837, 4413776, 4413776, 4413776, 4413776, 5932728, 3281758, 3321923, 2399869, 2163300]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 115577729, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73257353, 119449474, 116068829, 161308376, 175429710],[3037838, 3037838, 3037838, 3037838, 3037838, 3795518, 3795518, 4216358, 3296755, 3296755, 3391923, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5474967, 3283538, 3378175, 2382230, 2169861]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 105908882, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70170826, 119449474, 116068829, 160709717, 175429710],[3801407, 3801407, 3801407, 3801407, 3801407, 3795518, 3795518, 5049338, 3487201, 3487201, 3725307, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5720623, 3283538, 3378175, 2392198, 2169861]⟩,
⟨48940,91040126006,15265627742,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 97320804, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67429307, 119449474, 116068829, 160177976, 175429710],[4868609, 4868609, 4868609, 4868609, 4868609, 4653882, 4653882, 6098500, 4222689, 4222689, 4073489, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5965940, 3283538, 3378175, 2401051, 2169861]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 119449474, 116068829, 160693946, 175429710],[3828651, 3828651, 3828651, 3828651, 3828651, 3795518, 3795518, 5076448, 3506606, 3506606, 3734162, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5727095, 3283538, 3378175, 2392460, 2169861]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 98158015, 89871493, 177483263, 177483263, 177483263, 177483263, 89871493, 89871493, 89871493, 89871493, 67696565, 119449474, 119449475, 160229813, 175957134],[4742625, 4742625, 4742625, 4742625, 4742625, 4549300, 4549300, 5981579, 4138896, 4138896, 4038104, 4428073, 2145063, 2145063, 2145063, 2145063, 4428073, 4428073, 4428073, 4428073, 5941686, 3283538, 3283538, 2400188, 2163492]⟩,
⟨45067,91040126006,14424837567,0,0,0,0,[92647855, 92647855, 92647855, 92647855, 92647855, 94834838, 94834838, 72428336, 103137207, 103137207, 101518464, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68769300, 119449474, 116068829, 160437879, 175429710],[4287871, 4287871, 4287871, 4287871, 4287871, 4178558, 4178558, 5540948, 3827658, 3827658, 3896075, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5844335, 3283538, 3378175, 2396724, 2169861]⟩]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 100839966737806611 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 ![5000000000000,1490000000000,0,0] 100839966737806611 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 100839966737806611 ≤ 103186221269231976 := by decide +kernel
end p_31_15_7_0_0_v

namespace p_31_16_0_0_0_v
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
![1194533268226,93506842298,11486609494,0],
![0,0,0,556109499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,222969058586,0,1573843598],
![4479647004648,167322528369,72771703163,0],
![0,0,0,144238457],
![42327724823549,690861646213,27986652882,0],
![16794677047302,203270011019,23248104421,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322362744,119601982253,18403723040,473393718]
  | some i => match i.val with
    | 1 => ![440573141268,127914176041,17324639655,406453761]
    | 3 => ![415824980404,127914176041,17324639655,430989331]
    | 4 => ![415824980404,127914176041,17324639655,430989331]
    | 5 => ![1397962799897,104762705838,17294625492,503686458]
    | 7 => ![1405867760953,104762705838,17294625492,503686458]
    | 9 => ![1296191062261,104762705838,17600505385,521305084]
    | 10 => ![1529883460299,105190631269,17621665795,495279065]
    | 12 => ![1366911065138,105052286774,18741760363,494092820]
    | 13 => ![1822113366528,104762705838,17294625492,503686458]
    | 15 => ![1461524024751,104762705838,17294625492,503686458]
    | 16 => ![1565276661458,107450491314,19496978290,442039875]
    | 17 => ![1577940735898,104762705838,17294625492,503686458]
    | 18 => ![1729647309839,106890080404,22465568902,440074075]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 123213799, 119726616, 154422962, 169722927],[5497168, 5497168, 5497168, 5497168, 5497168, 4544038, 4544038, 4076908, 4544038, 4544038, 3227536, 4324088, 2265455, 2265455, 2265455, 2265455, 4324088, 4324088, 4324088, 4324088, 5969679, 3178161, 3275780, 2496871, 2242129]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999002, 70999001, 70999002, 70999002, 70999002, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 123213798, 119726616, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 2661225, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342394, 3178161, 3275780, 2472460, 2242129]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204921, 115173299, 115173299, 145515745, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75070465, 123213798, 119726616, 155913024, 169722927],[3498180, 3498180, 3498180, 3498180, 3498180, 3403244, 3403244, 3094429, 3403244, 3403244, 2652760, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5333882, 3178161, 3275780, 2472062, 2242129]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 123213799, 120087237, 155581814, 170062712],[3805125, 3805125, 3805125, 3805125, 3805125, 3460897, 3460897, 3098978, 3460897, 3460897, 2770209, 3770691, 1942450, 1942450, 1942450, 1942450, 3770691, 3770691, 3770691, 3770691, 5466571, 3178161, 3265685, 2477577, 2236472]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 123578294, 120080795, 156287536, 170056643],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3033058, 3307488, 3307488, 2544465, 3771374, 1916053, 1916053, 1916053, 1916053, 3771374, 3771374, 3771374, 3771374, 5200341, 3167958, 3265865, 2465826, 2236573]⟩,
⟨51784,105026300271,12451810798,0,0,0,0,[109326599, 109326599, 109326599, 109326599, 109326599, 117488077, 117488077, 131350433, 117488077, 117488077, 143615690, 108708804, 199042219, 199042219, 199042219, 199042219, 108708804, 108708804, 108708804, 108708804, 74463922, 123501734, 121433125, 155795379, 170920664],[3606495, 3606495, 3606495, 3606495, 3606495, 3338445, 3338445, 2963771, 3338445, 3338445, 2694477, 3627972, 1884723, 1884723, 1884723, 1884723, 3627972, 3627972, 3627972, 3627972, 5378936, 3170101, 3228009, 2474021, 2224311]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 165817517, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 81551274, 123213798, 119726616, 157170034, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2307154, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4896789, 3178161, 3275780, 2451133, 2242129]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213798, 119726616, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 2599978, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5273951, 3178161, 3275780, 2469264, 2242129]⟩,
⟨48940,107423929380,11857616142,0,0,0,0,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 125886315, 122323495, 156394419, 171416459],[3122783, 3122783, 3122783, 3122783, 3122783, 2956003, 2956003, 2723825, 2956003, 2956003, 2515724, 3533556, 1785368, 1785368, 1785368, 1785368, 3533556, 3533556, 3533556, 3533556, 5162229, 3103348, 3203084, 2464047, 2218324]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 123213798, 119726616, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2505439, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5148592, 3178161, 3275780, 2463410, 2242129]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 223562123, 223562123, 122100584, 122100584, 122100584, 122100584, 80111611, 125329088, 125823355, 156890798, 171827287],[2810341, 2810341, 2810341, 2810341, 2810341, 2973434, 2973434, 2427718, 2973434, 2973434, 2382243, 3209324, 1667924, 1667924, 1667924, 1667924, 3209324, 3209324, 3209324, 3209324, 4985232, 3118946, 3105110, 2455782, 2213362]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136476, 134103638, 124136476, 124136475, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 124527056, 121002705, 156056331, 170925287],[3373443, 3373443, 3373443, 3373443, 3373443, 3152332, 3152332, 2903322, 3152332, 3152332, 2606638, 3673614, 1852265, 1852265, 1852265, 1852265, 3673614, 3673614, 3673614, 3673614, 5282782, 3141398, 3240058, 2469676, 2224255]⟩]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 111509453353396327 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 ![5000000000000,1490000000000,0,0] 111509453353396327 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 111509453353396327 ≤ 113956139624679526 := by decide +kernel
end p_31_16_0_0_0_v

namespace p_31_17_0_0_0_v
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
![1270423459332,93422775409,11486609494,0],
![0,0,0,558893620],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,218742914403,0,1568668433],
![4479647004648,171548672550,72771703163,0],
![0,0,0,149413624],
![42327724823549,690286086045,27986652882,0],
![16794677047302,203845571186,23248104421,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406556531018,100536561657,17569338354,500899002]
  | some i => match i.val with
    | 1 => ![440573468958,127914176041,17324639655,406453841]
    | 3 => ![440573468958,127914176041,17324639655,406453841]
    | 4 => ![440573468958,127914176041,17324639655,406453841]
    | 5 => ![1397962799897,100536561657,17294625492,503305764]
    | 7 => ![1413597218097,100596099419,18070132769,498927317]
    | 9 => ![1372081271281,100536561657,17294625492,512215874]
    | 10 => ![1529883460299,101483711668,18442039145,469535071]
    | 12 => ![1401014447986,100777153171,19091861455,502451155]
    | 13 => ![1822113366528,100536561657,17294625492,500902336]
    | 15 => ![1461524024751,100536561657,17294625492,500902336]
    | 16 => ![1603420613810,102763441952,19119259171,449826913]
    | 17 => ![1577940735898,100536561657,17294625492,500902336]
    | 18 => ![1750016691098,103283713734,22674676516,429403324]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 80772199, 80772199, 89686247, 80772199, 80772199, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204920, 115264388, 115264388, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 123213799, 119726616, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3400694, 3400694, 3094429, 3400694, 3400694, 2661225, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342394, 3178161, 3275780, 2472460, 2242129]⟩,
⟨49888,100571182145,12908905169,0,0,0,0,[113060591, 113060591, 113060591, 113060591, 113060591, 116321209, 116321209, 129158460, 116321209, 116321209, 145892737, 106292262, 199657087, 199657087, 199657087, 199657087, 106292262, 106292262, 106292262, 106292262, 75190810, 123272998, 120640910, 155936366, 170584395],[3476689, 3476689, 3476689, 3476689, 3476689, 3371110, 3371110, 3011898, 3371110, 3371110, 2644483, 3711979, 1877298, 1877298, 1877298, 1877298, 3711979, 3711979, 3711979, 3711979, 5325559, 3176504, 3250186, 2471673, 2228371]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 123213799, 119726616, 155810993, 169722927],[3592120, 3592120, 3592120, 3592120, 3592120, 3460897, 3460897, 3098978, 3460897, 3460897, 2688941, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5372529, 3178161, 3275780, 2473761, 2242129]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 151564432, 107533987, 201989516, 201989516, 201989516, 201989516, 107533987, 107533987, 107533987, 107533987, 77001350, 124155568, 121047984, 156287536, 170967950],[3202027, 3202027, 3202027, 3202027, 3202027, 3172490, 3172490, 2897169, 3172490, 3172490, 2544465, 3668813, 1849132, 1849132, 1849132, 1849132, 3668813, 3668813, 3668813, 3668813, 5200341, 3151798, 3238790, 2465826, 2223740]⟩,
⟨51784,100752192454,13405455302,0,0,0,0,[112054214, 112054214, 112054214, 112054214, 112054214, 115470654, 115470654, 128214037, 115470654, 115470654, 145279032, 109967858, 201347505, 201347505, 201347505, 201347505, 109967858, 109967858, 109967858, 109967858, 74994901, 123453023, 121845881, 155898367, 171005902],[3511674, 3511674, 3511674, 3511674, 3511674, 3394920, 3394920, 3038186, 3394920, 3394920, 2657957, 3584203, 1856885, 1856885, 1856885, 1856885, 3584203, 3584203, 3584203, 3584203, 5339108, 3171464, 3216454, 2472306, 2223281]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845292, 115845292, 126204920, 115845292, 115845292, 165817517, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 81551274, 123213798, 119726616, 157170034, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3384433, 3384433, 3094429, 3384433, 3384433, 2307154, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4896789, 3178161, 3275780, 2451133, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204921, 115845292, 115845292, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 123213799, 119726616, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3384433, 3384433, 3094429, 3384433, 3384433, 2599978, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5273951, 3178161, 3275780, 2469264, 2242129]⟩,
⟨48940,102738004640,12832340112,0,0,0,0,[128242810, 128242810, 128242810, 128242810, 128242810, 129152700, 129152700, 139522624, 129152700, 129152700, 155151091, 110066378, 206746303, 206746303, 206746303, 206746303, 110066378, 110066378, 110066378, 110066378, 78146297, 125428028, 121878179, 156509608, 171511796],[3037381, 3037381, 3037381, 3037381, 3037381, 3012024, 3012024, 2784344, 3012024, 3012024, 2484748, 3580778, 1806376, 1806376, 1806376, 1806376, 3580778, 3580778, 3580778, 3580778, 5121155, 3116177, 3215550, 2462129, 2217172]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845292, 115845292, 126204920, 115845292, 115845292, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 123213798, 119726616, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3384433, 3384433, 3094429, 3384433, 3384433, 2505439, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5148592, 3178161, 3275780, 2463410, 2242129]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 134193185, 134193185, 154409122, 134193185, 134193185, 162301109, 122852590, 224939022, 224939022, 224939022, 224939022, 122852590, 122852590, 122852590, 122852590, 80428753, 125945345, 126069885, 156952311, 171878198],[2774572, 2774572, 2774572, 2774572, 2774572, 2901356, 2901356, 2497102, 2901356, 2901356, 2365701, 3188273, 1656587, 1656587, 1656587, 1656587, 3188273, 3188273, 3188273, 3188273, 4963538, 3101695, 3098209, 2454758, 2212748]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845292, 145549346, 104405257, 196112578, 196112578, 196112578, 196112578, 104405257, 104405257, 104405257, 104405257, 75081191, 123213798, 120022292, 155915104, 170001520],[3496265, 3496265, 3496265, 3496265, 3496265, 3384433, 3384433, 3043195, 3384433, 3384433, 2652022, 3777578, 1920100, 1920100, 1920100, 1920100, 3777578, 3777578, 3777578, 3777578, 5333140, 3178161, 3267503, 2472027, 2237491]⟩]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 109487724670093215 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 ![5000000000000,1490000000000,0,0] 109487724670093215 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 109487724670093215 ≤ 111862580210535050 := by decide +kernel
end p_31_17_0_0_0_v

namespace p_31_17_17_0_0_v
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
![1270423459332,93539921113,3513042679,549295447],
![0,0,7973566815,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,219530670586,72771703163,432471017],
![4479647004648,170760916368,0,1142863547],
![0,0,0,142747494],
![40239749151029,894131657231,45057504792,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312828232841,100536561657,17294625517,547561871]
  | some i => match i.val with
    | 1 => ![440573480004,127914176041,17324639655,406453743]
    | 3 => ![440573480004,127914176041,17324639655,406453743]
    | 4 => ![440573480004,127914176041,17324639655,406453743]
    | 5 => ![1397962862009,100536561657,17294625517,517953138]
    | 7 => ![1446600625071,100633967281,18038619832,501553363]
    | 9 => ![1414459567348,100536561657,17294625517,512215874]
    | 10 => ![1529883522411,101338244843,18474232211,478232303]
    | 12 => ![1400273593005,100696218830,18649189105,517149602]
    | 13 => ![1577940466870,100536561657,17294625517,510500509]
    | 15 => ![1461524086863,100536561657,17294625517,510500509]
    | 16 => ![1624720647373,102506065226,18908335425,465328583]
    | 17 => ![1577940466870,100536561657,17294625517,510500509]
    | 18 => ![1750016753209,103283713734,22239610007,431182223]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 148042798, 162860960],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 143063266, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74287575, 123213798, 119726616, 149455748, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3499663, 3499663, 3133639, 3499663, 3499663, 2706606, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5392971, 3178161, 3275780, 2579575, 2356380]⟩,
⟨49888,100609040920,12900703136,0,0,0,0,[115700233, 115700233, 115700233, 115700233, 115700233, 115687498, 115687498, 128454812, 115687498, 115687498, 145435493, 106178934, 199444213, 199444213, 199444213, 199444213, 106178934, 106178934, 106178934, 106178934, 75044847, 123310651, 120603757, 149602628, 163687422],[3388493, 3388493, 3388493, 3388493, 3388493, 3388850, 3388850, 3031446, 3388850, 3388850, 2654522, 3715919, 1879869, 1879869, 1879869, 1879869, 3715919, 3715919, 3715919, 3715919, 5335654, 3175450, 3251226, 2577129, 2342620]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 123213798, 119726616, 149505566, 162860960],[3474291, 3474291, 3474291, 3474291, 3474291, 3460897, 3460897, 3098978, 3460897, 3460897, 2688941, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5372529, 3178161, 3275780, 2578745, 2356380]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 149497494, 107649762, 202206984, 202206984, 202206984, 202206984, 107649762, 107649762, 107649762, 107649762, 76341534, 124010928, 121085939, 149854132, 164141744],[3202027, 3202027, 3202027, 3202027, 3202027, 3231255, 3231255, 2892011, 3231255, 3231255, 2578880, 3664788, 1846506, 1846506, 1846506, 1846506, 3664788, 3664788, 3664788, 3664788, 5245974, 3155847, 3237728, 2572942, 2335055]⟩,
⟨51784,100671277533,13423509144,0,0,0,0,[111994953, 111994953, 111994953, 111994953, 111994953, 112555923, 112555923, 124977635, 112555923, 112555923, 143175956, 108375951, 198432774, 198432774, 198432774, 198432774, 108375951, 108375951, 108375951, 108375951, 74323549, 123372549, 121324006, 149462726, 164036163],[3513734, 3513734, 3513734, 3513734, 3513734, 3494233, 3494233, 3128785, 3494233, 3494233, 2704132, 3639543, 1892082, 1892082, 1892082, 1892082, 3639543, 3639543, 3639543, 3639543, 5390108, 3173717, 3231063, 2579458, 2336813]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 123213798, 119726616, 149999258, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3449285, 3449285, 3094429, 3449285, 3449285, 2539854, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5194225, 3178161, 3275780, 2570525, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 146163368, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75277202, 123213798, 119726616, 149647695, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3449285, 3449285, 3094429, 3449285, 3449285, 2638541, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5319584, 3178161, 3275780, 2576379, 2356380]⟩,
⟨48940,102480689670,12885864461,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 154123034, 109307839, 202924354, 202924354, 205321482, 205321482, 109307839, 109307839, 109307839, 109307839, 77818117, 125172114, 121629507, 150140528, 164597146],[2994598, 2994598, 2994598, 2994598, 2994598, 3051795, 3051795, 2818139, 3051795, 3051795, 2501865, 3607148, 1837843, 1837843, 1818107, 1818107, 3607148, 3607148, 3607148, 3607148, 5143852, 3123341, 3222511, 2568173, 2327473]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 123213798, 119726616, 149999258, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3449285, 3449285, 3094429, 3449285, 3449285, 2539854, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5194225, 3178161, 3275780, 2570525, 2356380]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 133646799, 133646799, 151228333, 133646799, 133646799, 160234170, 121288036, 222074376, 222074376, 222074376, 222074376, 121288036, 121288036, 121288036, 121288036, 79768937, 125945345, 125556977, 150518907, 164910311],[2774572, 2774572, 2774572, 2774572, 2774572, 2913352, 2913352, 2550061, 2913352, 2913352, 2400116, 3232070, 1680173, 1680173, 1680173, 1680173, 3232070, 3232070, 3232070, 3232070, 5008932, 3101695, 3112567, 2561873, 2322259]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 138910946, 103503336, 192521743, 192521743, 192521743, 192521743, 103503336, 103503336, 103503336, 103503336, 72962056, 123213798, 119726616, 149198652, 162860960],[3756867, 3756867, 3756867, 3756867, 3756867, 3699721, 3699721, 3312518, 3699721, 3699721, 2797774, 3812184, 1963462, 1963462, 1963462, 1963462, 3812184, 3812184, 3812184, 3812184, 5498469, 3178161, 3275780, 2583855, 2356380]⟩]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 107113926139128178 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 ![5000000000000,1490000000000,0,0] 107113926139128178 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 107113926139128178 ≤ 109460180670553543 := by decide +kernel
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
![1127036503650,93558727519,4438265192,0],
![0,0,7600353006,545421431],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,222386480255,0,466352362],
![4479647004648,167905106698,72771703163,1103645333],
![0,0,0,148084362],
![42327724823549,691394642722,51234757302,0],
![16794677047302,202737014509,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985570761,101883223943,17314011999,537138548]
  | some i => match i.val with
    | 1 => ![440573468958,130360133085,16772630953,407624245]
    | 3 => ![440573468958,130360133085,16772630953,407624245]
    | 4 => ![440573468958,130360133085,16772630953,407624245]
    | 5 => ![1072010649291,96537379499,16742616789,524878901]
    | 7 => ![1123017762690,97918936155,17874494943,500618052]
    | 9 => ![1015510311024,96547842900,16828881516,556328495]
    | 10 => ![1173270620482,99508350487,18879203650,477610506]
    | 12 => ![1012729299810,96537379499,20209557498,557876693]
    | 13 => ![1378218945309,96537379499,16742616789,514374525]
    | 15 => ![1108946275175,96537379499,16742616789,514374525]
    | 16 => ![1127559955046,97227687335,17308334129,498541958]
    | 17 => ![1198202928271,96537379499,16742616789,514374525]
    | 18 => ![1177979750402,97755705743,21508431056,475457777]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095931, 113095931, 122176627, 113095931, 113095931, 139630090, 103503336, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 123213798, 119726616, 155548606, 169722927],[3831211, 3831211, 3831211, 3831211, 3831211, 3475461, 3475461, 3207195, 3475461, 3475461, 2781984, 3812184, 1951427, 1951427, 1951427, 1951427, 3812184, 3812184, 3812184, 3812184, 5480198, 3178161, 3275780, 2478130, 2242129]⟩,
⟨49888,97894661246,13488768438,0,0,0,0,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 124587507, 121061445, 155702640, 170843909],[3654125, 3654125, 3654125, 3654125, 3654125, 3247296, 3247296, 2983784, 3247296, 3247296, 2727363, 3667385, 1909791, 1909791, 1909791, 1909791, 3667385, 3667385, 3667385, 3667385, 5416991, 3139706, 3238413, 2475565, 2225237]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 123224202, 119799731, 155377982, 169791817],[4060769, 4060769, 4060769, 4060769, 4060769, 3460897, 3460897, 3194526, 3460897, 3460897, 2842488, 3807844, 1997547, 1997547, 1997547, 1997547, 3807844, 3807844, 3807844, 3807844, 5550212, 3177870, 3273733, 2480970, 2240982]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125773819, 122214182, 155854398, 170969511],[3486187, 3486187, 3486187, 3486187, 3486187, 3151142, 3151142, 2827125, 3151142, 3151142, 2673549, 3602889, 1868770, 1868770, 1868770, 1868770, 3602889, 3602889, 3602889, 3602889, 5354786, 3106497, 3206144, 2473038, 2223721]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388, 97354388, 97354388, 97354388, 97354388, 113095931, 113095931, 125833654, 113095931, 113095931, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 123213798, 123814400, 155369583, 170568254],[4072069, 4072069, 4072069, 4072069, 4072069, 3475461, 3475461, 3104822, 3475461, 3475461, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5553659, 3178161, 3161348, 2481110, 2228566]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213799, 119726616, 156473317, 169722927],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 2494507, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134096, 3178161, 3275780, 2462733, 2242129]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095931, 122176627, 113095931, 113095931, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3475461, 3475461, 3207195, 3475461, 3475461, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3178161, 3275780, 2476272, 2242129]⟩,
⟨48940,97203578286,13983561766,0,0,0,0,[108393164, 108393164, 108393164, 108393164, 108393164, 116917434, 116917434, 126304965, 116917434, 116917434, 142339429, 105537805, 197273402, 197273402, 197273402, 197273402, 105537805, 105537805, 105537805, 105537805, 74056509, 123900185, 120393576, 155716358, 170351351],[3638945, 3638945, 3638945, 3638945, 3638945, 3354420, 3354420, 3091628, 3354420, 3354420, 2722499, 3738207, 1906083, 1906083, 1906083, 1906083, 3738207, 3738207, 3738207, 3738207, 5411362, 3158947, 3257110, 2475337, 2231666]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3178161, 3275780, 2471785, 2242129]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 124425204, 125345723, 155868619, 170981281],[3470451, 3470451, 3470451, 3470451, 3470451, 3142231, 3142231, 2812574, 3142231, 3142231, 2668506, 3596846, 1864926, 1864926, 1864926, 1864926, 3596846, 3596846, 3596846, 3596846, 5349716, 3144249, 3118481, 2472801, 2223579]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 123878052, 120372070, 155482093, 170331088],[3920697, 3920697, 3920697, 3920697, 3920697, 3384433, 3384433, 3095354, 3384433, 3384433, 2805570, 3761116, 1969405, 1969405, 1969405, 1969405, 3761116, 3761116, 3761116, 3761116, 5507491, 3159566, 3257712, 2479237, 2232004]⟩]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 107042874455467271 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 ![5000000000000,1490000000000,0,0] 107042874455467271 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 107042874455467271 ≤ 109417729995909106 := by decide +kernel
end p_31_19_0_0_0_v

namespace p_31_19_16_0_0_v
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
![1127036503650,93558727519,3394113805,545421431],
![0,0,8644504392,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,390291586953,72771703163,1569997694],
![4479647004648,0,0,0],
![40239749151029,0,0,148084362],
![0,707230096676,45057504792,0],
![16137207159945,186901560555,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985586741,101883223943,17314011999,537138548]
  | some i => match i.val with
    | 1 => ![440573480002,130360133085,16772630953,407624245]
    | 3 => ![440573480002,130360133085,16772630953,407624245]
    | 4 => ![440573480002,130360133085,16772630953,407624245]
    | 5 => ![1072010665271,96537379499,16742616814,524878901]
    | 7 => ![1123017773734,97918936155,17874494943,500618052]
    | 9 => ![1015510327004,96547842900,16828881516,556328495]
    | 10 => ![1173270631526,99508350487,18879203650,477610506]
    | 12 => ![1012729310854,96537379499,17503593705,557876693]
    | 13 => ![1378218961289,96537379499,16742616814,514374526]
    | 15 => ![1108946291154,96537379499,16742616814,514374526]
    | 16 => ![1127559971026,97227687335,17308334154,498541959]
    | 17 => ![1198202944251,96537379499,16742616814,514374526]
    | 18 => ![1177979761446,97755705743,21508414918,475457778]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 139630090, 103503337, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 123213799, 119726616, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3475461, 3475461, 3207195, 3475461, 3475461, 2781984, 3812184, 1951427, 1951427, 1951427, 1951427, 3812184, 3812184, 3812184, 3812184, 5480198, 3178161, 3275780, 2583114, 2356380]⟩,
⟨49888,97894661246,13488768438,0,0,0,0,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 124587507, 121061445, 149397213, 163981942],[3654125, 3654125, 3654125, 3654125, 3654125, 3247296, 3247296, 2983784, 3247296, 3247296, 2727363, 3667385, 1909791, 1909791, 1909791, 1909791, 3667385, 3667385, 3667385, 3667385, 5416991, 3139706, 3238413, 2580549, 2337716]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 123224202, 119799731, 149072555, 162929850],[4060769, 4060769, 4060769, 4060769, 4060769, 3460897, 3460897, 3194526, 3460897, 3460897, 2842488, 3807844, 1997547, 1997547, 1997547, 1997547, 3807844, 3807844, 3807844, 3807844, 5550212, 3177870, 3273733, 2585955, 2355233]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125773819, 122214182, 149548971, 164107544],[3486187, 3486187, 3486187, 3486187, 3486187, 3151142, 3151142, 2827125, 3151142, 3151142, 2673549, 3602889, 1868770, 1868770, 1868770, 1868770, 3602889, 3602889, 3602889, 3602889, 5354786, 3106497, 3206144, 2578023, 2335625]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388, 97354388, 97354388, 97354388, 97354388, 113095932, 113095932, 125833654, 113095932, 113095932, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 123213798, 120623779, 149064156, 163706287],[4072069, 4072069, 4072069, 4072069, 4072069, 3475461, 3475461, 3104822, 3475461, 3475461, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5553659, 3178161, 3250665, 2586095, 2342305]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 146945236, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213799, 119726616, 150167890, 162860960],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 2621374, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134096, 3178161, 3275780, 2567718, 2356380]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095932, 122176627, 113095932, 113095932, 141431582, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 123213798, 119726616, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3475461, 3475461, 3207195, 3475461, 3475461, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3178161, 3275780, 2581257, 2356380]⟩,
⟨48940,97203578286,13983561766,0,0,0,0,[108393164, 108393164, 108393164, 108393164, 108393164, 116917434, 116917434, 126304965, 116917434, 116917434, 142339429, 105537805, 197273402, 197273402, 197273402, 197273402, 105537805, 105537805, 105537805, 105537805, 74056509, 123900185, 120393576, 149410931, 163489384],[3638945, 3638945, 3638945, 3638945, 3638945, 3354420, 3354420, 3091628, 3354420, 3354420, 2722499, 3738207, 1906083, 1906083, 1906083, 1906083, 3738207, 3738207, 3738207, 3738207, 5411362, 3158947, 3257110, 2580321, 2345917]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3178161, 3275780, 2576769, 2356380]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 144798572, 109604178, 200681618, 200681618, 200681618, 200681618, 109604178, 109604178, 109604178, 109604178, 74841526, 124425204, 125345723, 149563192, 164119314],[3470451, 3470451, 3470451, 3470451, 3470451, 3142231, 3142231, 2812574, 3142231, 3142231, 2668506, 3596846, 1864926, 1864926, 1864926, 1864926, 3596846, 3596846, 3596846, 3596846, 5349716, 3144249, 3118481, 2577786, 2335429]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 123878052, 120372070, 149176666, 163469121],[3920697, 3920697, 3920697, 3920697, 3920697, 3384433, 3384433, 3095354, 3384433, 3384433, 2805570, 3761116, 1969405, 1969405, 1969405, 1969405, 3761116, 3761116, 3761116, 3761116, 5507491, 3159566, 3257712, 2584221, 2346254]⟩]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 105036164114574410 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 ![5000000000000,1490000000000,0,0] 105036164114574410 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 105036164114574410 ≤ 107411019655016245 := by decide +kernel
end p_31_19_16_0_0_v

namespace p_31_19_17_0_0_v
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
![1246872536757,93558727519,12038618197,545421431],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975963,390291586953,72771703163,1572589553],
![4479647004648,0,0,0],
![40239749151029,0,0,145492502],
![0,707070936424,45057504792,0],
![16137207159945,187060720807,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033715049649,95426662925,16742616814,547561871]
  | some i => match i.val with
    | 1 => ![440573480002,130360133085,16772630953,407624245]
    | 3 => ![440573480002,130360133085,16772630953,407624245]
    | 4 => ![440573480002,130360133085,16772630953,407624245]
    | 5 => ![1118849678817,95426662925,16742616814,517953138]
    | 7 => ![1210076662854,96897054726,17947625247,489625209]
    | 9 => ![1135346384156,96547842900,16828881516,512639101]
    | 10 => ![1173270631526,99833871941,18807162939,499933071]
    | 12 => ![1045321131014,95426662925,17576925300,543525534]
    | 13 => ![1378218961289,95426662925,16742616814,514374526]
    | 15 => ![1108946291154,95426662925,16742616814,521397333]
    | 16 => ![1156773424832,95763974164,17019047942,506638061]
    | 17 => ![1198202944251,95426662925,16767394420,514374526]
    | 18 => ![1207114352070,95877979039,18737803923,490458419]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213799, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213799, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2603100, 2356380]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73920895, 123213798, 119726616, 149384627, 162860960],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 2731826, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5422155, 3178161, 3275780, 2580759, 2356380]⟩,
⟨49888,96873025009,13710104026,0,0,0,0,[116325562, 116325562, 116325562, 116325562, 116325562, 118566410, 118566410, 130970203, 118566410, 118566410, 146364063, 107836862, 202558429, 202558429, 202558429, 202558429, 107836862, 107836862, 107836862, 107836862, 75341268, 124675837, 121147276, 149660121, 164199537],[3370988, 3370988, 3370988, 3370988, 3370988, 3308259, 3308259, 2972119, 3308259, 3308259, 2634134, 3658284, 1842262, 1842262, 1842262, 1842262, 3658284, 3658284, 3658284, 3658284, 5315153, 3137233, 3236011, 2576172, 2334093]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 123289043, 119799731, 149434445, 162929850],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 2714160, 3802758, 1935500, 1935500, 1935500, 1935500, 3802758, 3802758, 3802758, 3802758, 5401713, 3176055, 3273733, 2579929, 2355233]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125686412, 122129249, 149548971, 164107544],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 2673549, 3602889, 1868770, 1868770, 1868770, 1868770, 3602889, 3602889, 3602889, 3602889, 5354786, 3108944, 3208522, 2578023, 2335625]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 120710234, 149162579, 163787747],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 2810565, 3767103, 1973213, 1973213, 1973213, 1973213, 3767103, 3767103, 3767103, 3767103, 5513271, 3178161, 3248245, 2584456, 2340949]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77959187, 123213798, 119726616, 150167890, 162860960],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 2494507, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134096, 3178161, 3275780, 2567718, 2356380]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3178161, 3275780, 2581257, 2356380]⟩,
⟨48940,95740216321,14287957176,0,0,0,0,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 123549194, 120052518, 149499152, 163168032],[3541318, 3541318, 3541318, 3541318, 3541318, 3410546, 3410546, 3150725, 3410546, 3410546, 2691215, 3774373, 1918009, 1918009, 1918009, 1918009, 3774373, 3774373, 3774373, 3774373, 5375161, 3168772, 3266657, 2578852, 2351267]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213798, 119726616, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3178161, 3275780, 2576769, 2356380]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 123662551, 122079277, 149651175, 164192133],[3378960, 3378960, 3378960, 3378960, 3378960, 3313864, 3313864, 2962044, 3313864, 3313864, 2637307, 3559454, 1841144, 1841144, 1841144, 1841144, 3559454, 3559454, 3559454, 3559454, 5318343, 3165599, 3209921, 2576321, 2334216]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503337, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 123213798, 119726616, 149127531, 162860960],[3986804, 3986804, 3986804, 3986804, 3986804, 3699721, 3699721, 3312518, 3699721, 3699721, 2822994, 3812184, 1982686, 1982686, 1982686, 1982686, 3812184, 3812184, 3812184, 3812184, 5527653, 3178161, 3275780, 2585039, 2356380]⟩]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 104245082598091026 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 ![5000000000000,1490000000000,0,0] 104245082598091026 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 104245082598091026 ≤ 106591337129516391 := by decide +kernel
end p_31_19_17_0_0_v

namespace p_31_19_1_0_0_v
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
![1246872536757,14512008518,4438265192,0],
![0,79046719002,7600353006,545421431],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,221040809998,0,443992191],
![4479647004648,169250776955,72771703163,1128597364],
![0,0,0,145492502],
![42327724823549,691235482470,51234757302,0],
![16794677047302,202896174762,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033715033669,95426662925,16742616789,547561871]
  | some i => match i.val with
    | 1 => ![440573468958,130360133085,16772630953,407624245]
    | 3 => ![440573468958,130360133085,16772630953,407624245]
    | 4 => ![440573468958,130360133085,16772630953,407624245]
    | 5 => ![1118849662837,95426662925,16742616789,517953693]
    | 7 => ![1208867274400,96935186897,17978546613,489963915]
    | 9 => ![1135346368177,96547842900,16828881516,512639100]
    | 10 => ![1173270620482,99833871941,18807162939,499933071]
    | 12 => ![1045321119970,95426662925,17576925275,543525534]
    | 13 => ![1378218945309,95426662925,16742616789,514374525]
    | 15 => ![1108946275175,95426662925,16742616789,521397333]
    | 16 => ![1156773408852,95763974164,17019047917,506638060]
    | 17 => ![1198202928271,95426662925,16767394420,514374525]
    | 18 => ![1207114553268,95877979039,21187887312,490458418]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 123213798, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 123213798, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 123213798, 119726616, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 123213798, 119726616, 155690054, 169722927],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 2731826, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5422155, 3178161, 3275780, 2475774, 2242129]⟩,
⟨49888,96911148031,13701844745,0,0,0,0,[116209287, 116209287, 116209287, 116209287, 116209287, 118484647, 118484647, 131198250, 118484647, 118484647, 146305069, 107949244, 202769526, 202769526, 202769526, 202769526, 107949244, 107949244, 107949244, 107949244, 75322436, 124713753, 121184118, 155961896, 171058481],[3374243, 3374243, 3374243, 3374243, 3374243, 3310547, 3310547, 2967112, 3310547, 3310547, 2635430, 3654377, 1839713, 1839713, 1839713, 1839713, 3654377, 3654377, 3654377, 3654377, 5316456, 3136172, 3234979, 2471248, 2222646]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 123289043, 119799731, 155739872, 169791817],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 2714160, 3802758, 1935500, 1935500, 1935500, 1935500, 3802758, 3802758, 3802758, 3802758, 5401713, 3176055, 3273733, 2474945, 2240982]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 125686412, 122129249, 155854398, 170969511],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 2673549, 3602889, 1868770, 1868770, 1868770, 1868770, 3602889, 3602889, 3602889, 3602889, 5354786, 3108944, 3208522, 2473038, 2223721]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 123213798, 120710234, 155468006, 170649714],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 2810565, 3767103, 1973213, 1973213, 1973213, 1973213, 3767103, 3767103, 3767103, 3767103, 5513271, 3178161, 3248245, 2479472, 2227582]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 123213798, 119726616, 156473317, 169722927],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 2494507, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134096, 3178161, 3275780, 2462733, 2242129]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 73766703, 123213798, 119726616, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 3178161, 3275780, 2476272, 2242129]⟩,
⟨48940,95740216321,14287957176,0,0,0,0,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 143764273, 104497457, 196285764, 196285764, 196285764, 196285764, 104497457, 104497457, 104497457, 104497457, 74511354, 123549194, 120052518, 155804579, 170029999],[3541318, 3541318, 3541318, 3541318, 3541318, 3410546, 3410546, 3150725, 3410546, 3410546, 2691215, 3774373, 1918009, 1918009, 1918009, 1918009, 3774373, 3774373, 3774373, 3774373, 5375161, 3168772, 3266657, 2473868, 2237017]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095931, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 123213799, 119726616, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 3178161, 3275780, 2471785, 2242129]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 123662551, 124967814, 155956603, 171054100],[3378960, 3378960, 3378960, 3378960, 3378960, 3313864, 3313864, 2962044, 3313864, 3313864, 2637307, 3559454, 1841144, 1841144, 1841144, 1841144, 3559454, 3559454, 3559454, 3559454, 5318343, 3165599, 3129060, 2471336, 2222699]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503337, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 123213798, 119726616, 155432958, 169722927],[3986804, 3986804, 3986804, 3986804, 3986804, 3699721, 3699721, 3312518, 3699721, 3699721, 2822994, 3812184, 1982686, 1982686, 1982686, 1982686, 3812184, 3812184, 3812184, 3812184, 5527653, 3178161, 3275780, 2480055, 2242129]⟩]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 106251793222611189 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 ![5000000000000,1490000000000,0,0] 106251793222611189 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 106251793222611189 ≤ 108598047754036554 := by decide +kernel
end p_31_19_1_0_0_v

namespace p_31_19_3_0_0_v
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
![1266917961924,93781848776,11847257669,535264345],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1716636739801,390291586953,0,1718082055],
![4479647004648,0,72771703163,0],
![0,0,0,0],
![42327724823549,692315712896,51234757302,0],
![16794677047302,201815944335,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![781842930749,92012645353,16933977317,562820428]
  | some i => match i.val with
    | 1 => ![440573468958,129512212342,16963991480,406961275]
    | 3 => ![440573468958,129512212342,16963991480,406961275]
    | 4 => ![440573468958,129512212342,16963991480,406961275]
    | 5 => ![757225692569,92061135242,16958341521,581807978]
    | 7 => ![935028704633,93679991456,18350872122,484867919]
    | 9 => ![778634189435,95934294801,16958225374,565113673]
    | 10 => ![828843075406,100388046435,18684519332,529230380]
    | 12 => ![700473474094,91965318716,17450947060,630895759]
    | 13 => ![1033111548747,92124461722,16933977317,524531612]
    | 15 => ![835421956749,92124461722,16933977317,524531612]
    | 16 => ![687473815615,91950648039,16933977317,643967189]
    | 17 => ![835421956749,94567689731,16958754946,524531612]
    | 18 => ![687473954958,91950648039,17421698142,643967189]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 3095509, 4150417, 2176758, 2176758, 2176758, 2176758, 4150417, 4150417, 4150417, 4150417, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 3095509, 4150417, 2176758, 2176758, 2176758, 2176758, 4150417, 4150417, 4150417, 4150417, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,129480356866,16958845386,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 126166336, 95500648, 174858522, 174858522, 174858522, 174858522, 95500648, 95500648, 95500648, 95500648, 67002779, 123213798, 119726616, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 3095509, 4150417, 2176758, 2176758, 2176758, 2176758, 4150417, 4150417, 4150417, 4150417, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,92038265867,16953249571,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586318, 120569943, 108586317, 108586318, 140140775, 103503337, 194226208, 194226208, 194226208, 194226208, 103503337, 103503337, 103503337, 103503337, 71463753, 123213798, 119726616, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3252172, 3632230, 3632230, 2770772, 3812184, 1942880, 1942880, 1942880, 1942880, 3812184, 3812184, 3812184, 3812184, 5617719, 3178161, 3275780, 2483710, 2242129]⟩,
⟨49888,93656733649,14406907560,0,0,0,0,[115407864, 115407864, 115407864, 115407864, 115407864, 120605262, 120605262, 133915303, 120605262, 120605262, 148812851, 108600042, 203991969, 202924354, 203991969, 203991969, 108600042, 108600042, 108600042, 108600042, 74232086, 124933318, 121397469, 155750413, 170883447],[3396678, 3396678, 3396678, 3396678, 3396678, 3251184, 3251184, 2907457, 3251184, 3251184, 2590279, 3631753, 1829053, 1837843, 1829053, 1829053, 3631753, 3631753, 3631753, 3631753, 5397388, 3130025, 3229007, 2474770, 2224760]⟩,
⟨53272,95910496091,16953123674,0,0,0,0,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 141184939, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71797074, 123213798, 119726616, 155278121, 169722927],[4124894, 4124894, 4124894, 4124894, 4124894, 3581922, 3581922, 3207191, 3581922, 3581922, 2747846, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5591190, 3178161, 3275780, 2482633, 2242129]⟩,
⟨58946,100363179081,18678989767,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 143633798, 108722511, 199067315, 199067315, 199067315, 199067315, 108722511, 108722511, 108722511, 108722511, 72578809, 125305430, 121759050, 155429745, 170618047],[3862973, 3862973, 3862973, 3862973, 3862973, 3463937, 3463937, 3101696, 3463937, 3463937, 2694080, 3627496, 1884420, 1884420, 1884420, 1884420, 3627496, 3627496, 3627496, 3627496, 5528972, 3119609, 3218885, 2480109, 2227965]⟩,
⟨51784,91942472332,15371091531,0,0,0,0,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 137372771, 103983274, 190389930, 190389930, 190389930, 190389930, 103983274, 103983274, 103983274, 103983274, 70580140, 123228386, 120336104, 155042085, 170297200],[4605053, 4605053, 4605053, 4605053, 4605053, 3765592, 3765592, 3371416, 3765592, 3765592, 2831546, 3792247, 1989205, 1989205, 1989205, 1989205, 3792247, 3792247, 3792247, 3792247, 5688046, 3177753, 3258718, 2486563, 2232568]⟩,
⟨46746,92101577153,12675266432,0,0,0,0,[123573084, 123573084, 123573084, 123573084, 123573084, 111121767, 111121767, 123573084, 111121767, 111121767, 153596703, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75759205, 123213798, 119726616, 156046611, 169722927],[3168103, 3168103, 3168103, 3168103, 3168103, 3544089, 3544089, 3168103, 3544089, 3544089, 2510628, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5286248, 3178161, 3275780, 2469838, 2242129]⟩,
⟨49416,92101577153,14554659986,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 111121767, 111121767, 123573084, 111121767, 111121767, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 123213798, 119726616, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3544089, 3544089, 3168103, 3544089, 3544089, 2687034, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5520819, 3178161, 3275780, 2479778, 2242129]⟩,
⟨48940,91927805175,15080980695,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 123213798, 119726616, 155002828, 169722927],[4700464, 4700464, 4700464, 4700464, 4700464, 3796633, 3796633, 3398730, 3796633, 3796633, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5704155, 3178161, 3275780, 2487217, 2242129]⟩,
⟨54848,94544218928,16953659617,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 123573084, 113872162, 113872162, 143954691, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 123213798, 119726616, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3448476, 3448476, 3168103, 3448476, 3448476, 2687034, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5520819, 3178161, 3275780, 2479778, 2242129]⟩,
⟨50132,91927805175,14788390329,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70377737, 123213798, 120301620, 155002828, 170264709],[4700464, 4700464, 4700464, 4700464, 4700464, 3796633, 3796633, 3398730, 3796633, 3796633, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5704155, 3178161, 3259684, 2487217, 2233109]⟩,
⟨45067,91989787613,14243612048,0,0,0,0,[96500582, 96500582, 96500582, 96500582, 96500582, 106644891, 106644891, 122417631, 106644891, 106644891, 141341439, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 71847033, 123213798, 119726616, 155287811, 169722927],[4108155, 4108155, 4108155, 4108155, 4108155, 3699721, 3699721, 3200449, 3699721, 3699721, 2744410, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5587214, 3178161, 3275780, 2482472, 2242129]⟩]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 103849207769369513 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 ![5000000000000,1490000000000,0,0] 103849207769369513 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 103849207769369513 ≤ 106195462300794878 := by decide +kernel
end p_31_19_3_0_0_v

namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813427,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307207007912,11975798948,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1270423459333,15515873289,11486609494,0],
![0,77906902121,0,558893620],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,218742914403,76056596084,1626147455],
![6101699898752,207805415678,0,0],
![42442277363392,0,0,0],
![0,640858722327,28840724363,0],
![17341332898281,217016191776,24246477910,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406556665383,100536561657,17569338354,500899002]
  | some i => match i.val with
    | 1 => ![440573235201,127914176041,17324639655,406453841]
    | 3 => ![440573235201,127914176041,17324639655,406453841]
    | 4 => ![440573235201,127914176041,17324639655,406453841]
    | 5 => ![1397962934262,100536561657,17294624966,503305764]
    | 7 => ![1417730966272,101113689075,17963326115,497769532]
    | 9 => ![1372081074506,100536561657,17294624966,512215874]
    | 10 => ![1529883263525,101483711668,18442039145,469535288]
    | 12 => ![1401014614324,100777153171,20634709844,502451155]
    | 13 => ![1748427024942,100536561657,17294624966,500902702]
    | 15 => ![1461524159116,100536561657,17294624966,500902702]
    | 16 => ![1603420395582,102249820661,19119270417,449827279]
    | 17 => ![1577940539123,100536561657,17294624966,500902702]
    | 18 => ![1750016754740,103283713734,22674690201,429403324]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 127199362, 123599381, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204921, 115264388, 115264388, 145130205, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74947391, 127199362, 123599381, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3400694, 3400694, 3094429, 3400694, 3400694, 2661225, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342394, 3066591, 3167367, 2385142, 2169861]⟩,
⟨49888,101088647609,12796797240,0,0,0,0,[113391236, 113391236, 113391236, 113391236, 113391236, 116600659, 116600659, 129468749, 116600659, 116600659, 146094369, 105908158, 198935593, 198935593, 198935593, 198935593, 105908158, 105908158, 105908158, 105908158, 75255176, 128010698, 124387754, 161193182, 176172533],[3465195, 3465195, 3465195, 3465195, 3465195, 3363287, 3363287, 3005085, 3363287, 3363287, 2640056, 3725332, 1886010, 1886010, 1886010, 1886010, 3725332, 3725332, 3725332, 3725332, 5321107, 3043878, 3145298, 2384148, 2160891]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74544422, 127199362, 123599381, 161055325, 175429710],[3592120, 3592120, 3592120, 3592120, 3592120, 3460897, 3460897, 3098978, 3460897, 3460897, 2688941, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5372529, 3066591, 3167367, 2386444, 2169861]⟩,
⟨58946,101458581418,18436567761,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 123416378, 123416378, 134383905, 123416378, 123416378, 151564432, 107533987, 201989516, 201989516, 201989516, 201989516, 107533987, 107533987, 107533987, 107533987, 77001350, 128530882, 124920750, 161531868, 176674733],[3202027, 3202027, 3202027, 3202027, 3202027, 3172490, 3172490, 2897169, 3172490, 3172490, 2544465, 3668813, 1849132, 1849132, 1849132, 1849132, 3668813, 3668813, 3668813, 3668813, 5200341, 3029316, 3130377, 2378509, 2154826]⟩,
⟨51784,100752192454,13405455302,0,0,0,0,[112054214, 112054214, 112054214, 112054214, 112054214, 115470654, 115470654, 128214037, 115470654, 115470654, 145279032, 109967858, 201347505, 201347505, 201347505, 201347505, 109967858, 109967858, 109967858, 109967858, 74994901, 127537590, 127537590, 161142700, 176712686],[3511674, 3511674, 3511674, 3511674, 3511674, 3394920, 3394920, 3038186, 3394920, 3394920, 2657957, 3584203, 1856885, 1856885, 1856885, 1856885, 3584203, 3584203, 3584203, 3584203, 5339108, 3057122, 3057122, 2384989, 2154368]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 162223586, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80404006, 127199362, 123599381, 162191843, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3384433, 3384433, 3094429, 3384433, 3384433, 2366992, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4965010, 3066591, 3167367, 2367521, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115845291, 115845291, 126204921, 115845291, 115845291, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 127199362, 123599381, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3384433, 3384433, 3094429, 3384433, 3384433, 2599978, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5273951, 3066591, 3167367, 2381946, 2169861]⟩,
⟨48940,102224506589,12939153364,0,0,0,0,[128242810, 128242810, 128242810, 128242810, 128242810, 129152700, 129152700, 139522624, 129152700, 129152700, 155151091, 110066378, 206746303, 206746303, 206746303, 206746303, 110066378, 110066378, 110066378, 110066378, 78146297, 129413592, 125750944, 161753941, 177218579],[3037381, 3037381, 3037381, 3037381, 3037381, 3012024, 3012024, 2784344, 3012024, 3012024, 2484748, 3580778, 1806376, 1806376, 1806376, 1806376, 3580778, 3580778, 3580778, 3580778, 5121155, 3006296, 3107137, 2374812, 2148259]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 127199362, 123599381, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3384433, 3384433, 3094429, 3384433, 3384433, 2505439, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5148592, 3066591, 3167367, 2376093, 2169861]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 134193185, 134193185, 154409122, 134193185, 134193185, 162301109, 122852590, 224939022, 224939022, 224939022, 224939022, 122852590, 122852590, 122852590, 122852590, 80428753, 130271509, 129942650, 162196643, 177584982],[2774572, 2774572, 2774572, 2774572, 2774572, 2901356, 2901356, 2497102, 2901356, 2901356, 2365701, 3188273, 1656587, 1656587, 1656587, 1656587, 3188273, 3188273, 3188273, 3188273, 4963538, 2987460, 2994680, 2367441, 2143834]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845291, 145549346, 104405257, 196112578, 196112578, 196112578, 196112578, 104405257, 104405257, 104405257, 104405257, 75081191, 127199363, 123895057, 161159437, 175708303],[3496265, 3496265, 3496265, 3496265, 3496265, 3384433, 3384433, 3043195, 3384433, 3384433, 2652022, 3777578, 1920100, 1920100, 1920100, 1920100, 3777578, 3777578, 3777578, 3777578, 5333140, 3066590, 3159090, 2384710, 2166496]⟩]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 111518008374512696 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 ![5000000000000,1490000000000,0,0] 111518008374512696 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 111518008374512696 ≤ 113892863914954531 := by decide +kernel
end p_31_1_0_0_0_v

namespace p_31_1_1_0_0_v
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
![1270423459333,15860277604,11486609494,549295447],
![0,77679643510,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,426548330080,76056596084,1626147455],
![6101699898751,0,0,0],
![42442277363392,0,0,0],
![0,857874914103,28918648666,0],
![17341332898281,0,24168553607,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1312828351225,100536561657,17294624966,547561871]
  | some i => match i.val with
    | 1 => ![440573235201,127914176041,17324639655,406453743]
    | 3 => ![440573235201,127914176041,17324639655,406453743]
    | 4 => ![440573235201,127914176041,17324639655,406453743]
    | 5 => ![1397962980393,100536561657,17294624966,517953138]
    | 7 => ![1450293279512,101096327707,17943209889,500518551]
    | 9 => ![1414459354593,100536561657,17294624966,512215874]
    | 10 => ![1529883309656,101338244843,18474232211,478231821]
    | 12 => ![1400273348203,100696218830,18649218928,517149602]
    | 13 => ![1822113215885,100536561657,17294624966,510500875]
    | 15 => ![1461524205247,100536561657,17294624966,510500875]
    | 16 => ![1624720402571,102140229929,18908345952,465328100]
    | 17 => ![1577940585254,100536561657,17294624966,510500875]
    | 18 => ![1750016866507,103283713734,22239639830,431178862]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 127199362, 123599381, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 127199363, 123599381, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066590, 3167367, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 127199362, 123599381, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 3066591, 3167367, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 143063266, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74287575, 127199363, 123599381, 161005508, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3499663, 3499663, 3133639, 3499663, 3499663, 2706606, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5392971, 3066590, 3167367, 2387273, 2169861]⟩,
⟨49888,101071290407,12800557646,0,0,0,0,[115995596, 115995596, 115995596, 115995596, 115995596, 115937129, 115937129, 128731992, 115937129, 115937129, 145615610, 105835815, 198799706, 198799706, 198799706, 198799706, 105835815, 105835815, 105835815, 105835815, 75102344, 127986291, 124364037, 161163539, 176150187],[3380225, 3380225, 3380225, 3380225, 3380225, 3381862, 3381862, 3023687, 3381862, 3381862, 2650567, 3727847, 1887651, 1887651, 1887651, 1887651, 3727847, 3727847, 3727847, 3727847, 5331677, 3044561, 3145962, 2384642, 2161160]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 143867863, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 74544422, 127199362, 123599381, 161055325, 175429710],[3474291, 3474291, 3474291, 3474291, 3474291, 3460897, 3460897, 3098978, 3460897, 3460897, 2688941, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5372529, 3066591, 3167367, 2386444, 2169861]⟩,
⟨58946,101313149496,18468753103,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134618834, 121317173, 121317173, 149497494, 107649762, 202206984, 202206984, 202206984, 202206984, 107649762, 107649762, 107649762, 107649762, 76341534, 128326382, 124958704, 161403891, 176710495],[3202027, 3202027, 3202027, 3202027, 3202027, 3231255, 3231255, 2892011, 3231255, 3231255, 2578880, 3664788, 1846506, 1846506, 1846506, 1846506, 3664788, 3664788, 3664788, 3664788, 5245974, 3035041, 3129315, 2380640, 2154394]⟩,
⟨51784,100671277533,13423509144,0,0,0,0,[111994953, 111994953, 111994953, 111994953, 111994953, 112555923, 112555923, 124977635, 112555923, 112555923, 143175956, 108375951, 198432774, 198432774, 198432774, 198432774, 108375951, 108375951, 108375951, 108375951, 74323549, 127423811, 125196771, 161012485, 176604913],[3513734, 3513734, 3513734, 3513734, 3513734, 3494233, 3494233, 3128785, 3494233, 3494233, 2704132, 3639543, 1892082, 1892082, 1892082, 1892082, 3639543, 3639543, 3639543, 3639543, 5390108, 3060307, 3122650, 2387157, 2155669]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 163750578, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 80891458, 127199362, 123599381, 162286389, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3449285, 3449285, 3094429, 3449285, 3449285, 2341568, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4936024, 3066591, 3167367, 2365947, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 113848898, 113848898, 126204920, 113848898, 113848898, 146163368, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75277202, 127199362, 123599381, 161197455, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3449285, 3449285, 3094429, 3449285, 3449285, 2638541, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5319584, 3066591, 3167367, 2384077, 2169861]⟩,
⟨48940,102114942152,12961943974,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 154123034, 109307839, 205321482, 202924354, 205321482, 205321482, 109307839, 109307839, 109307839, 109307839, 77818117, 129157678, 125502272, 161690287, 177165896],[2994598, 2994598, 2994598, 2994598, 2994598, 3051795, 3051795, 2818139, 3051795, 3051795, 2501865, 3607148, 1818107, 1837843, 1818107, 1818107, 3607148, 3607148, 3607148, 3607148, 5143852, 3011915, 3114098, 2375872, 2148895]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 113848898, 113848898, 126204920, 113848898, 113848898, 151841415, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77089770, 127199362, 123599381, 161549018, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3449285, 3449285, 3094429, 3449285, 3449285, 2539854, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5194225, 3066591, 3167367, 2378224, 2169861]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 133646799, 133646799, 151228333, 133646799, 133646799, 160234170, 121288036, 222074376, 222074376, 222074376, 222074376, 121288036, 121288036, 121288036, 121288036, 79768937, 130271509, 129429742, 162068666, 177479062],[2774572, 2774572, 2774572, 2774572, 2774572, 2913352, 2913352, 2550061, 2913352, 2913352, 2400116, 3232070, 1680173, 1680173, 1680173, 1680173, 3232070, 3232070, 3232070, 3232070, 5008932, 2987460, 3005941, 2369572, 2145113]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105001021, 105001021, 105001021, 105001021, 105001021, 106644891, 106644891, 118414260, 106644891, 106644891, 138910946, 103503336, 192521743, 192521743, 192521743, 192521743, 103503336, 103503336, 103503336, 103503336, 72962056, 127199362, 123599381, 160748412, 175429710],[3756867, 3756867, 3756867, 3756867, 3756867, 3699721, 3699721, 3312518, 3699721, 3699721, 2797774, 3812184, 1963462, 1963462, 1963462, 1963462, 3812184, 3812184, 3812184, 3812184, 5498469, 3066591, 3167367, 2391554, 2169861]⟩]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 111150920991522318 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 ![5000000000000,1490000000000,0,0] 111150920991522318 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 111150920991522318 ≤ 113497175522947683 := by decide +kernel
end p_31_1_1_0_0_v

namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![478767247302,0,0,386126312],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,346431784,0,0],
![0,0,0,0],
![0,0,0,5193028],
![0,0,0,0],
![0,0,0,0],
![1497799101449,103676475804,10421652330,545647717],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1902356554800,220118581171,0,425948602],
![4479647004648,169589708529,73836660327,1108713062],
![0,0,0,138420609],
![42327724823549,894131657231,51234757302,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322562436,125336592314,17321339070,553954997]
  | some i => match i.val with
    | 1 => ![440573076547,127914176041,17324639655,406453886]
    | 3 => ![424492822041,127914176041,17324639655,422396039]
    | 4 => ![424492822041,127914176041,17324639655,422396039]
    | 5 => ![1397962999589,102495525678,17294625492,553954997]
    | 7 => ![1405867629505,102495525678,17294625492,553954997]
    | 9 => ![1297515488631,102508068078,17584657083,553374189]
    | 10 => ![1529883328851,103075636019,18089732526,532447948]
    | 12 => ![1372555073119,103189975333,20709110750,521978478]
    | 13 => ![1655083514026,102495525678,17294625492,553954997]
    | 15 => ![1461524224443,102495525678,17294625492,553954997]
    | 16 => ![1595061261791,106464881766,19202037473,500563130]
    | 17 => ![1577940604450,102495525678,17294625492,553954997]
    | 18 => ![1705951501314,106309233497,22467725884,445847637]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[73529549, 73529549, 73529549, 73529549, 73529549, 74761620, 74761620, 69002955, 74761620, 74761620, 117892432, 89237780, 187224499, 187224499, 187224499, 187224499, 89237780, 89237780, 89237780, 89237780, 67253149, 123213798, 119726616, 154396786, 169722927],[5453303, 5453303, 5453303, 5453303, 5453303, 5355242, 5355242, 5823130, 5355242, 5355242, 3327126, 4460074, 2027430, 2027430, 2027430, 2027430, 4460074, 4460074, 4460074, 4460074, 5981926, 3178161, 3275780, 2497307, 2242129]⟩,
⟨66736,127882704001,17319407027,130984629,2971803,96672027,4100909,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5555666, 5555666, 5555666, 5555666, 5555666, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,130984629,2971803,96672027,4100909,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5555666, 5555666, 5555666, 5555666, 5555666, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,102470152651,14639098760,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 105402943, 105402943, 104926952, 105402943, 105402943, 141236546, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74705146, 123213798, 119726616, 155842167, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3742895, 3742895, 3759442, 3742895, 3742895, 2746713, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5359737, 3178161, 3275780, 2473242, 2242129]⟩,
⟨49888,102470152651,12497496746,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 105402943, 105402943, 105520256, 105402943, 105402943, 141622086, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 74828220, 123213798, 119726616, 155866038, 169722927],[3498180, 3498180, 3498180, 3498180, 3498180, 3742895, 3742895, 3738817, 3742895, 3742895, 2738248, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5350636, 3178161, 3275780, 2472844, 2242129]⟩,
⟨53272,102482692041,15567619940,0,0,0,0,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515182, 97387662, 105515183, 105515183, 136337368, 100716505, 189183704, 189183704, 189183704, 189183704, 100716505, 100716505, 100716505, 100716505, 73141212, 123226270, 120068552, 155538828, 170045107],[3800648, 3800648, 3800648, 3800648, 3800648, 3738993, 3738993, 4070663, 3738993, 3738993, 2854279, 3929969, 2003771, 2003771, 2003771, 2003771, 3929969, 3929969, 3929969, 3929969, 5484210, 3177812, 3266208, 2478292, 2236765]⟩,
⟨58946,103050123799,18084345675,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 110594260, 110594260, 114828514, 110594260, 110594260, 147670774, 102437139, 192415707, 192415707, 192415707, 192415707, 102437139, 102437139, 102437139, 102437139, 76759105, 123790613, 120632628, 156240550, 170576592],[3202027, 3202027, 3202027, 3202027, 3202027, 3562427, 3562427, 3415230, 3562427, 3562427, 2609294, 3857247, 1964743, 1964743, 1964743, 1964743, 3857247, 3857247, 3857247, 3857247, 5217094, 3162014, 3250418, 2466609, 2228465]⟩,
⟨51784,103164435678,12867232451,0,0,0,0,[109778010, 109778010, 109778010, 109778010, 109778010, 111617465, 111617465, 103019904, 111617465, 111617465, 139997309, 105969898, 202924354, 210292054, 210292054, 210292054, 105969898, 105969898, 105969898, 105969898, 74309552, 123904303, 123752557, 155765438, 170895883],[3590803, 3590803, 3590803, 3590803, 3590803, 3526857, 3526857, 3832616, 3526857, 3526857, 2773922, 3723186, 1837843, 1777182, 1777182, 1777182, 3723186, 3723186, 3723186, 3723186, 5391222, 3158831, 3163079, 2474519, 2224610]⟩,
⟨46746,102470152651,10439902779,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 105402943, 105402943, 124225675, 105402943, 105402943, 153777232, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 78708432, 123213798, 119726616, 156618639, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3742895, 3742895, 3149835, 3742895, 3742895, 2507623, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5082277, 3178161, 3275780, 2460314, 2242129]⟩,
⟨49416,102470152651,12321278152,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 105402942, 105402942, 109697666, 105402942, 105402942, 144336649, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75694773, 123213799, 119726616, 156034114, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3742895, 3742895, 3593596, 3742895, 3742895, 2678648, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5290705, 3178161, 3275780, 2470046, 2242129]⟩,
⟨48940,106438556322,12062584594,0,0,0,0,[127574225, 127574225, 127574225, 127574225, 127574225, 129711877, 129711877, 119720557, 129711877, 129711877, 150849719, 106534207, 200111551, 200111551, 200111551, 200111551, 106534207, 106534207, 106534207, 106534207, 77773900, 125528463, 121975771, 156437379, 171452015],[3056097, 3056097, 3056097, 3056097, 3056097, 2999747, 2999747, 3275950, 2999747, 2999747, 2556365, 3703568, 1871810, 1871810, 1871810, 1871810, 3703568, 3703568, 3703568, 3703568, 5146910, 3113365, 3212818, 2463332, 2217894]⟩,
⟨54848,102470152651,15187934139,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 105402942, 105402943, 118435549, 105402943, 105402943, 150014695, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77507340, 123213798, 119726616, 156385677, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3742895, 3742895, 3311922, 3742895, 3742895, 2570268, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5165346, 3178161, 3275780, 2464192, 2242129]⟩,
⟨50132,106282945399,11657413515,0,0,0,0,[136443323, 136443323, 136443323, 136443323, 136443323, 129133696, 129133696, 128043659, 129133696, 129133696, 156258233, 118278481, 202924354, 202924354, 202924354, 222171740, 118278481, 118278481, 118278481, 118278481, 79500426, 127005842, 125825898, 156772254, 171729174],[2851952, 2851952, 2851952, 2851952, 2851952, 3012441, 3012441, 3042956, 3012441, 3012441, 2466314, 3316319, 1837843, 1837843, 1837843, 1679371, 3316319, 3316319, 3316319, 3316319, 5027502, 3072008, 3105039, 2457756, 2214547]⟩,
⟨57995,125305738746,17316095677,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 116824825, 116824825, 109082072, 116824825, 116824825, 143936624, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 75567075, 123213798, 119726616, 156009346, 169722927],[3373443, 3373443, 3373443, 3373443, 3373443, 3357012, 3357012, 3614996, 3357012, 3357012, 2687431, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5299536, 3178161, 3275780, 2470458, 2242129]⟩]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 109904288257036659 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 ![5000000000000,1490000000000,0,0] 109904288257036659 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 109904288257036659 ≤ 112350974528319858 := by decide +kernel
end p_31_20_0_0_0_v

namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![462686600384,0,0,401530100],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3397196545,0,0],
![0,0,0,0],
![0,0,0,4795337],
![0,0,0,0],
![0,0,0,0],
![1497799101448,103244660674,2842105103,0],
![0,0,7579547227,596313947],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1902356554801,218368392422,73836660327,1673082271],
![4479647004648,171498753298,0,0],
![0,0,0,0],
![42327724823549,894131657231,51234757302,0],
![16794677047302,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1358047449756,99717720029,17724590230,541384201]
  | some i => match i.val with
    | 1 => ![440573468959,127914176041,17324639655,406453791]
    | 3 => ![440573468959,127914176041,17324639655,406453791]
    | 4 => ![440573468959,127914176041,17324639655,406453791]
    | 5 => ![1397962999589,99876576048,17294625492,534070062]
    | 7 => ![1405867629505,100441933362,17294625492,508040088]
    | 9 => ![1297515488631,99717720029,17584657083,553374189]
    | 10 => ![1529883328851,101893328033,18351387503,474856021]
    | 12 => ![1414669647342,100521920295,19618429593,504357260]
    | 13 => ![1822113235080,100536561657,17294625492,503686458]
    | 15 => ![1461524224443,100536561657,17294625492,503686458]
    | 16 => ![1614559140159,103116899153,19008958433,455698496]
    | 17 => ![1577940604450,100536561657,17294625492,503686458]
    | 18 => ![1750016842207,103283713734,22920094874,445539343]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002778, 123213798, 119726616, 154348225, 169722927],[5555666, 5555666, 5555666, 5555666, 5555666, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[72243406, 72243406, 72243406, 72243406, 72243406, 73453926, 73453926, 67795989, 73453926, 73453926, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213798, 119726616, 154348225, 169722927],[5555666, 5555666, 5555666, 5555666, 5555666, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[72243406, 72243406, 72243406, 72243406, 72243406, 73453927, 73453927, 67795989, 73453927, 73453927, 117108122, 88644102, 187224499, 187224499, 187224499, 187224499, 88644102, 88644102, 88644102, 88644102, 67002779, 123213799, 119726616, 154348225, 169722927],[5555666, 5555666, 5555666, 5555666, 5555666, 5459321, 5459321, 5932663, 5459321, 5459321, 3349081, 4490054, 2027430, 2027430, 2027430, 2027430, 4490054, 4490054, 4490054, 4490054, 6004648, 3178161, 3275780, 2498116, 2242129]⟩,
⟨53888,99851831418,15219932345,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 109267190, 109267190, 104926952, 109267190, 109267190, 141236546, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74705146, 123213798, 119726616, 155842167, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3608561, 3608561, 3759442, 3608561, 3608561, 2746713, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5359737, 3178161, 3275780, 2473242, 2242129]⟩,
⟨49888,100417053079,12942296945,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 114326485, 114326485, 105520256, 114326485, 114326485, 141622086, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 74828220, 123213798, 119726616, 155866038, 169722927],[3498180, 3498180, 3498180, 3498180, 3498180, 3432682, 3432682, 3738817, 3432682, 3432682, 2738248, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5350636, 3178161, 3275780, 2472844, 2242129]⟩,
⟨53272,99693013515,16155720180,0,0,0,0,[103776292, 103776292, 103776292, 103776292, 103776292, 105515182, 105515182, 97387662, 105515182, 105515182, 136337368, 100716505, 189183704, 189183704, 189183704, 189183704, 100716505, 100716505, 100716505, 100716505, 73141212, 123213798, 120068552, 155538828, 170045107],[3800648, 3800648, 3800648, 3800648, 3800648, 3738993, 3738993, 4070663, 3738993, 3738993, 2854279, 3929969, 2003771, 2003771, 2003771, 2003771, 3929969, 3929969, 3929969, 3929969, 5484210, 3178161, 3266208, 2478292, 2236765]⟩,
⟨58946,101868099498,18345937870,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 122132022, 122132022, 114828514, 122132022, 122132022, 147670774, 103378118, 194183222, 194183222, 194183222, 194183222, 103378118, 103378118, 103378118, 103378118, 76759105, 124463666, 120941110, 156240550, 170867250],[3202027, 3202027, 3202027, 3202027, 3202027, 3208444, 3208444, 3415230, 3208444, 3208444, 2609294, 3817476, 1943399, 1943399, 1943399, 1943399, 3817476, 3817476, 3817476, 3817476, 5217094, 3143173, 3241782, 2466609, 2224956]⟩,
⟨51784,100497020819,13462389529,0,0,0,0,[113146379, 113146379, 113146379, 113146379, 113146379, 115042276, 115042276, 106180911, 115042276, 115042276, 142051393, 107524722, 202924354, 202924354, 202924354, 202924354, 107524722, 107524722, 107524722, 107524722, 74965265, 124013430, 122466685, 155892619, 171001144],[3473707, 3473707, 3473707, 3473707, 3473707, 3407799, 3407799, 3715850, 3407799, 3407799, 2728823, 3669135, 1837843, 1837843, 1837843, 1837843, 3669135, 3669135, 3669135, 3669135, 5341158, 3155776, 3199076, 2472402, 2223339]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 146945236, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 81309029, 123213799, 119726616, 157123048, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2621374, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 4911194, 3178161, 3275780, 2451915, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 109697666, 115173299, 115173299, 144336649, 99673475, 187224499, 187224499, 187224499, 187224499, 99673475, 99673475, 99673475, 99673475, 75694773, 123213799, 119726616, 156034114, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3593596, 3403244, 3403244, 2678648, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5290705, 3178161, 3275780, 2470046, 2242129]⟩,
⟨48940,103091377032,12758834762,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 121184024, 128407599, 128407599, 151800708, 105839843, 198807273, 198807273, 198807273, 198807273, 105839843, 105839843, 105839843, 105839843, 78077478, 125294200, 121748137, 156496260, 171500748],[3012441, 3012441, 3012441, 3012441, 3012441, 3032768, 3032768, 3234982, 3032768, 3032768, 2540531, 3727707, 1887560, 1887560, 1887560, 1887560, 3727707, 3727707, 3727707, 3727707, 5125915, 3119923, 3219190, 2462351, 2217306]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 118435549, 115173299, 115173299, 146945236, 99673474, 187224499, 187224499, 187224499, 187224499, 99673474, 99673474, 99673474, 99673474, 77507340, 123213798, 119726616, 156385677, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3311922, 3403244, 3403244, 2621374, 3974053, 2027430, 2027430, 2027430, 2027430, 3974053, 3974053, 3974053, 3974053, 5165346, 3178161, 3275780, 2464192, 2242129]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 129227473, 129227473, 131351067, 129227473, 129227473, 158407451, 119905315, 202924354, 225227551, 225227551, 225227551, 119905315, 119905315, 119905315, 119905315, 80186508, 126759535, 126359224, 156905325, 171839311],[2774572, 2774572, 2774572, 2774572, 2774572, 3010382, 3010382, 2963757, 3010382, 3010382, 2430530, 3270778, 1837843, 1654211, 1654211, 1654211, 3270778, 3270778, 3270778, 3270778, 4980052, 3078903, 3090109, 2455540, 2213217]⟩,
⟨51867,99693013515,17719283784,0,0,0,0,[108617687, 108617687, 108617687, 108617687, 108617687, 107845611, 107845611, 101931013, 107845611, 107845611, 139289726, 101133721, 189967395, 189967395, 189967395, 189967395, 101133721, 101133721, 101133721, 101133721, 74083675, 123213798, 120205329, 155721627, 170173981],[3631140, 3631140, 3631140, 3631140, 3631140, 3657980, 3657980, 3878638, 3657980, 3657980, 2789457, 3912336, 1994308, 1994308, 1994308, 1994308, 3912336, 3912336, 3912336, 3912336, 5409200, 3178161, 3262379, 2475249, 2234619]⟩]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 107946257210271817 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 ![5000000000000,1490000000000,0,0] 107946257210271817 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 107946257210271817 ≤ 110321112750713652 := by decide +kernel
end p_31_21_0_0_0_v

namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![458798222869,0,0,358067697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383097199018,8150656459,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![646443938982,14167854877,9984912397,619563736],
![0,61203686657,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,253150509346,67885959930,439047978],
![4093671169650,147482213506,0,1411437258],
![42880160894602,0,0,0],
![0,698655811080,34374093211,0],
![16794677047302,203270011019,23248104421,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322362743,119601982253,18403723040,466547952]
  | some i => match i.val with
    | 1 => ![440573198769,127914176041,17324639655,406453757]
    | 3 => ![428903059517,128790986091,17324639655,418023670]
    | 4 => ![428903059517,128790985098,17324639655,418023670]
    | 5 => ![1397962799896,104277637256,17294625492,503686867]
    | 7 => ![1405867760952,104277637256,17294625492,503686867]
    | 9 => ![1296191062260,104277637256,17600505385,521305084]
    | 10 => ![1529883460298,104705562688,17729015664,489514235]
    | 12 => ![1367130717841,104670061022,19077735938,494009847]
    | 13 => ![1822113366527,104277637256,17294625492,503686867]
    | 15 => ![1461524024750,104277637256,17294625492,503686867]
    | 16 => ![1614559286449,106369924222,19008958433,448852378]
    | 17 => ![1577940735897,104277637256,17294625492,503686867]
    | 18 => ![1685056201649,108311174957,23076476925,411180891]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[71932410, 71932410, 71932410, 71932410, 71932410, 86691035, 86691035, 96258289, 86691035, 86691035, 94079873, 86137629, 130388725, 130388725, 130388725, 130388725, 86137629, 86137629, 86137629, 86137629, 64592751, 115463910, 112196064, 154383468, 169722927],[5580419, 5580419, 5580419, 5580419, 5580419, 4591160, 4591160, 4118396, 4591160, 4591160, 4215556, 4624068, 2984886, 2984886, 2984886, 2984886, 4624068, 4624068, 4624068, 4624068, 6234865, 3395109, 3506743, 2497529, 2242129]⟩,
⟨66736,127882704001,17319407027,132345487,2941924,97676396,4058459,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411047, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,132345487,2941924,97676396,4058459,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 115463910, 112196064, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3395109, 3506743, 2498116, 2242129]⟩,
⟨53888,104251836625,14243860056,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 118397947, 98102845, 164092029, 164092029, 164092029, 164092029, 98102845, 98102845, 98102845, 98102845, 72355659, 115463910, 112196064, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 3312975, 4040436, 2335883, 2335883, 2335883, 2335883, 4040436, 4040436, 4040436, 4040436, 5546732, 3395109, 3506743, 2472460, 2242129]⟩,
⟨49888,104251836625,12111498230,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 118783487, 98102844, 164626363, 164626363, 164626363, 164626363, 98102844, 98102844, 98102844, 98102844, 72478733, 115463910, 112196064, 155913024, 169722927],[3498180, 3498180, 3498180, 3498180, 3498180, 3403244, 3403244, 3094429, 3403244, 3403244, 3302182, 4040436, 2326986, 2326986, 2326986, 2326986, 4040436, 4040436, 4040436, 4040436, 5536937, 3395109, 3506743, 2472062, 2242129]⟩,
⟨53272,104251836625,15194661427,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 113434172, 98102844, 157212552, 157212552, 157212552, 157212552, 98102844, 98102844, 98102844, 98102844, 70771104, 115463910, 112556686, 155581814, 170062712],[3805125, 3805125, 3805125, 3805125, 3805125, 3460897, 3460897, 3098978, 3460897, 3460897, 3463702, 4040436, 2450425, 2450425, 2450425, 2450425, 4040436, 4040436, 4040436, 4040436, 5672847, 3395109, 3494207, 2477577, 2236472]⟩,
⟨58946,104679659379,17723715365,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593940, 129180603, 118593940, 118593941, 124832175, 99569278, 173009460, 173009460, 173009460, 173009460, 99569278, 99569278, 99569278, 99569278, 74409618, 115889405, 112676805, 156287536, 170175892],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3011412, 3307488, 3307488, 3132857, 3978457, 2199087, 2199087, 2199087, 2199087, 3978457, 3978457, 3978457, 3978457, 5383258, 3383198, 3490031, 2465826, 2234588]⟩,
⟨51784,104644166231,12537073043,0,0,0,0,[109344155, 109344155, 109344155, 109344155, 109344155, 118310156, 118310156, 131366908, 118310156, 118310156, 116894138, 104516568, 162007846, 162007846, 162007846, 162007846, 104516568, 104516568, 104516568, 104516568, 71875608, 115854105, 114298676, 155796042, 170921213],[3605885, 3605885, 3605885, 3605885, 3605885, 3315432, 3315432, 2963409, 3315432, 3315432, 3355072, 3773708, 2370584, 2370584, 2370584, 2370584, 3773708, 3773708, 3773708, 3773708, 5584939, 3384186, 3433649, 2474010, 2224304]⟩,
⟨46746,104251836625,10055789108,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 139085259, 98102845, 184274262, 184274262, 184274262, 184274262, 98102845, 98102845, 98102845, 98102845, 78959542, 115463910, 112196064, 157170034, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2793947, 4040436, 2063056, 2063056, 2063056, 2063056, 4040436, 4040436, 4040436, 4040436, 5064910, 3395109, 3506743, 2451133, 2242129]⟩,
⟨49416,104251836625,11937505027,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 121498049, 98102844, 168388574, 168388574, 168388574, 168388574, 98102844, 98102844, 98102844, 98102844, 73345286, 115463910, 112196064, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 3226191, 4040436, 2264346, 2264346, 2264346, 2264346, 4040436, 4040436, 4040436, 4040436, 5467968, 3395109, 3506743, 2469264, 2242129]⟩,
⟨48940,106343621562,12082332070,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 128407599, 128407599, 138717698, 128407599, 128407599, 128962109, 104269213, 178733286, 178733286, 178733286, 178733286, 104269213, 104269213, 104269213, 104269213, 75727992, 117544312, 114217586, 156543246, 171539636],[3012441, 3012441, 3012441, 3012441, 3012441, 3032768, 3032768, 2802017, 3032768, 3032768, 3017245, 3782307, 2129968, 2129968, 2129968, 2129968, 3782307, 3782307, 3782307, 3782307, 5288407, 3336871, 3436468, 2461569, 2216836]⟩,
⟨54848,104251836625,14791013738,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 127176096, 98102844, 176257986, 176257986, 176257986, 176257986, 98102844, 98102844, 98102844, 98102844, 75157854, 115463910, 112196064, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3067242, 4040436, 2159859, 2159859, 2159859, 2159859, 4040436, 4040436, 4040436, 4040436, 5327838, 3395109, 3506743, 2463410, 2242129]⟩,
⟨50132,108284406509,11220878014,0,0,0,0,[134772103, 134772103, 134772103, 134772103, 134772103, 139800985, 139800985, 155229472, 139800985, 139800985, 132400497, 118897078, 183498674, 183498674, 183498674, 183498674, 118897078, 118897078, 118897078, 118897078, 76825607, 119474535, 119013041, 156756138, 171715836],[2888645, 2888645, 2888645, 2888645, 2888645, 2778232, 2778232, 2483443, 2778232, 2778232, 2940716, 3299002, 2072422, 2072422, 2072422, 2072422, 3299002, 3299002, 3299002, 3299002, 5212495, 3282837, 3295756, 2458024, 2214708]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 121098024, 101995378, 167834165, 167834165, 167834165, 167834165, 101995378, 101995378, 101995378, 101995378, 73217589, 116777168, 113472154, 156056331, 170925287],[3373443, 3373443, 3373443, 3373443, 3373443, 3152332, 3152332, 2903322, 3152332, 3152332, 3237389, 3875918, 2273577, 2273577, 2273577, 2273577, 3875918, 3875918, 3875918, 3875918, 5478131, 3358346, 3462382, 2469676, 2224255]⟩]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 109764270114047779 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 ![5000000000000,1490000000000,0,0] 109764270114047779 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 109764270114047779 ≤ 112210956385330978 := by decide +kernel
end p_31_24_0_0_0_v

namespace p_31_24_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![458798222869,0,0,358067697],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383097199018,8150656459,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72259253122,25090938226,8236773109,700027940],
![0,26872734919,0,0],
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
  | none => ![1453322362744,119601982253,18403723040,466547952]
  | some i => match i.val with
    | 1 => ![440573198770,127914176041,17324639655,406453757]
    | 3 => ![428903059518,127914176041,17324639655,418023670]
    | 4 => ![428903059518,127914176041,17324639655,418023670]
    | 5 => ![1397962799897,104277637256,17294625491,503686338]
    | 7 => ![1405867760953,104277637256,17294625491,503686338]
    | 9 => ![1296191062261,104277637256,17600505384,521305084]
    | 10 => ![1529883460299,104705562688,17729015664,489514554]
    | 12 => ![1367038695762,104673902692,18373134671,494044174]
    | 13 => ![1822113366528,104277637256,17294625491,503686338]
    | 15 => ![1461524024751,104277637256,17294625491,503686338]
    | 16 => ![1621078934901,106909301690,18944725020,450659300]
    | 17 => ![1577940735898,104277637256,17294625491,503686338]
    | 18 => ![1685056201650,108311174957,21407948992,411180891]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[71932410, 71932410, 71932410, 71932410, 71932410, 86691035, 86691035, 96258289, 86691035, 86691035, 66074852, 80019043, 91575546, 91575546, 91575546, 91575546, 80019043, 80019043, 80019043, 80019043, 60535205, 103521926, 103936882, 154383468, 169722927],[5580419, 5580419, 5580419, 5580419, 5580419, 4591160, 4591160, 4118396, 4591160, 4591160, 6088858, 4991634, 4342021, 4342021, 4342021, 4342021, 4991634, 4991634, 4991634, 4991634, 6666803, 3811398, 3793860, 2497529, 2242129]⟩,
⟨66736,127882704001,17319407027,132345487,2941924,97676396,4058459,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,132345487,2941924,97676396,4058459,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 103358206, 103936882, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3818318, 3793860, 2498116, 2242129]⟩,
⟨53888,104251836625,14243860056,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 103936882, 103936882, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3793860, 3793860, 2472460, 2242129]⟩,
⟨49888,104251836625,12111498230,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204921, 115173299, 115173299, 90778466, 91816083, 125813185, 125813185, 125813185, 125813185, 91816083, 91816083, 91816083, 91816083, 68421187, 103936882, 103936882, 155913024, 169722927],[3498180, 3498180, 3498180, 3498180, 3498180, 3403244, 3403244, 3094429, 3403244, 3403244, 4382272, 4329874, 3105395, 3105395, 3105395, 3105395, 4329874, 4329874, 4329874, 4329874, 5875926, 3793860, 3793860, 2472062, 2242129]⟩,
⟨53272,104251836625,15194661427,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816082, 91816082, 91816082, 91816082, 66713558, 103936882, 104297503, 155581814, 170062712],[3805125, 3805125, 3805125, 3805125, 3805125, 3460897, 3460897, 3098978, 3460897, 3460897, 4666196, 4329874, 3312935, 3312935, 3312935, 3312935, 4329874, 4329874, 4329874, 4329874, 6030895, 3793860, 3781324, 2477577, 2236472]⟩,
⟨58946,104679659379,17723715365,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 129180603, 118593941, 118593941, 96827154, 93282516, 134196281, 134196281, 134196281, 134196281, 93282516, 93282516, 93282516, 93282516, 70352072, 104754687, 104417623, 156287536, 170175892],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3011412, 3307488, 3307488, 4094353, 4255821, 2901288, 2901288, 2901288, 2901288, 4255821, 4255821, 4255821, 4255821, 5706197, 3765431, 3777148, 2465826, 2234588]⟩,
⟨51784,104648006980,12536216090,0,0,0,0,[109336797, 109336797, 109336797, 109336797, 109336797, 118303938, 118303938, 131360003, 118303938, 118303938, 88884631, 94698049, 123188449, 123188449, 123188449, 123188449, 94698049, 94698049, 94698049, 94698049, 67816630, 104694182, 105208403, 155795764, 170920983],[3606141, 3606141, 3606141, 3606141, 3606141, 3315606, 3315606, 2963561, 3315606, 3315606, 4477907, 4184339, 3178871, 3178871, 3178871, 3178871, 4184339, 4184339, 4184339, 4184339, 5930790, 3767534, 3749658, 2474014, 2224307]⟩,
⟨46746,104251836625,10055789108,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 103936882, 103936882, 157170034, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3545533, 4329874, 2504744, 2504744, 2504744, 2504744, 4329874, 4329874, 4329874, 4329874, 5345534, 3793860, 3793860, 2451133, 2242129]⟩,
⟨49416,104251836625,11937505027,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204920, 115173299, 115173299, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816082, 91816082, 91816082, 69287740, 103936882, 103936882, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3793860, 3793860, 2469264, 2242129]⟩,
⟨48940,106882869611,11970162535,0,0,0,0,[129655151, 129655151, 129655151, 129655151, 129655151, 127971475, 127971475, 138246557, 127971475, 127971475, 101275080, 97750270, 140360824, 140360824, 140360824, 140360824, 97750270, 97750270, 97750270, 97750270, 71771956, 108966238, 105882287, 156562935, 171555931],[3000992, 3000992, 3000992, 3000992, 3000992, 3044976, 3044976, 2812361, 3044976, 3044976, 3906361, 4055337, 2765940, 2765940, 2765940, 2765940, 4055337, 4055337, 4055337, 4055337, 5593189, 3619023, 3726231, 2461241, 2216639]⟩,
⟨54848,104251836625,14791013738,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 103936882, 103936882, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3793860, 3793860, 2463410, 2242129]⟩,
⟨50132,108284406509,11220878014,0,0,0,0,[134772103, 134772103, 134772103, 134772103, 134772103, 139800985, 139800985, 155229472, 139800985, 139800985, 104395477, 106609855, 144685495, 144685495, 144685495, 144685495, 106609855, 106609855, 106609855, 106609855, 72768061, 111645348, 108786727, 156756138, 171715836],[2888645, 2888645, 2888645, 2888645, 2888645, 2778232, 2778232, 2483443, 2778232, 2778232, 3777918, 3700939, 2670989, 2670989, 2670989, 2670989, 3700939, 3700939, 3700939, 3700939, 5513909, 3525888, 3625263, 2458024, 2214708]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136475, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 108277427, 105212972, 156056331, 170925287],[3373443, 3373443, 3373443, 3373443, 3373443, 3152332, 3152332, 2903322, 3152332, 3152332, 4265391, 4141628, 3015597, 3015597, 3015597, 3015597, 4141628, 4141628, 4141628, 4141628, 5808874, 3642968, 3749499, 2469676, 2224255]⟩]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 107416863151872535 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 ![5000000000000,1490000000000,0,0] 107416863151872535 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 107416863151872535 ≤ 109863549423155734 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80
